// Written for solidcorex. Apache-2.0.
//! Probe, never committed.
#![allow(warnings, clippy::all, clippy::pedantic, clippy::restriction)]
use core::f64::consts::PI;
use scx_blend::{BlendAsk, Chamfer, InsertError, Size, blend};
use scx_boolean::{BooleanOp, boolean};
use scx_brep::op::{Cx, NoTrace, PlainCx, Scratch, Settings};
use scx_brep::{Brep, Document, EdgeId, EdgeShape, UseGeom};
use scx_check::{Class, Contacts, Scope};
use scx_make::{Span, cone, cylinder, extrude_joined};
use scx_mass::{RelAccuracy, volume};
use scx_num::budget::{Budget, Stop};
use scx_num::cert::Proofs;
use scx_num::fmath;
use scx_num::frame::{Frame, Sense};
use scx_num::units::Length;
use scx_num::vector2d::{Point2, Vec2};
use scx_num::vector3d::{Point3, Vec3};
use scx_planar::{Region, Segment};
use scx_surface::blend::{Fullness, Section, SmoothOrder};
use scx_testkit::relations::{self as rel, Map};

fn mm(x: f64) -> Length { Length::from_mm(x) }
fn fr(x: f64, y: f64, z: f64, seam: f64, tilt: f64) -> Frame {
    let (s, c) = fmath::sin_cos(seam.to_radians());
    let (st, ct) = fmath::sin_cos(tilt);
    // tilted about y
    let zz = Vec3::new(st, 0.0, ct);
    let e1 = Vec3::new(ct, 0.0, -st);
    let e2 = Vec3::new(0.0, 1.0, 0.0);
    Frame::new(Point3::new(x, y, z), zz, e1 * c + e2 * s).unwrap()
}
fn op(a: &Brep, b: &Brep, o: BooleanOp) -> Brep {
    boolean(a, b, o, &mut PlainCx::new().cx(&Document::default())).unwrap().body
}
fn frust(f: Frame, r0: f64, r1: f64, h: f64) -> Brep {
    let d = Document::default();
    let mut p = PlainCx::new();
    if (r0 - r1).abs() < 1e-12 { cylinder(&f, mm(r0), mm(h), &mut p.cx(&d)).unwrap().body }
    else { cone(&f, [mm(r0), mm(r1)], mm(h), &mut p.cx(&d)).unwrap().body }
}
/// Walls: radius at the top (z = 10) and slope dR/dz outward going up.
#[derive(Clone, Copy)]
struct Tube { ro: f64, ko: f64, ri: f64, ki: f64, so: f64, si: f64, ex: f64, tilt: f64 }
const H: f64 = 10.0;
impl Tube {
    fn new(ro: f64, ri: f64, so: f64, si: f64) -> Self { Tube { ro, ko: 0., ri, ki: 0., so, si, ex: 0., tilt: 0. } }
    fn body(&self) -> Brep {
        let o = frust(fr(0., 0., 0., self.so, 0.), self.ro - H * self.ko, self.ro, H);
        // the hole's axis passes the top's centre plus ex
        let (s, c) = fmath::sin_cos(self.tilt);
        let f = fr(self.ex - 11. * s, 0., H - 11. * c, self.si, self.tilt);
        let i = frust(f, self.ri - 11. * self.ki, self.ri + 1. * self.ki, 12.);
        op(&o, &i, BooleanOp::Subtract)
    }
    fn vol(&self) -> f64 {
        let v = |r1: f64, k: f64| { let r0 = r1 - H * k; PI * H / 3. * (r0 * r0 + r0 * r1 + r1 * r1) };
        v(self.ro, self.ko) - v(self.ri, self.ki)
    }
}
/// The corner at `(rad, 0)` between the top going `side` (-1 inward for the outer rim) and a wall
/// going down with slope k: what a round of `r` or a chamfer takes, by Pappus; and its foot on the top.
fn corner(rad: f64, side: f64, k: f64, sz: f64, ch: bool) -> (f64, f64) {
    let u = [side, 0.0];
    let l = (1. + k * k).sqrt();
    let w = [-k / l, -1. / l];
    let cos = u[0] * w[0] + u[1] * w[1];
    let th = cos.acos();
    if ch {
        let area = 0.5 * sz * sz * th.sin();
        let cx = rad + sz * (u[0] + w[0]) / 3.;
        return (2. * PI * cx * area, sz);
    }
    let s = sz / (th / 2.).tan();
    let b = [u[0] + w[0], u[1] + w[1]];
    let bl = (b[0] * b[0] + b[1] * b[1]).sqrt();
    let d = sz / (th / 2.).sin();
    let c = [rad + d * b[0] / bl, d * b[1] / bl];
    let kite = s * sz;
    // two triangles P T C
    let mk = 0.5 * kite * ((rad + rad + s * u[0] + c[0]) / 3. + (rad + rad + s * w[0] + c[0]) / 3.);
    let phi = PI - th;
    let sect = 0.5 * phi * sz * sz;
    let dist = 4. * sz * (phi / 2.).sin() / (3. * phi);
    let sx = c[0] - dist * b[0] / bl;
    (2. * PI * (mk - sect * sx), s)
}
fn edges_at(b: &Brep, z: f64, on: impl Fn(Point3) -> bool) -> Vec<EdgeId> {
    b.edges().filter(|e| {
        let EdgeShape::Curve { curve, interval } = e.shape() else { return false };
        (0..=8).all(|i| { let p = curve.point(interval.min() + interval.length() * f64::from(i) / 8.); (p.z - z).abs() < 1e-3 && on(p) })
    }).map(scx_brep::Edge::id).collect()
}
fn ring(b: &Brep, r: f64, z: f64) -> Vec<EdgeId> {
    edges_at(b, z, |p| (fmath::hypot(p.x, p.y) - r).abs() < 2e-3)
}
fn split(b: &Brep, es: &[EdgeId], n: u32, off: f64) -> Brep {
    let mut d = b.edit();
    for &e in es {
        let EdgeShape::Curve { interval, .. } = b.edge(e).unwrap().shape() else { panic!() };
        for k in (1..n).rev() {
            d.split_edge(e, interval.min() + interval.length() * (f64::from(k) + off) / f64::from(n)).unwrap();
        }
    }
    d.finish(&Document::with_resolution(b.resolution())).map_err(|u| u.cause).unwrap().0
}
#[derive(Clone, Copy, Debug, PartialEq)]
enum K { R, C, G2 }
fn ask(e: Vec<EdgeId>, s: f64, k: K) -> BlendAsk {
    let (size, section) = match k {
        K::R => (Size::Radius(mm(s)), Section::Circle),
        K::C => (Size::Chamfer(Chamfer::Equal(mm(s))), Section::Chord),
        K::G2 => (Size::Radius(mm(s)), Section::Smooth { order: SmoothOrder::G2, fullness: Fullness::EqualArea }),
    };
    BlendAsk { edges: e, size, section }
}
fn vol(b: &Brep) -> f64 {
    volume(b, RelAccuracy::new(1e-10).unwrap(), &mut Scratch::new(), &mut Budget::unlimited(), &Stop::new()).map_or(f64::NAN, |v| v.value)
}
fn hash(b: &Brep) -> u32 {
    let x = scx_record::encode(b).unwrap();
    let mut h = 0x811c9dc5u32;
    let s = format!("{x:?}");
    for c in s.bytes() { h = (h ^ u32::from(c)).wrapping_mul(0x01000193); }
    h
}
/// Largest sampled distance of a use's image from its edge, less the bound it states.
fn stands(b: &Brep) -> (f64, f64) {
    let (mut most, mut past) = (0f64, f64::NEG_INFINITY);
    for e in b.edges() {
        let EdgeShape::Curve { curve, interval } = e.shape() else { continue };
        for u in e.uses() {
            let f = u.face();
            let Some(rec) = f.record().loops.iter().flat_map(|l| &l.uses).find(|x| x.edge == e.id()).cloned() else { continue };
            let UseGeom::Pcurve { curve: pc, interval: pi } = &rec.geom else { continue };
            let mut g = 0f64;
            for i in 0..=64 {
                let t = interval.min() + interval.length() * f64::from(i) / 64.;
                let uv = pc.point(t);
                let q = f.surface().point(uv);
                g = g.max((q - curve.point(t)).length());
            }
            let said = rec.bound.as_ref().and_then(|r| r.stated()).map_or(1e-5, |r| r.length().mm());
            most = most.max(g);
            past = past.max(g - said);
        }
    }
    (most, past)
}
/// One blend of `asks` in turn, then Full, contract and volume, as one line.
fn row(name: &str, body: &Brep, steps: &[&dyn Fn(&Brep) -> Vec<BlendAsk>], want: f64) {
    let h = name.bytes().fold(0x811c9dc5u32, |h, c| (h ^ u32::from(c)).wrapping_mul(0x01000193));
    let (k, n) = PART.with(std::cell::Cell::get);
    if (h >> 8) % n != k { return }
    for proofs in [Proofs::Prove, Proofs::Sample] {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut b = body.clone();
            let doc = Document::with_resolution(b.resolution());
            let settings = Settings::new().with_proofs(proofs);
            let t0 = std::time::Instant::now();
            for s in steps {
                let asks = s(&b);
                let (mut scratch, stop) = (Scratch::new(), Stop::new());
                let mut cx = Cx::new(&doc, &settings, &mut scratch, &stop, &NoTrace);
                match blend(&b, &asks, &mut cx) {
                    Ok(x) => b = x.done.body,
                    Err(e) => return format!("REFUSED {}", format!("{e:?}").chars().take(150).collect::<String>()),
                }
            }
            let ms = t0.elapsed().as_millis();
            let (mut scratch, stop) = (Scratch::new(), Stop::new());
            let mut cx = Cx::new(&doc, &settings, &mut scratch, &stop, &NoTrace);
            let rep = scx_check::check(&b, &mut cx, Scope::Full).unwrap();
            let con = scx_check::contract(&b, &mut cx, Contacts::Refused).is_ok();
            let err = vol(&b) - want;
            let word = |s: String| s.split([' ', '{']).next().unwrap().to_string();
            let fs: std::collections::BTreeSet<String> = rep.list.iter().map(|f| word(format!("{f:?}"))).collect();
            let us: std::collections::BTreeSet<String> = rep.undecided.iter().map(|f| word(format!("{f:?}"))).collect();
            let what = if !fs.is_empty() || (rep.class != Class::Solid && us.is_empty()) { "WRONG" } else if !us.is_empty() { "OPEN" } else if !con || !(err.abs() < 2e-3) { "ODD" } else { "RIGHT" };
            format!("{what} f{} err {err:.1e} con{con} F{fs:?} U{us:?} {ms}ms", b.faces().count())
        })).unwrap_or_else(|_| "PANIC".into());
        println!("ROW {name} | {proofs:?} | {r}");
    }
}
thread_local! { static PART: std::cell::Cell<(u32, u32)> = const { std::cell::Cell::new((0, 1)) }; }
const OFF: [f64; 15] = [0., 5e-6, 9.99e-6, 1e-5, 1.001e-5, 1.5e-5, 1.99e-5, 2e-5, 2.01e-5, 2.5e-5, 3e-5, 4e-5, 5e-5, 1e-4, 1e-3];
const RO: f64 = 15.;
/// What rounding one rim of a wide tube takes off (outer) or off the hole's rim.
fn takes(rad: f64, s: f64, k: K, outer: bool) -> f64 {
    let t = if outer { Tube::new(rad, rad - 7., 0., 0.) } else { Tube::new(rad + 7., rad, 0., 0.) };
    let b = t.body();
    let es = ring(&b, rad, H);
    let x = blend(&b, &[ask(es, s, k)], &mut PlainCx::new().cx(&Document::default())).unwrap().done.body;
    vol(&b) - vol(&x)
}
fn offs() -> Vec<f64> { OFF.iter().flat_map(|&g| if g == 0. { vec![0.] } else { vec![g, -g] }).collect() }
fn tubes(only: &[f64], seams: &[(f64, f64)], kinds: &[(f64, K, f64, K)], flips: bool) {
    for &(so, ko, si, ki) in kinds {
        let (mut lo, mut li) = (None, None);
        for &(a, b) in seams { for &g in only {
            let ri = RO - so - si - g;
            let t = Tube::new(RO, ri, a, b);
            let bd = t.body();
            let n = format!("tube {so}{ko:?}/{si}{ki:?} {a}/{b} {g:e}");
            let lo = *lo.get_or_insert_with(|| takes(RO, so, ko, true));
            let li = *li.get_or_insert_with(|| takes(RO - so - si, si, ki, false));
            let want = t.vol() - lo - li;
            let o = move |b: &Brep| ask(ring(b, RO, H), so, ko);
            let i = move |b: &Brep| ask(ring(b, ri, H), si, ki);
            row(&format!("{n} one"), &bd, &[&|b| vec![o(b), i(b)]], want);
            row(&format!("{n} seq"), &bd, &[&|b| vec![o(b)], &|b| vec![i(b)]], want);
            if flips {
                row(&format!("{n} one-flip"), &bd, &[&|b| vec![i(b), o(b)]], want);
                
            }
        } }
    }
}
/// A block with a wall `so + si + g` thick, both long top edges rounded.
fn block(g: f64, so: f64, ko: K, si: f64, ki: K) {
    let w = so + si + g;
    let bx = |w: f64| { scx_make::block(&fr(0., 0., 0., 0., 0.), [mm(w), mm(20.), mm(H)], &mut PlainCx::new().cx(&Document::default())).unwrap().body };
    let at = |x: f64| move |b: &Brep| edges_at(b, H, move |p| (p.x - x).abs() < 1e-6);
    let one = |x: f64, s: f64, k: K| { let b = bx(9.); let v = blend(&b, &[ask(at(x)(&b), s, k)], &mut PlainCx::new().cx(&Document::default())).unwrap().done.body; vol(&b) - vol(&v) };
    let want = w * 20. * H - one(0., so, ko) - one(9., si, ki);
    let b = bx(w);
    let n = format!("block {so}{ko:?}/{si}{ki:?} {g:e}");
    row(&format!("{n} one"), &b, &[&|b| vec![ask(at(0.)(b), so, ko), ask(at(w)(b), si, ki)]], want);
    row(&format!("{n} seq"), &b, &[&|b| vec![ask(at(0.)(b), so, ko)], &|b| vec![ask(at(w)(b), si, ki)]], want);
}
/// A bore of radius 4 in a block, its rim `so + si + g` from the block's side; both rounded.
fn bore(g: f64, so: f64, ko: K, si: f64, ki: K) {
    let c = 4. + so + si + g;
    let mk = |c: f64| { let b = scx_make::block(&fr(0., 0., 0., 0., 0.), [mm(30.), mm(20.), mm(H)], &mut PlainCx::new().cx(&Document::default())).unwrap().body;
        op(&b, &frust(fr(c, 10., -1., 0., 0.), 4., 4., 12.), BooleanOp::Subtract) };
    let side = |b: &Brep| edges_at(b, H, |p| p.x.abs() < 1e-6);
    let rim = move |c: f64| move |b: &Brep| edges_at(b, H, move |p| (fmath::hypot(p.x - c, p.y - 10.) - 4.).abs() < 1e-6);
    let far = mk(15.);
    let cut = |e: Vec<EdgeId>, s: f64, k: K| { let v = blend(&far, &[ask(e, s, k)], &mut PlainCx::new().cx(&Document::default())).unwrap().done.body; vol(&far) - vol(&v) };
    let want = vol(&far) - cut(side(&far), so, ko) - cut(rim(15.)(&far), si, ki);
    let b = mk(c);
    let n = format!("bore {so}{ko:?}/{si}{ki:?} {g:e}");
    row(&format!("{n} one"), &b, &[&|b| vec![ask(side(b), so, ko), ask(rim(c)(b), si, ki)]], want);
    row(&format!("{n} seq"), &b, &[&|b| vec![ask(side(b), so, ko)], &|b| vec![ask(rim(c)(b), si, ki)]], want);
}
const KINDS: [(f64, K, f64, K); 7] = [(1.7, K::G2, 1.7, K::G2), (1.2, K::G2, 2.3, K::G2), (1.7, K::G2, 1.7, K::R), (1.7, K::R, 1.7, K::R), (1.2, K::R, 2.3, K::R), (1.7, K::C, 1.7, K::C), (1.2, K::C, 2.3, K::C)];
fn part(set: u32, k: u32, n: u32) {
    PART.with(|p| p.set((k, n)));
    match set {
        0 => tubes(&offs(), &[(0., 0.)], &KINDS[..3], false),
        1 => tubes(&[-1.5e-5, -2.01e-5, -2.5e-5, 2.5e-5], &[(0., 0.), (0., 11.), (0., 90.), (0., 180.), (90., 0.), (211., 13.), (53., 53.)], &[KINDS[0], KINDS[1]], true),
        2 => for (so, ko, si, ki) in KINDS { for g in offs() { block(g, so, ko, si, ki); } },
        3 => tubes(&offs(), &[(0., 37.)], &KINDS[..3], false),
        4 => tubes(&offs(), &[(0., 0.), (0., 37.)], &KINDS[3..], false),
        6 => for (rad, s, outer) in [(15., 1.7, true), (15., 1.2, true), (11.6, 1.7, false), (11.5, 2.3, false)] { for w in [7., 1.] { for k in [K::R, K::G2] {
            let t = if outer { Tube::new(rad, rad - s - w, 0., 0.) } else { Tube::new(rad + s + w, rad, 0., 0.) };
            let (c, _) = corner(rad, if outer { -1. } else { 1. }, 0., s, false);
            row(&format!("rim {s}{k:?} {outer} wide {w} one"), &t.body(), &[&|b| vec![ask(ring(b, rad, H), s, k)]], t.vol() - c);
        } } },
        7 => for (so, ko, si, ki) in [KINDS[0], KINDS[1], KINDS[3], KINDS[4]] { for d in [3e-5, 1e-4, 1e-3, 1e-1] { for over in [3e-5, 1e-3] { for (a, b) in [(0., 0.), (0., 37.)] {
            let ri = RO - so - si - d + over;
            let mut t = Tube::new(RO, ri, a, b); t.ex = d;
            let i = move |b: &Brep| edges_at(b, H, move |p| (fmath::hypot(p.x - d, p.y) - ri).abs() < 1e-6);
            row(&format!("askew {so}{ko:?}/{si}{ki:?} {a}/{b} off {d:e} over {over:e} one"), &t.body(), &[&|b| vec![ask(ring(b, RO, H), so, ko), ask(i(b), si, ki)]], t.vol() - takes(RO, so, ko, true) - takes(ri, si, ki, false));
        } } } },
        _ => for (so, ko, si, ki) in KINDS { for g in offs() { bore(g, so, ko, si, ki); } },
    }
    panic!("PART {set} {k}/{n} done, a failure on purpose: it shows the rows");
}
#[test]
fn set0_00() { part(0, 0, 96); }
#[test]
fn set0_01() { part(0, 1, 96); }
#[test]
fn set0_02() { part(0, 2, 96); }
#[test]
fn set0_03() { part(0, 3, 96); }
#[test]
fn set0_04() { part(0, 4, 96); }
#[test]
fn set0_05() { part(0, 5, 96); }
#[test]
fn set0_06() { part(0, 6, 96); }
#[test]
fn set0_07() { part(0, 7, 96); }
#[test]
fn set0_08() { part(0, 8, 96); }
#[test]
fn set0_09() { part(0, 9, 96); }
#[test]
fn set0_10() { part(0, 10, 96); }
#[test]
fn set0_11() { part(0, 11, 96); }
#[test]
fn set0_12() { part(0, 12, 96); }
#[test]
fn set0_13() { part(0, 13, 96); }
#[test]
fn set0_14() { part(0, 14, 96); }
#[test]
fn set0_15() { part(0, 15, 96); }
#[test]
fn set0_16() { part(0, 16, 96); }
#[test]
fn set0_17() { part(0, 17, 96); }
#[test]
fn set0_18() { part(0, 18, 96); }
#[test]
fn set0_19() { part(0, 19, 96); }
#[test]
fn set0_20() { part(0, 20, 96); }
#[test]
fn set0_21() { part(0, 21, 96); }
#[test]
fn set0_22() { part(0, 22, 96); }
#[test]
fn set0_23() { part(0, 23, 96); }
#[test]
fn set0_24() { part(0, 24, 96); }
#[test]
fn set0_25() { part(0, 25, 96); }
#[test]
fn set0_26() { part(0, 26, 96); }
#[test]
fn set0_27() { part(0, 27, 96); }
#[test]
fn set0_28() { part(0, 28, 96); }
#[test]
fn set0_29() { part(0, 29, 96); }
#[test]
fn set0_30() { part(0, 30, 96); }
#[test]
fn set0_31() { part(0, 31, 96); }
#[test]
fn set0_32() { part(0, 32, 96); }
#[test]
fn set0_33() { part(0, 33, 96); }
#[test]
fn set0_34() { part(0, 34, 96); }
#[test]
fn set0_35() { part(0, 35, 96); }
#[test]
fn set0_36() { part(0, 36, 96); }
#[test]
fn set0_37() { part(0, 37, 96); }
#[test]
fn set0_38() { part(0, 38, 96); }
#[test]
fn set0_39() { part(0, 39, 96); }
#[test]
fn set0_40() { part(0, 40, 96); }
#[test]
fn set0_41() { part(0, 41, 96); }
#[test]
fn set0_42() { part(0, 42, 96); }
#[test]
fn set0_43() { part(0, 43, 96); }
#[test]
fn set0_44() { part(0, 44, 96); }
#[test]
fn set0_45() { part(0, 45, 96); }
#[test]
fn set0_46() { part(0, 46, 96); }
#[test]
fn set0_47() { part(0, 47, 96); }
#[test]
fn set0_48() { part(0, 48, 96); }
#[test]
fn set0_49() { part(0, 49, 96); }
#[test]
fn set0_50() { part(0, 50, 96); }
#[test]
fn set0_51() { part(0, 51, 96); }
#[test]
fn set0_52() { part(0, 52, 96); }
#[test]
fn set0_53() { part(0, 53, 96); }
#[test]
fn set0_54() { part(0, 54, 96); }
#[test]
fn set0_55() { part(0, 55, 96); }
#[test]
fn set0_56() { part(0, 56, 96); }
#[test]
fn set0_57() { part(0, 57, 96); }
#[test]
fn set0_58() { part(0, 58, 96); }
#[test]
fn set0_59() { part(0, 59, 96); }
#[test]
fn set0_60() { part(0, 60, 96); }
#[test]
fn set0_61() { part(0, 61, 96); }
#[test]
fn set0_62() { part(0, 62, 96); }
#[test]
fn set0_63() { part(0, 63, 96); }
#[test]
fn set0_64() { part(0, 64, 96); }
#[test]
fn set0_65() { part(0, 65, 96); }
#[test]
fn set0_66() { part(0, 66, 96); }
#[test]
fn set0_67() { part(0, 67, 96); }
#[test]
fn set0_68() { part(0, 68, 96); }
#[test]
fn set0_69() { part(0, 69, 96); }
#[test]
fn set0_70() { part(0, 70, 96); }
#[test]
fn set0_71() { part(0, 71, 96); }
#[test]
fn set0_72() { part(0, 72, 96); }
#[test]
fn set0_73() { part(0, 73, 96); }
#[test]
fn set0_74() { part(0, 74, 96); }
#[test]
fn set0_75() { part(0, 75, 96); }
#[test]
fn set0_76() { part(0, 76, 96); }
#[test]
fn set0_77() { part(0, 77, 96); }
#[test]
fn set0_78() { part(0, 78, 96); }
#[test]
fn set0_79() { part(0, 79, 96); }
#[test]
fn set0_80() { part(0, 80, 96); }
#[test]
fn set0_81() { part(0, 81, 96); }
#[test]
fn set0_82() { part(0, 82, 96); }
#[test]
fn set0_83() { part(0, 83, 96); }
#[test]
fn set0_84() { part(0, 84, 96); }
#[test]
fn set0_85() { part(0, 85, 96); }
#[test]
fn set0_86() { part(0, 86, 96); }
#[test]
fn set0_87() { part(0, 87, 96); }
#[test]
fn set0_88() { part(0, 88, 96); }
#[test]
fn set0_89() { part(0, 89, 96); }
#[test]
fn set0_90() { part(0, 90, 96); }
#[test]
fn set0_91() { part(0, 91, 96); }
#[test]
fn set0_92() { part(0, 92, 96); }
#[test]
fn set0_93() { part(0, 93, 96); }
#[test]
fn set0_94() { part(0, 94, 96); }
#[test]
fn set0_95() { part(0, 95, 96); }
#[test]
fn set1_00() { part(1, 0, 96); }
#[test]
fn set1_01() { part(1, 1, 96); }
#[test]
fn set1_02() { part(1, 2, 96); }
#[test]
fn set1_03() { part(1, 3, 96); }
#[test]
fn set1_04() { part(1, 4, 96); }
#[test]
fn set1_05() { part(1, 5, 96); }
#[test]
fn set1_06() { part(1, 6, 96); }
#[test]
fn set1_07() { part(1, 7, 96); }
#[test]
fn set1_08() { part(1, 8, 96); }
#[test]
fn set1_09() { part(1, 9, 96); }
#[test]
fn set1_10() { part(1, 10, 96); }
#[test]
fn set1_11() { part(1, 11, 96); }
#[test]
fn set1_12() { part(1, 12, 96); }
#[test]
fn set1_13() { part(1, 13, 96); }
#[test]
fn set1_14() { part(1, 14, 96); }
#[test]
fn set1_15() { part(1, 15, 96); }
#[test]
fn set1_16() { part(1, 16, 96); }
#[test]
fn set1_17() { part(1, 17, 96); }
#[test]
fn set1_18() { part(1, 18, 96); }
#[test]
fn set1_19() { part(1, 19, 96); }
#[test]
fn set1_20() { part(1, 20, 96); }
#[test]
fn set1_21() { part(1, 21, 96); }
#[test]
fn set1_22() { part(1, 22, 96); }
#[test]
fn set1_23() { part(1, 23, 96); }
#[test]
fn set1_24() { part(1, 24, 96); }
#[test]
fn set1_25() { part(1, 25, 96); }
#[test]
fn set1_26() { part(1, 26, 96); }
#[test]
fn set1_27() { part(1, 27, 96); }
#[test]
fn set1_28() { part(1, 28, 96); }
#[test]
fn set1_29() { part(1, 29, 96); }
#[test]
fn set1_30() { part(1, 30, 96); }
#[test]
fn set1_31() { part(1, 31, 96); }
#[test]
fn set1_32() { part(1, 32, 96); }
#[test]
fn set1_33() { part(1, 33, 96); }
#[test]
fn set1_34() { part(1, 34, 96); }
#[test]
fn set1_35() { part(1, 35, 96); }
#[test]
fn set1_36() { part(1, 36, 96); }
#[test]
fn set1_37() { part(1, 37, 96); }
#[test]
fn set1_38() { part(1, 38, 96); }
#[test]
fn set1_39() { part(1, 39, 96); }
#[test]
fn set1_40() { part(1, 40, 96); }
#[test]
fn set1_41() { part(1, 41, 96); }
#[test]
fn set1_42() { part(1, 42, 96); }
#[test]
fn set1_43() { part(1, 43, 96); }
#[test]
fn set1_44() { part(1, 44, 96); }
#[test]
fn set1_45() { part(1, 45, 96); }
#[test]
fn set1_46() { part(1, 46, 96); }
#[test]
fn set1_47() { part(1, 47, 96); }
#[test]
fn set1_48() { part(1, 48, 96); }
#[test]
fn set1_49() { part(1, 49, 96); }
#[test]
fn set1_50() { part(1, 50, 96); }
#[test]
fn set1_51() { part(1, 51, 96); }
#[test]
fn set1_52() { part(1, 52, 96); }
#[test]
fn set1_53() { part(1, 53, 96); }
#[test]
fn set1_54() { part(1, 54, 96); }
#[test]
fn set1_55() { part(1, 55, 96); }
#[test]
fn set1_56() { part(1, 56, 96); }
#[test]
fn set1_57() { part(1, 57, 96); }
#[test]
fn set1_58() { part(1, 58, 96); }
#[test]
fn set1_59() { part(1, 59, 96); }
#[test]
fn set1_60() { part(1, 60, 96); }
#[test]
fn set1_61() { part(1, 61, 96); }
#[test]
fn set1_62() { part(1, 62, 96); }
#[test]
fn set1_63() { part(1, 63, 96); }
#[test]
fn set1_64() { part(1, 64, 96); }
#[test]
fn set1_65() { part(1, 65, 96); }
#[test]
fn set1_66() { part(1, 66, 96); }
#[test]
fn set1_67() { part(1, 67, 96); }
#[test]
fn set1_68() { part(1, 68, 96); }
#[test]
fn set1_69() { part(1, 69, 96); }
#[test]
fn set1_70() { part(1, 70, 96); }
#[test]
fn set1_71() { part(1, 71, 96); }
#[test]
fn set1_72() { part(1, 72, 96); }
#[test]
fn set1_73() { part(1, 73, 96); }
#[test]
fn set1_74() { part(1, 74, 96); }
#[test]
fn set1_75() { part(1, 75, 96); }
#[test]
fn set1_76() { part(1, 76, 96); }
#[test]
fn set1_77() { part(1, 77, 96); }
#[test]
fn set1_78() { part(1, 78, 96); }
#[test]
fn set1_79() { part(1, 79, 96); }
#[test]
fn set1_80() { part(1, 80, 96); }
#[test]
fn set1_81() { part(1, 81, 96); }
#[test]
fn set1_82() { part(1, 82, 96); }
#[test]
fn set1_83() { part(1, 83, 96); }
#[test]
fn set1_84() { part(1, 84, 96); }
#[test]
fn set1_85() { part(1, 85, 96); }
#[test]
fn set1_86() { part(1, 86, 96); }
#[test]
fn set1_87() { part(1, 87, 96); }
#[test]
fn set1_88() { part(1, 88, 96); }
#[test]
fn set1_89() { part(1, 89, 96); }
#[test]
fn set1_90() { part(1, 90, 96); }
#[test]
fn set1_91() { part(1, 91, 96); }
#[test]
fn set1_92() { part(1, 92, 96); }
#[test]
fn set1_93() { part(1, 93, 96); }
#[test]
fn set1_94() { part(1, 94, 96); }
#[test]
fn set1_95() { part(1, 95, 96); }
#[test]
fn set2_00() { part(2, 0, 96); }
#[test]
fn set2_01() { part(2, 1, 96); }
#[test]
fn set2_02() { part(2, 2, 96); }
#[test]
fn set2_03() { part(2, 3, 96); }
#[test]
fn set2_04() { part(2, 4, 96); }
#[test]
fn set2_05() { part(2, 5, 96); }
#[test]
fn set2_06() { part(2, 6, 96); }
#[test]
fn set2_07() { part(2, 7, 96); }
#[test]
fn set2_08() { part(2, 8, 96); }
#[test]
fn set2_09() { part(2, 9, 96); }
#[test]
fn set2_10() { part(2, 10, 96); }
#[test]
fn set2_11() { part(2, 11, 96); }
#[test]
fn set2_12() { part(2, 12, 96); }
#[test]
fn set2_13() { part(2, 13, 96); }
#[test]
fn set2_14() { part(2, 14, 96); }
#[test]
fn set2_15() { part(2, 15, 96); }
#[test]
fn set2_16() { part(2, 16, 96); }
#[test]
fn set2_17() { part(2, 17, 96); }
#[test]
fn set2_18() { part(2, 18, 96); }
#[test]
fn set2_19() { part(2, 19, 96); }
#[test]
fn set2_20() { part(2, 20, 96); }
#[test]
fn set2_21() { part(2, 21, 96); }
#[test]
fn set2_22() { part(2, 22, 96); }
#[test]
fn set2_23() { part(2, 23, 96); }
#[test]
fn set2_24() { part(2, 24, 96); }
#[test]
fn set2_25() { part(2, 25, 96); }
#[test]
fn set2_26() { part(2, 26, 96); }
#[test]
fn set2_27() { part(2, 27, 96); }
#[test]
fn set2_28() { part(2, 28, 96); }
#[test]
fn set2_29() { part(2, 29, 96); }
#[test]
fn set2_30() { part(2, 30, 96); }
#[test]
fn set2_31() { part(2, 31, 96); }
#[test]
fn set2_32() { part(2, 32, 96); }
#[test]
fn set2_33() { part(2, 33, 96); }
#[test]
fn set2_34() { part(2, 34, 96); }
#[test]
fn set2_35() { part(2, 35, 96); }
#[test]
fn set2_36() { part(2, 36, 96); }
#[test]
fn set2_37() { part(2, 37, 96); }
#[test]
fn set2_38() { part(2, 38, 96); }
#[test]
fn set2_39() { part(2, 39, 96); }
#[test]
fn set2_40() { part(2, 40, 96); }
#[test]
fn set2_41() { part(2, 41, 96); }
#[test]
fn set2_42() { part(2, 42, 96); }
#[test]
fn set2_43() { part(2, 43, 96); }
#[test]
fn set2_44() { part(2, 44, 96); }
#[test]
fn set2_45() { part(2, 45, 96); }
#[test]
fn set2_46() { part(2, 46, 96); }
#[test]
fn set2_47() { part(2, 47, 96); }
#[test]
fn set2_48() { part(2, 48, 96); }
#[test]
fn set2_49() { part(2, 49, 96); }
#[test]
fn set2_50() { part(2, 50, 96); }
#[test]
fn set2_51() { part(2, 51, 96); }
#[test]
fn set2_52() { part(2, 52, 96); }
#[test]
fn set2_53() { part(2, 53, 96); }
#[test]
fn set2_54() { part(2, 54, 96); }
#[test]
fn set2_55() { part(2, 55, 96); }
#[test]
fn set2_56() { part(2, 56, 96); }
#[test]
fn set2_57() { part(2, 57, 96); }
#[test]
fn set2_58() { part(2, 58, 96); }
#[test]
fn set2_59() { part(2, 59, 96); }
#[test]
fn set2_60() { part(2, 60, 96); }
#[test]
fn set2_61() { part(2, 61, 96); }
#[test]
fn set2_62() { part(2, 62, 96); }
#[test]
fn set2_63() { part(2, 63, 96); }
#[test]
fn set2_64() { part(2, 64, 96); }
#[test]
fn set2_65() { part(2, 65, 96); }
#[test]
fn set2_66() { part(2, 66, 96); }
#[test]
fn set2_67() { part(2, 67, 96); }
#[test]
fn set2_68() { part(2, 68, 96); }
#[test]
fn set2_69() { part(2, 69, 96); }
#[test]
fn set2_70() { part(2, 70, 96); }
#[test]
fn set2_71() { part(2, 71, 96); }
#[test]
fn set2_72() { part(2, 72, 96); }
#[test]
fn set2_73() { part(2, 73, 96); }
#[test]
fn set2_74() { part(2, 74, 96); }
#[test]
fn set2_75() { part(2, 75, 96); }
#[test]
fn set2_76() { part(2, 76, 96); }
#[test]
fn set2_77() { part(2, 77, 96); }
#[test]
fn set2_78() { part(2, 78, 96); }
#[test]
fn set2_79() { part(2, 79, 96); }
#[test]
fn set2_80() { part(2, 80, 96); }
#[test]
fn set2_81() { part(2, 81, 96); }
#[test]
fn set2_82() { part(2, 82, 96); }
#[test]
fn set2_83() { part(2, 83, 96); }
#[test]
fn set2_84() { part(2, 84, 96); }
#[test]
fn set2_85() { part(2, 85, 96); }
#[test]
fn set2_86() { part(2, 86, 96); }
#[test]
fn set2_87() { part(2, 87, 96); }
#[test]
fn set2_88() { part(2, 88, 96); }
#[test]
fn set2_89() { part(2, 89, 96); }
#[test]
fn set2_90() { part(2, 90, 96); }
#[test]
fn set2_91() { part(2, 91, 96); }
#[test]
fn set2_92() { part(2, 92, 96); }
#[test]
fn set2_93() { part(2, 93, 96); }
#[test]
fn set2_94() { part(2, 94, 96); }
#[test]
fn set2_95() { part(2, 95, 96); }
#[test]
fn set3_00() { part(3, 0, 96); }
#[test]
fn set3_01() { part(3, 1, 96); }
#[test]
fn set3_02() { part(3, 2, 96); }
#[test]
fn set3_03() { part(3, 3, 96); }
#[test]
fn set3_04() { part(3, 4, 96); }
#[test]
fn set3_05() { part(3, 5, 96); }
#[test]
fn set3_06() { part(3, 6, 96); }
#[test]
fn set3_07() { part(3, 7, 96); }
#[test]
fn set3_08() { part(3, 8, 96); }
#[test]
fn set3_09() { part(3, 9, 96); }
#[test]
fn set3_10() { part(3, 10, 96); }
#[test]
fn set3_11() { part(3, 11, 96); }
#[test]
fn set3_12() { part(3, 12, 96); }
#[test]
fn set3_13() { part(3, 13, 96); }
#[test]
fn set3_14() { part(3, 14, 96); }
#[test]
fn set3_15() { part(3, 15, 96); }
#[test]
fn set3_16() { part(3, 16, 96); }
#[test]
fn set3_17() { part(3, 17, 96); }
#[test]
fn set3_18() { part(3, 18, 96); }
#[test]
fn set3_19() { part(3, 19, 96); }
#[test]
fn set3_20() { part(3, 20, 96); }
#[test]
fn set3_21() { part(3, 21, 96); }
#[test]
fn set3_22() { part(3, 22, 96); }
#[test]
fn set3_23() { part(3, 23, 96); }
#[test]
fn set3_24() { part(3, 24, 96); }
#[test]
fn set3_25() { part(3, 25, 96); }
#[test]
fn set3_26() { part(3, 26, 96); }
#[test]
fn set3_27() { part(3, 27, 96); }
#[test]
fn set3_28() { part(3, 28, 96); }
#[test]
fn set3_29() { part(3, 29, 96); }
#[test]
fn set3_30() { part(3, 30, 96); }
#[test]
fn set3_31() { part(3, 31, 96); }
#[test]
fn set3_32() { part(3, 32, 96); }
#[test]
fn set3_33() { part(3, 33, 96); }
#[test]
fn set3_34() { part(3, 34, 96); }
#[test]
fn set3_35() { part(3, 35, 96); }
#[test]
fn set3_36() { part(3, 36, 96); }
#[test]
fn set3_37() { part(3, 37, 96); }
#[test]
fn set3_38() { part(3, 38, 96); }
#[test]
fn set3_39() { part(3, 39, 96); }
#[test]
fn set3_40() { part(3, 40, 96); }
#[test]
fn set3_41() { part(3, 41, 96); }
#[test]
fn set3_42() { part(3, 42, 96); }
#[test]
fn set3_43() { part(3, 43, 96); }
#[test]
fn set3_44() { part(3, 44, 96); }
#[test]
fn set3_45() { part(3, 45, 96); }
#[test]
fn set3_46() { part(3, 46, 96); }
#[test]
fn set3_47() { part(3, 47, 96); }
#[test]
fn set3_48() { part(3, 48, 96); }
#[test]
fn set3_49() { part(3, 49, 96); }
#[test]
fn set3_50() { part(3, 50, 96); }
#[test]
fn set3_51() { part(3, 51, 96); }
#[test]
fn set3_52() { part(3, 52, 96); }
#[test]
fn set3_53() { part(3, 53, 96); }
#[test]
fn set3_54() { part(3, 54, 96); }
#[test]
fn set3_55() { part(3, 55, 96); }
#[test]
fn set3_56() { part(3, 56, 96); }
#[test]
fn set3_57() { part(3, 57, 96); }
#[test]
fn set3_58() { part(3, 58, 96); }
#[test]
fn set3_59() { part(3, 59, 96); }
#[test]
fn set3_60() { part(3, 60, 96); }
#[test]
fn set3_61() { part(3, 61, 96); }
#[test]
fn set3_62() { part(3, 62, 96); }
#[test]
fn set3_63() { part(3, 63, 96); }
#[test]
fn set3_64() { part(3, 64, 96); }
#[test]
fn set3_65() { part(3, 65, 96); }
#[test]
fn set3_66() { part(3, 66, 96); }
#[test]
fn set3_67() { part(3, 67, 96); }
#[test]
fn set3_68() { part(3, 68, 96); }
#[test]
fn set3_69() { part(3, 69, 96); }
#[test]
fn set3_70() { part(3, 70, 96); }
#[test]
fn set3_71() { part(3, 71, 96); }
#[test]
fn set3_72() { part(3, 72, 96); }
#[test]
fn set3_73() { part(3, 73, 96); }
#[test]
fn set3_74() { part(3, 74, 96); }
#[test]
fn set3_75() { part(3, 75, 96); }
#[test]
fn set3_76() { part(3, 76, 96); }
#[test]
fn set3_77() { part(3, 77, 96); }
#[test]
fn set3_78() { part(3, 78, 96); }
#[test]
fn set3_79() { part(3, 79, 96); }
#[test]
fn set3_80() { part(3, 80, 96); }
#[test]
fn set3_81() { part(3, 81, 96); }
#[test]
fn set3_82() { part(3, 82, 96); }
#[test]
fn set3_83() { part(3, 83, 96); }
#[test]
fn set3_84() { part(3, 84, 96); }
#[test]
fn set3_85() { part(3, 85, 96); }
#[test]
fn set3_86() { part(3, 86, 96); }
#[test]
fn set3_87() { part(3, 87, 96); }
#[test]
fn set3_88() { part(3, 88, 96); }
#[test]
fn set3_89() { part(3, 89, 96); }
#[test]
fn set3_90() { part(3, 90, 96); }
#[test]
fn set3_91() { part(3, 91, 96); }
#[test]
fn set3_92() { part(3, 92, 96); }
#[test]
fn set3_93() { part(3, 93, 96); }
#[test]
fn set3_94() { part(3, 94, 96); }
#[test]
fn set3_95() { part(3, 95, 96); }
#[test]
fn set4_00() { part(4, 0, 96); }
#[test]
fn set4_01() { part(4, 1, 96); }
#[test]
fn set4_02() { part(4, 2, 96); }
#[test]
fn set4_03() { part(4, 3, 96); }
#[test]
fn set4_04() { part(4, 4, 96); }
#[test]
fn set4_05() { part(4, 5, 96); }
#[test]
fn set4_06() { part(4, 6, 96); }
#[test]
fn set4_07() { part(4, 7, 96); }
#[test]
fn set4_08() { part(4, 8, 96); }
#[test]
fn set4_09() { part(4, 9, 96); }
#[test]
fn set4_10() { part(4, 10, 96); }
#[test]
fn set4_11() { part(4, 11, 96); }
#[test]
fn set4_12() { part(4, 12, 96); }
#[test]
fn set4_13() { part(4, 13, 96); }
#[test]
fn set4_14() { part(4, 14, 96); }
#[test]
fn set4_15() { part(4, 15, 96); }
#[test]
fn set4_16() { part(4, 16, 96); }
#[test]
fn set4_17() { part(4, 17, 96); }
#[test]
fn set4_18() { part(4, 18, 96); }
#[test]
fn set4_19() { part(4, 19, 96); }
#[test]
fn set4_20() { part(4, 20, 96); }
#[test]
fn set4_21() { part(4, 21, 96); }
#[test]
fn set4_22() { part(4, 22, 96); }
#[test]
fn set4_23() { part(4, 23, 96); }
#[test]
fn set4_24() { part(4, 24, 96); }
#[test]
fn set4_25() { part(4, 25, 96); }
#[test]
fn set4_26() { part(4, 26, 96); }
#[test]
fn set4_27() { part(4, 27, 96); }
#[test]
fn set4_28() { part(4, 28, 96); }
#[test]
fn set4_29() { part(4, 29, 96); }
#[test]
fn set4_30() { part(4, 30, 96); }
#[test]
fn set4_31() { part(4, 31, 96); }
#[test]
fn set4_32() { part(4, 32, 96); }
#[test]
fn set4_33() { part(4, 33, 96); }
#[test]
fn set4_34() { part(4, 34, 96); }
#[test]
fn set4_35() { part(4, 35, 96); }
#[test]
fn set4_36() { part(4, 36, 96); }
#[test]
fn set4_37() { part(4, 37, 96); }
#[test]
fn set4_38() { part(4, 38, 96); }
#[test]
fn set4_39() { part(4, 39, 96); }
#[test]
fn set4_40() { part(4, 40, 96); }
#[test]
fn set4_41() { part(4, 41, 96); }
#[test]
fn set4_42() { part(4, 42, 96); }
#[test]
fn set4_43() { part(4, 43, 96); }
#[test]
fn set4_44() { part(4, 44, 96); }
#[test]
fn set4_45() { part(4, 45, 96); }
#[test]
fn set4_46() { part(4, 46, 96); }
#[test]
fn set4_47() { part(4, 47, 96); }
#[test]
fn set4_48() { part(4, 48, 96); }
#[test]
fn set4_49() { part(4, 49, 96); }
#[test]
fn set4_50() { part(4, 50, 96); }
#[test]
fn set4_51() { part(4, 51, 96); }
#[test]
fn set4_52() { part(4, 52, 96); }
#[test]
fn set4_53() { part(4, 53, 96); }
#[test]
fn set4_54() { part(4, 54, 96); }
#[test]
fn set4_55() { part(4, 55, 96); }
#[test]
fn set4_56() { part(4, 56, 96); }
#[test]
fn set4_57() { part(4, 57, 96); }
#[test]
fn set4_58() { part(4, 58, 96); }
#[test]
fn set4_59() { part(4, 59, 96); }
#[test]
fn set4_60() { part(4, 60, 96); }
#[test]
fn set4_61() { part(4, 61, 96); }
#[test]
fn set4_62() { part(4, 62, 96); }
#[test]
fn set4_63() { part(4, 63, 96); }
#[test]
fn set4_64() { part(4, 64, 96); }
#[test]
fn set4_65() { part(4, 65, 96); }
#[test]
fn set4_66() { part(4, 66, 96); }
#[test]
fn set4_67() { part(4, 67, 96); }
#[test]
fn set4_68() { part(4, 68, 96); }
#[test]
fn set4_69() { part(4, 69, 96); }
#[test]
fn set4_70() { part(4, 70, 96); }
#[test]
fn set4_71() { part(4, 71, 96); }
#[test]
fn set4_72() { part(4, 72, 96); }
#[test]
fn set4_73() { part(4, 73, 96); }
#[test]
fn set4_74() { part(4, 74, 96); }
#[test]
fn set4_75() { part(4, 75, 96); }
#[test]
fn set4_76() { part(4, 76, 96); }
#[test]
fn set4_77() { part(4, 77, 96); }
#[test]
fn set4_78() { part(4, 78, 96); }
#[test]
fn set4_79() { part(4, 79, 96); }
#[test]
fn set4_80() { part(4, 80, 96); }
#[test]
fn set4_81() { part(4, 81, 96); }
#[test]
fn set4_82() { part(4, 82, 96); }
#[test]
fn set4_83() { part(4, 83, 96); }
#[test]
fn set4_84() { part(4, 84, 96); }
#[test]
fn set4_85() { part(4, 85, 96); }
#[test]
fn set4_86() { part(4, 86, 96); }
#[test]
fn set4_87() { part(4, 87, 96); }
#[test]
fn set4_88() { part(4, 88, 96); }
#[test]
fn set4_89() { part(4, 89, 96); }
#[test]
fn set4_90() { part(4, 90, 96); }
#[test]
fn set4_91() { part(4, 91, 96); }
#[test]
fn set4_92() { part(4, 92, 96); }
#[test]
fn set4_93() { part(4, 93, 96); }
#[test]
fn set4_94() { part(4, 94, 96); }
#[test]
fn set4_95() { part(4, 95, 96); }
#[test]
fn set5_00() { part(5, 0, 96); }
#[test]
fn set5_01() { part(5, 1, 96); }
#[test]
fn set5_02() { part(5, 2, 96); }
#[test]
fn set5_03() { part(5, 3, 96); }
#[test]
fn set5_04() { part(5, 4, 96); }
#[test]
fn set5_05() { part(5, 5, 96); }
#[test]
fn set5_06() { part(5, 6, 96); }
#[test]
fn set5_07() { part(5, 7, 96); }
#[test]
fn set5_08() { part(5, 8, 96); }
#[test]
fn set5_09() { part(5, 9, 96); }
#[test]
fn set5_10() { part(5, 10, 96); }
#[test]
fn set5_11() { part(5, 11, 96); }
#[test]
fn set5_12() { part(5, 12, 96); }
#[test]
fn set5_13() { part(5, 13, 96); }
#[test]
fn set5_14() { part(5, 14, 96); }
#[test]
fn set5_15() { part(5, 15, 96); }
#[test]
fn set5_16() { part(5, 16, 96); }
#[test]
fn set5_17() { part(5, 17, 96); }
#[test]
fn set5_18() { part(5, 18, 96); }
#[test]
fn set5_19() { part(5, 19, 96); }
#[test]
fn set5_20() { part(5, 20, 96); }
#[test]
fn set5_21() { part(5, 21, 96); }
#[test]
fn set5_22() { part(5, 22, 96); }
#[test]
fn set5_23() { part(5, 23, 96); }
#[test]
fn set5_24() { part(5, 24, 96); }
#[test]
fn set5_25() { part(5, 25, 96); }
#[test]
fn set5_26() { part(5, 26, 96); }
#[test]
fn set5_27() { part(5, 27, 96); }
#[test]
fn set5_28() { part(5, 28, 96); }
#[test]
fn set5_29() { part(5, 29, 96); }
#[test]
fn set5_30() { part(5, 30, 96); }
#[test]
fn set5_31() { part(5, 31, 96); }
#[test]
fn set5_32() { part(5, 32, 96); }
#[test]
fn set5_33() { part(5, 33, 96); }
#[test]
fn set5_34() { part(5, 34, 96); }
#[test]
fn set5_35() { part(5, 35, 96); }
#[test]
fn set5_36() { part(5, 36, 96); }
#[test]
fn set5_37() { part(5, 37, 96); }
#[test]
fn set5_38() { part(5, 38, 96); }
#[test]
fn set5_39() { part(5, 39, 96); }
#[test]
fn set5_40() { part(5, 40, 96); }
#[test]
fn set5_41() { part(5, 41, 96); }
#[test]
fn set5_42() { part(5, 42, 96); }
#[test]
fn set5_43() { part(5, 43, 96); }
#[test]
fn set5_44() { part(5, 44, 96); }
#[test]
fn set5_45() { part(5, 45, 96); }
#[test]
fn set5_46() { part(5, 46, 96); }
#[test]
fn set5_47() { part(5, 47, 96); }
#[test]
fn set5_48() { part(5, 48, 96); }
#[test]
fn set5_49() { part(5, 49, 96); }
#[test]
fn set5_50() { part(5, 50, 96); }
#[test]
fn set5_51() { part(5, 51, 96); }
#[test]
fn set5_52() { part(5, 52, 96); }
#[test]
fn set5_53() { part(5, 53, 96); }
#[test]
fn set5_54() { part(5, 54, 96); }
#[test]
fn set5_55() { part(5, 55, 96); }
#[test]
fn set5_56() { part(5, 56, 96); }
#[test]
fn set5_57() { part(5, 57, 96); }
#[test]
fn set5_58() { part(5, 58, 96); }
#[test]
fn set5_59() { part(5, 59, 96); }
#[test]
fn set5_60() { part(5, 60, 96); }
#[test]
fn set5_61() { part(5, 61, 96); }
#[test]
fn set5_62() { part(5, 62, 96); }
#[test]
fn set5_63() { part(5, 63, 96); }
#[test]
fn set5_64() { part(5, 64, 96); }
#[test]
fn set5_65() { part(5, 65, 96); }
#[test]
fn set5_66() { part(5, 66, 96); }
#[test]
fn set5_67() { part(5, 67, 96); }
#[test]
fn set5_68() { part(5, 68, 96); }
#[test]
fn set5_69() { part(5, 69, 96); }
#[test]
fn set5_70() { part(5, 70, 96); }
#[test]
fn set5_71() { part(5, 71, 96); }
#[test]
fn set5_72() { part(5, 72, 96); }
#[test]
fn set5_73() { part(5, 73, 96); }
#[test]
fn set5_74() { part(5, 74, 96); }
#[test]
fn set5_75() { part(5, 75, 96); }
#[test]
fn set5_76() { part(5, 76, 96); }
#[test]
fn set5_77() { part(5, 77, 96); }
#[test]
fn set5_78() { part(5, 78, 96); }
#[test]
fn set5_79() { part(5, 79, 96); }
#[test]
fn set5_80() { part(5, 80, 96); }
#[test]
fn set5_81() { part(5, 81, 96); }
#[test]
fn set5_82() { part(5, 82, 96); }
#[test]
fn set5_83() { part(5, 83, 96); }
#[test]
fn set5_84() { part(5, 84, 96); }
#[test]
fn set5_85() { part(5, 85, 96); }
#[test]
fn set5_86() { part(5, 86, 96); }
#[test]
fn set5_87() { part(5, 87, 96); }
#[test]
fn set5_88() { part(5, 88, 96); }
#[test]
fn set5_89() { part(5, 89, 96); }
#[test]
fn set5_90() { part(5, 90, 96); }
#[test]
fn set5_91() { part(5, 91, 96); }
#[test]
fn set5_92() { part(5, 92, 96); }
#[test]
fn set5_93() { part(5, 93, 96); }
#[test]
fn set5_94() { part(5, 94, 96); }
#[test]
fn set5_95() { part(5, 95, 96); }
#[test]
fn set6_00() { part(6, 0, 96); }
#[test]
fn set6_01() { part(6, 1, 96); }
#[test]
fn set6_02() { part(6, 2, 96); }
#[test]
fn set6_03() { part(6, 3, 96); }
#[test]
fn set6_04() { part(6, 4, 96); }
#[test]
fn set6_05() { part(6, 5, 96); }
#[test]
fn set6_06() { part(6, 6, 96); }
#[test]
fn set6_07() { part(6, 7, 96); }
#[test]
fn set6_08() { part(6, 8, 96); }
#[test]
fn set6_09() { part(6, 9, 96); }
#[test]
fn set6_10() { part(6, 10, 96); }
#[test]
fn set6_11() { part(6, 11, 96); }
#[test]
fn set6_12() { part(6, 12, 96); }
#[test]
fn set6_13() { part(6, 13, 96); }
#[test]
fn set6_14() { part(6, 14, 96); }
#[test]
fn set6_15() { part(6, 15, 96); }
#[test]
fn set6_16() { part(6, 16, 96); }
#[test]
fn set6_17() { part(6, 17, 96); }
#[test]
fn set6_18() { part(6, 18, 96); }
#[test]
fn set6_19() { part(6, 19, 96); }
#[test]
fn set6_20() { part(6, 20, 96); }
#[test]
fn set6_21() { part(6, 21, 96); }
#[test]
fn set6_22() { part(6, 22, 96); }
#[test]
fn set6_23() { part(6, 23, 96); }
#[test]
fn set6_24() { part(6, 24, 96); }
#[test]
fn set6_25() { part(6, 25, 96); }
#[test]
fn set6_26() { part(6, 26, 96); }
#[test]
fn set6_27() { part(6, 27, 96); }
#[test]
fn set6_28() { part(6, 28, 96); }
#[test]
fn set6_29() { part(6, 29, 96); }
#[test]
fn set6_30() { part(6, 30, 96); }
#[test]
fn set6_31() { part(6, 31, 96); }
#[test]
fn set6_32() { part(6, 32, 96); }
#[test]
fn set6_33() { part(6, 33, 96); }
#[test]
fn set6_34() { part(6, 34, 96); }
#[test]
fn set6_35() { part(6, 35, 96); }
#[test]
fn set6_36() { part(6, 36, 96); }
#[test]
fn set6_37() { part(6, 37, 96); }
#[test]
fn set6_38() { part(6, 38, 96); }
#[test]
fn set6_39() { part(6, 39, 96); }
#[test]
fn set6_40() { part(6, 40, 96); }
#[test]
fn set6_41() { part(6, 41, 96); }
#[test]
fn set6_42() { part(6, 42, 96); }
#[test]
fn set6_43() { part(6, 43, 96); }
#[test]
fn set6_44() { part(6, 44, 96); }
#[test]
fn set6_45() { part(6, 45, 96); }
#[test]
fn set6_46() { part(6, 46, 96); }
#[test]
fn set6_47() { part(6, 47, 96); }
#[test]
fn set6_48() { part(6, 48, 96); }
#[test]
fn set6_49() { part(6, 49, 96); }
#[test]
fn set6_50() { part(6, 50, 96); }
#[test]
fn set6_51() { part(6, 51, 96); }
#[test]
fn set6_52() { part(6, 52, 96); }
#[test]
fn set6_53() { part(6, 53, 96); }
#[test]
fn set6_54() { part(6, 54, 96); }
#[test]
fn set6_55() { part(6, 55, 96); }
#[test]
fn set6_56() { part(6, 56, 96); }
#[test]
fn set6_57() { part(6, 57, 96); }
#[test]
fn set6_58() { part(6, 58, 96); }
#[test]
fn set6_59() { part(6, 59, 96); }
#[test]
fn set6_60() { part(6, 60, 96); }
#[test]
fn set6_61() { part(6, 61, 96); }
#[test]
fn set6_62() { part(6, 62, 96); }
#[test]
fn set6_63() { part(6, 63, 96); }
#[test]
fn set6_64() { part(6, 64, 96); }
#[test]
fn set6_65() { part(6, 65, 96); }
#[test]
fn set6_66() { part(6, 66, 96); }
#[test]
fn set6_67() { part(6, 67, 96); }
#[test]
fn set6_68() { part(6, 68, 96); }
#[test]
fn set6_69() { part(6, 69, 96); }
#[test]
fn set6_70() { part(6, 70, 96); }
#[test]
fn set6_71() { part(6, 71, 96); }
#[test]
fn set6_72() { part(6, 72, 96); }
#[test]
fn set6_73() { part(6, 73, 96); }
#[test]
fn set6_74() { part(6, 74, 96); }
#[test]
fn set6_75() { part(6, 75, 96); }
#[test]
fn set6_76() { part(6, 76, 96); }
#[test]
fn set6_77() { part(6, 77, 96); }
#[test]
fn set6_78() { part(6, 78, 96); }
#[test]
fn set6_79() { part(6, 79, 96); }
#[test]
fn set6_80() { part(6, 80, 96); }
#[test]
fn set6_81() { part(6, 81, 96); }
#[test]
fn set6_82() { part(6, 82, 96); }
#[test]
fn set6_83() { part(6, 83, 96); }
#[test]
fn set6_84() { part(6, 84, 96); }
#[test]
fn set6_85() { part(6, 85, 96); }
#[test]
fn set6_86() { part(6, 86, 96); }
#[test]
fn set6_87() { part(6, 87, 96); }
#[test]
fn set6_88() { part(6, 88, 96); }
#[test]
fn set6_89() { part(6, 89, 96); }
#[test]
fn set6_90() { part(6, 90, 96); }
#[test]
fn set6_91() { part(6, 91, 96); }
#[test]
fn set6_92() { part(6, 92, 96); }
#[test]
fn set6_93() { part(6, 93, 96); }
#[test]
fn set6_94() { part(6, 94, 96); }
#[test]
fn set6_95() { part(6, 95, 96); }
#[test]
fn set7_00() { part(7, 0, 96); }
#[test]
fn set7_01() { part(7, 1, 96); }
#[test]
fn set7_02() { part(7, 2, 96); }
#[test]
fn set7_03() { part(7, 3, 96); }
#[test]
fn set7_04() { part(7, 4, 96); }
#[test]
fn set7_05() { part(7, 5, 96); }
#[test]
fn set7_06() { part(7, 6, 96); }
#[test]
fn set7_07() { part(7, 7, 96); }
#[test]
fn set7_08() { part(7, 8, 96); }
#[test]
fn set7_09() { part(7, 9, 96); }
#[test]
fn set7_10() { part(7, 10, 96); }
#[test]
fn set7_11() { part(7, 11, 96); }
#[test]
fn set7_12() { part(7, 12, 96); }
#[test]
fn set7_13() { part(7, 13, 96); }
#[test]
fn set7_14() { part(7, 14, 96); }
#[test]
fn set7_15() { part(7, 15, 96); }
#[test]
fn set7_16() { part(7, 16, 96); }
#[test]
fn set7_17() { part(7, 17, 96); }
#[test]
fn set7_18() { part(7, 18, 96); }
#[test]
fn set7_19() { part(7, 19, 96); }
#[test]
fn set7_20() { part(7, 20, 96); }
#[test]
fn set7_21() { part(7, 21, 96); }
#[test]
fn set7_22() { part(7, 22, 96); }
#[test]
fn set7_23() { part(7, 23, 96); }
#[test]
fn set7_24() { part(7, 24, 96); }
#[test]
fn set7_25() { part(7, 25, 96); }
#[test]
fn set7_26() { part(7, 26, 96); }
#[test]
fn set7_27() { part(7, 27, 96); }
#[test]
fn set7_28() { part(7, 28, 96); }
#[test]
fn set7_29() { part(7, 29, 96); }
#[test]
fn set7_30() { part(7, 30, 96); }
#[test]
fn set7_31() { part(7, 31, 96); }
#[test]
fn set7_32() { part(7, 32, 96); }
#[test]
fn set7_33() { part(7, 33, 96); }
#[test]
fn set7_34() { part(7, 34, 96); }
#[test]
fn set7_35() { part(7, 35, 96); }
#[test]
fn set7_36() { part(7, 36, 96); }
#[test]
fn set7_37() { part(7, 37, 96); }
#[test]
fn set7_38() { part(7, 38, 96); }
#[test]
fn set7_39() { part(7, 39, 96); }
#[test]
fn set7_40() { part(7, 40, 96); }
#[test]
fn set7_41() { part(7, 41, 96); }
#[test]
fn set7_42() { part(7, 42, 96); }
#[test]
fn set7_43() { part(7, 43, 96); }
#[test]
fn set7_44() { part(7, 44, 96); }
#[test]
fn set7_45() { part(7, 45, 96); }
#[test]
fn set7_46() { part(7, 46, 96); }
#[test]
fn set7_47() { part(7, 47, 96); }
#[test]
fn set7_48() { part(7, 48, 96); }
#[test]
fn set7_49() { part(7, 49, 96); }
#[test]
fn set7_50() { part(7, 50, 96); }
#[test]
fn set7_51() { part(7, 51, 96); }
#[test]
fn set7_52() { part(7, 52, 96); }
#[test]
fn set7_53() { part(7, 53, 96); }
#[test]
fn set7_54() { part(7, 54, 96); }
#[test]
fn set7_55() { part(7, 55, 96); }
#[test]
fn set7_56() { part(7, 56, 96); }
#[test]
fn set7_57() { part(7, 57, 96); }
#[test]
fn set7_58() { part(7, 58, 96); }
#[test]
fn set7_59() { part(7, 59, 96); }
#[test]
fn set7_60() { part(7, 60, 96); }
#[test]
fn set7_61() { part(7, 61, 96); }
#[test]
fn set7_62() { part(7, 62, 96); }
#[test]
fn set7_63() { part(7, 63, 96); }
#[test]
fn set7_64() { part(7, 64, 96); }
#[test]
fn set7_65() { part(7, 65, 96); }
#[test]
fn set7_66() { part(7, 66, 96); }
#[test]
fn set7_67() { part(7, 67, 96); }
#[test]
fn set7_68() { part(7, 68, 96); }
#[test]
fn set7_69() { part(7, 69, 96); }
#[test]
fn set7_70() { part(7, 70, 96); }
#[test]
fn set7_71() { part(7, 71, 96); }
#[test]
fn set7_72() { part(7, 72, 96); }
#[test]
fn set7_73() { part(7, 73, 96); }
#[test]
fn set7_74() { part(7, 74, 96); }
#[test]
fn set7_75() { part(7, 75, 96); }
#[test]
fn set7_76() { part(7, 76, 96); }
#[test]
fn set7_77() { part(7, 77, 96); }
#[test]
fn set7_78() { part(7, 78, 96); }
#[test]
fn set7_79() { part(7, 79, 96); }
#[test]
fn set7_80() { part(7, 80, 96); }
#[test]
fn set7_81() { part(7, 81, 96); }
#[test]
fn set7_82() { part(7, 82, 96); }
#[test]
fn set7_83() { part(7, 83, 96); }
#[test]
fn set7_84() { part(7, 84, 96); }
#[test]
fn set7_85() { part(7, 85, 96); }
#[test]
fn set7_86() { part(7, 86, 96); }
#[test]
fn set7_87() { part(7, 87, 96); }
#[test]
fn set7_88() { part(7, 88, 96); }
#[test]
fn set7_89() { part(7, 89, 96); }
#[test]
fn set7_90() { part(7, 90, 96); }
#[test]
fn set7_91() { part(7, 91, 96); }
#[test]
fn set7_92() { part(7, 92, 96); }
#[test]
fn set7_93() { part(7, 93, 96); }
#[test]
fn set7_94() { part(7, 94, 96); }
#[test]
fn set7_95() { part(7, 95, 96); }
