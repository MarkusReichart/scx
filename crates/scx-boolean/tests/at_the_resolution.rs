// Written for solidcorex. Apache-2.0.
//! A wall, a floor, a gap or a step exactly the resolution thick stays, and only what is thinner goes
//! (Brett's D190, row PF10945).

#![allow(clippy::unwrap_used, clippy::panic)]

use core::f64::consts::PI;
use scx_boolean::{BooleanOp, boolean};
use scx_brep::op::{Cx, NoTrace, PlainCx, Scratch, Settings};
use scx_brep::{Brep, Document};
use scx_mass::RelAccuracy;
use scx_num::budget::{Budget, Stop};
use scx_num::cert::Proofs;
use scx_num::frame::Frame;
use scx_num::math::Affine;
use scx_num::units::{Length, Resolution};
use scx_num::vector3d::{Point3, Vec3};
use scx_testkit::bodies::made::{block, cylinder};

/// Where a shape stands: `o` off the origin, along the axes or in a turned frame.
struct Place {
    o: [f64; 3],
    turned: bool,
}
impl Place {
    fn at(&self, l: [f64; 3]) -> Frame {
        let (x, z) = if self.turned {
            (Vec3::new(0.8, 0.6, 0.0), Vec3::new(0.36, -0.48, 0.8))
        } else {
            (Vec3::new(1.0, 0.0, 0.0), Vec3::new(0.0, 0.0, 1.0))
        };
        let y = z.cross(x);
        let q = [self.o[0] + l[0], self.o[1] + l[1], self.o[2] + l[2]];
        let p = x * q[0] + y * q[1] + z * q[2];
        Frame::new(Point3::new(p.x, p.y, p.z), z, x).unwrap()
    }
    fn boxed(&self, l: [f64; 3], s: [f64; 3]) -> Brep {
        block(&self.at(l), s.map(Length::from_mm), &Document::default())
            .unwrap()
            .body
    }
    fn cyl(&self, l: [f64; 3], r: f64, h: f64) -> Brep {
        cylinder(
            &self.at(l),
            Length::from_mm(r),
            Length::from_mm(h),
            &Document::default(),
        )
        .unwrap()
        .body
    }
}

/// Operands, operation, volume with the thin piece (or gap) kept, volume the piece holds (signed).
fn shape(name: &str, p: &Place, s: f64, t: f64, nudge: f64) -> (Brep, Brep, BooleanOp, f64, f64) {
    let [w, d, h] = [0.6 * s, 0.4 * s, 0.25 * s];
    // The nudge is in units in the last place of the largest coordinate there.
    let big = p.o.iter().fold(w, |m: f64, x| m.max(x.abs() + w));
    let t = t + nudge * big * f64::EPSILON * 0.5;
    let blk = p.boxed([0.0; 3], [w, d, h]);
    let whole = w * d * h;
    let deep = h - t;
    match name {
        "hole" => {
            let r = 0.05 * s;
            let a = PI * r * r;
            let tool = p.cyl([0.3 * s, 0.2 * s, h - deep], r, deep + 0.1 * s);
            (blk, tool, BooleanOp::Subtract, whole - a * deep, a * t)
        }
        "pocket" => {
            let a = 0.01 * s * s;
            let tool = p.boxed(
                [0.2 * s, 0.1 * s, h - deep],
                [0.1 * s, 0.1 * s, deep + 0.1 * s],
            );
            (blk, tool, BooleanOp::Subtract, whole - a * deep, a * t)
        }
        "slot" => {
            let a = 0.1 * s * d;
            let tool = p.boxed(
                [0.2 * s, -0.1 * s, h - deep],
                [0.1 * s, d + 0.2 * s, deep + 0.1 * s],
            );
            (blk, tool, BooleanOp::Subtract, whole - a * deep, a * t)
        }
        "wall" => {
            let wide = 0.1 * s;
            let tool = p.boxed(
                [w - (w - t), 0.1 * s, -0.1 * s],
                [wide - t, 0.2 * s, h + 0.2 * s],
            );
            (
                blk,
                tool,
                BooleanOp::Subtract,
                whole - (wide - t) * 0.2 * s * h,
                t * 0.2 * s * h,
            )
        }
        "slab" => {
            let tool = p.boxed(
                [w - (w - t), -0.1 * s, -0.1 * s],
                [0.1 * s - t, d + 0.2 * s, h + 0.2 * s],
            );
            (
                blk,
                tool,
                BooleanOp::Subtract,
                whole - (0.1 * s - t) * d * h,
                t * d * h,
            )
        }
        "gap" => {
            let b = p.boxed([w + t, 0.1 * s, 0.1 * s], [0.2 * s, 0.1 * s, 0.1 * s]);
            (
                blk,
                b,
                BooleanOp::Union,
                whole + 0.002 * s * s * s,
                -t * 0.01 * s * s,
            )
        }
        "gaprod" => {
            let r = 0.05 * s;
            let b = p.cyl([0.3 * s, 0.2 * s, h + t], r, 0.1 * s);
            (
                blk,
                b,
                BooleanOp::Union,
                whole + PI * r * r * 0.1 * s,
                -t * PI * r * r,
            )
        }
        "blind" => {
            let r = 0.05 * s;
            let a = PI * r * r;
            let low = p.cyl([0.3 * s, 0.2 * s, -0.1 * s], r, 0.225 * s - 0.5 * t);
            let blk = boolean(
                &blk,
                &low,
                BooleanOp::Subtract,
                &mut PlainCx::new().cx(&Document::default()),
            )
            .unwrap()
            .body;
            let up = p.cyl([0.3 * s, 0.2 * s, 0.125 * s + 0.5 * t], r, 0.225 * s);
            (blk, up, BooleanOp::Subtract, whole - a * (h - t), a * t)
        }
        "lap" => {
            let b = p.boxed([w - t, 0.1 * s, 0.1 * s], [0.2 * s, 0.1 * s, 0.1 * s]);
            (
                blk,
                b,
                BooleanOp::Intersect,
                t * 0.01 * s * s,
                t * 0.01 * s * s,
            )
        }
        "rod" => {
            // a rod lying over the top
            let r = 0.05 * s;
            let mut at = p.at([0.2 * s, 0.2 * s, h + t + r]);
            at = Frame::new(at.origin(), at.x().as_vec(), at.y().as_vec()).unwrap();
            let len = 0.2 * s;
            let b = cylinder(
                &at,
                Length::from_mm(r),
                Length::from_mm(len),
                &Document::default(),
            )
            .unwrap()
            .body;
            (blk, b, BooleanOp::Union, whole + PI * r * r * len, 0.0)
        }
        "step" => {
            // a boss that stands out over the side
            let b = p.boxed([w - 0.1 * s + t, 0.1 * s, h], [0.1 * s; 3]);
            (blk, b, BooleanOp::Union, whole + 0.001 * s * s * s, 0.0)
        }
        "ledge" => {
            // a boss that stops short of the side
            let b = p.boxed([w - 0.1 * s - t, 0.1 * s, h], [0.1 * s; 3]);
            (blk, b, BooleanOp::Union, whole + 0.001 * s * s * s, 0.0)
        }
        "lapjoin" => {
            let b = p.boxed([w - t, 0.1 * s, 0.1 * s], [0.2 * s, 0.1 * s, 0.1 * s]);
            (
                blk,
                b,
                BooleanOp::Union,
                whole + 0.002 * s * s * s - t * 0.01 * s * s,
                -t * 0.01 * s * s,
            )
        }
        "notch" | "notchbored" => {
            // acid test 3: a round notch in the front that leaves a wall at the side
            let r = 0.05 * s;
            let mut blk = blk;
            let mut held = whole;
            if name == "notchbored" {
                let b = p.cyl([0.4 * s, 0.2 * s, -0.1 * s], r, h + 0.2 * s);
                let doc = Document::default();
                blk = boolean(&blk, &b, BooleanOp::Subtract, &mut PlainCx::new().cx(&doc))
                    .unwrap()
                    .body;
                held -= PI * r * r * h;
            }
            let deep = 0.1 * s;
            let tool = p.cyl([r + t, 0.0, h - deep], r, 0.2 * s);
            (
                blk,
                tool,
                BooleanOp::Subtract,
                held - 0.5 * PI * r * r * deep,
                0.0,
            )
        }
        _ => unreachable!(),
    }
}

/// What becomes of the shape with a piece `t` thick, `nudge` roundings more: `K` where the piece is kept,
/// `O` where it is opened with a record, `o` the same without one (what overlaps by it is flush), `W`
/// for another volume, `E` for a refusal; with a `!` for a finding of the Full check, a `?` for one open.
/// `most` is the faces of the shape with a thick piece.
fn read(
    name: &str,
    p: &Place,
    s: f64,
    (t, nudge): (f64, f64),
    swap: bool,
    proofs: Proofs,
    most: usize,
) -> String {
    let (a, b, op, kept, piece) = shape(name, p, s, t, nudge);
    let (a, b) = if swap { (b, a) } else { (a, b) };
    let doc = Document::default();
    let settings = Settings::new().with_proofs(proofs);
    let (mut scratch, stop) = (Scratch::new(), Stop::new());
    let mut cx = Cx::new(&doc, &settings, &mut scratch, &stop, &NoTrace);
    let Ok(done) = boolean(&a, &b, op, &mut cx) else {
        return "E".into();
    };
    let gone = !done.body.removed().is_empty();
    let faces = done.body.faces().count();
    let v = if faces == 0 {
        0.0
    } else {
        scx_mass::volume(
            &done.body,
            RelAccuracy::new(1e-13).unwrap(),
            &mut Scratch::new(),
            &mut Budget::unlimited(),
            &Stop::new(),
        )
        .map_or(f64::NAN, |m| m.value)
    };
    let c = scx_check::check(&done.body, &mut cx, scx_check::Scope::Full).unwrap();
    let q = if !c.list.is_empty() {
        "!"
    } else if !c.undecided.is_empty() {
        "?"
    } else {
        ""
    };
    // Where the piece holds nothing, the faces tell whether it is there. Two sides made flush move one of
    // them by the piece, the block's 0.4 by 0.25 at most.
    let (off, flush) = if piece == 0.0 {
        (0.0099 * t * s * s, 0.101 * t * s * s)
    } else {
        (0.3 * piece.abs(), 0.3 * piece.abs())
    };
    let kv = (v - kept).abs() < off && faces == most;
    let gv = (v - (kept - piece)).abs() < flush;
    let l = match (gone, kv, gv) {
        (false, true, _) => "K",
        (true, _, true) => "O",
        (false, _, true) => "o",
        _ => "W",
    };
    format!("{l}{q}")
}

/// The faces of the shape with a piece 0.02 thick, which nothing calls thin.
fn faces_of(name: &str) -> usize {
    let home = Place {
        o: [0.0; 3],
        turned: false,
    };
    let (a, b, op, _, _) = shape(name, &home, 1.0, 0.02, 0.0);
    let doc = Document::default();
    boolean(&a, &b, op, &mut PlainCx::new().cx(&doc))
        .unwrap()
        .body
        .faces()
        .count()
}

/// What becomes of a piece under the resolution.
#[derive(Clone, Copy)]
enum Under {
    /// It is opened, or closed, with a record.
    Recorded,
    /// The two are flush: a step that small is no step, and leaves no record.
    Flush,
    /// Nothing between the two could go: a rod lies on its line, a lap is a joint.
    Same,
}

impl Under {
    const fn read_as(self) -> &'static [&'static str] {
        match self {
            Self::Recorded => &["O"],
            Self::Flush => &["o"],
            Self::Same => &["K"],
        }
    }
}

/// The shape at four sizes, at home, 1e3 and 1e5 out, square and turned, in both orders where `swaps` and
/// both modes: kept and clean from the resolution less three roundings up, `under` below.
fn held(name: &str, swaps: bool, under: Under) {
    let most = faces_of(name);
    let kept: &[&str] = &["K"];
    let sizes = [
        (5e-6, 0.0, under.read_as()),
        (9e-6, 0.0, under.read_as()),
        (9.99e-6, 0.0, under.read_as()),
        (1e-5, -3.0, kept),
        (1e-5, 0.0, kept),
        (1e-5, 3.0, kept),
        (1.1e-5, 0.0, kept),
        (2e-5, 0.0, kept),
    ];
    let mut wrong = Vec::new();
    for s in [0.01, 1.0, 100.0, 1000.0] {
        for o in [[0.0; 3], [1e3, -2e3, 5e2], [1e5, -2e5, 5e4]] {
            for turned in [false, true] {
                let p = Place { o, turned };
                for (swap, proofs) in [
                    (false, Proofs::Prove),
                    (false, Proofs::Sample),
                    (true, Proofs::Prove),
                ] {
                    if swap && !swaps {
                        continue;
                    }
                    for (t, nudge, want) in sizes {
                        let got = read(name, &p, s, (t, nudge), swap, proofs, most);
                        if !want.contains(&got.as_str()) {
                            wrong.push(format!(
                                "{s} {o:?} {turned} {swap} {proofs:?} {t:e} {nudge}: {got}, not {want:?}"
                            ));
                        }
                    }
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{name}:\n{}", wrong.join("\n"));
}

#[test]
fn a_floor_under_a_hole_stays() {
    held("hole", false, Under::Recorded);
}

#[test]
fn a_floor_under_a_pocket_stays() {
    held("pocket", false, Under::Recorded);
}

#[test]
fn a_floor_under_a_slot_stays() {
    held("slot", false, Under::Recorded);
}

#[test]
fn a_wall_beside_a_slit_stays() {
    held("wall", false, Under::Recorded);
}

#[test]
fn a_slab_stays() {
    held("slab", false, Under::Recorded);
}

#[test]
fn a_floor_between_two_blind_holes_stays() {
    held("blind", false, Under::Recorded);
}

#[test]
fn a_gap_between_two_blocks_stays() {
    held("gap", true, Under::Recorded);
}

#[test]
fn a_gap_under_a_rod_stays() {
    held("gaprod", true, Under::Recorded);
}

#[test]
fn a_rod_lying_over_a_block_is_a_second_solid() {
    held("rod", true, Under::Same);
}

#[test]
fn what_two_blocks_share_stays() {
    held("lap", true, Under::Recorded);
}

#[test]
fn two_blocks_that_share_a_layer_join() {
    held("lapjoin", true, Under::Same);
}

#[test]
fn a_step_out_over_a_side_stays() {
    held("step", true, Under::Flush);
}

#[test]
fn a_ledge_beside_a_boss_stays() {
    held("ledge", true, Under::Flush);
}

#[test]
fn a_wall_beside_a_notch_stays() {
    held("notch", false, Under::Recorded);
}

#[test]
fn a_wall_beside_a_notch_in_a_bored_block_stays() {
    held("notchbored", false, Under::Recorded);
}

/// How far out along Z a block stands says nothing of a wall thin in X: under the resolution it is never
/// clean, and at the resolution it stays as long as the rounding out there doesn't hide the limit.
#[test]
fn a_wall_is_no_thicker_far_out_along_another_axis() {
    let most = faces_of("wall");
    for (z, part) in [
        (262_144.0, 0.9999),
        (16_777_216.0, 0.99),
        (536_870_912.0, 0.9),
        (1_073_741_824.0, 0.6),
    ] {
        let p = Place {
            o: [0.0, 0.0, z],
            turned: false,
        };
        for proofs in [Proofs::Prove, Proofs::Sample] {
            let thin = read("wall", &p, 1.0, (part * 1e-5, 0.0), false, proofs, most);
            assert!(thin != "K", "{z} {proofs:?}: {thin}");
            if z < 1e8 {
                let whole = read("wall", &p, 1.0, (1e-5, 0.0), false, proofs, most);
                assert_eq!(whole, "K", "{z} {proofs:?}");
            }
        }
    }
}

fn home(body: &Brep, by: f64, doc: &Document) -> Brep {
    let there = |b: &Brep, v: f64| {
        let mut d = b.edit();
        d.transform(&Affine::translation(Vec3::new(v, v, v)), doc)
            .unwrap();
        d.finish(doc).map_err(|u| u.cause).unwrap().0
    };
    there(&there(body, by), -by)
}

fn is_clean(body: &Brep, doc: &Document) {
    let settings = Settings::new().with_proofs(Proofs::Prove);
    let (mut scratch, stop) = (Scratch::new(), Stop::new());
    let mut cx = Cx::new(doc, &settings, &mut scratch, &stop, &NoTrace);
    let c = scx_check::check(body, &mut cx, scx_check::Scope::Full).unwrap();
    assert!(c.list.is_empty() && c.undecided.is_empty(), "{c:?}");
}

/// What a block and a slab share, exactly the resolution wide, is cut at `10 - 9.99999` along the block's
/// edges and holds nothing 10 wide itself: it says of its own vertices how they were rounded, and still
/// does when it was moved far out and home.
#[test]
fn a_part_cut_from_a_larger_one_keeps_its_edge_of_the_resolution() {
    let doc = Document::default();
    let settings = Settings::new();
    let p = Place {
        o: [0.0; 3],
        turned: false,
    };
    let t = 1e-5;
    let slab = p.boxed([-t, -20.0, -20.0], [2.0 * t, 40.0, 40.0]);
    for lo in [0.0, -10.0] {
        let block = p.boxed([lo, 0.0, 0.0], [10.0; 3]);
        let (mut scratch, stop) = (Scratch::new(), Stop::new());
        let mut cx = Cx::new(&doc, &settings, &mut scratch, &stop, &NoTrace);
        let made = boolean(&block, &slab, BooleanOp::Intersect, &mut cx)
            .unwrap()
            .body;
        assert_eq!(made.faces().count(), 6, "{lo}");
        assert!(made.removed().is_empty(), "{lo}");
        let v = |b: &Brep| {
            let (to, mut work) = (RelAccuracy::new(1e-13).unwrap(), Budget::unlimited());
            scx_mass::volume(b, to, &mut Scratch::new(), &mut work, &stop)
                .unwrap()
                .value
        };
        assert!((v(&made) - 100.0 * t).abs() < 1e-11, "{lo}: {}", v(&made));
        is_clean(&made, &doc);
        let back = home(&made, 1000.0, &doc);
        // Four roundings at 1000 across the part's 100 square.
        assert!((v(&back) - 100.0 * t).abs() < 1e-10, "{lo}: {}", v(&back));
        is_clean(&back, &doc);
    }
}

/// An edge too short in the body it came in stays too short, however large the bodies it is joined with;
/// one the operation made is excused by their rounding, and by no more than that.
#[test]
fn an_edge_that_came_too_short_is_not_excused() {
    let fine = Document::with_resolution(Resolution::new(Length::from_mm(1e-7)).unwrap());
    let doc = Document::default();
    let thin = |t: f64| {
        block(
            &Frame::new(
                Point3::ORIGIN,
                Vec3::new(0.0, 0.0, 1.0),
                Vec3::new(1.0, 0.0, 0.0),
            )
            .unwrap(),
            [1.0, 1.0, t].map(Length::from_mm),
            &fine,
        )
        .unwrap()
        .body
    };
    // Its rounding at 1000 is 3.6e-12.
    let finish = |t: f64, from: bool| {
        let body = thin(t);
        let mut d = body.edit();
        let mine = [&body];
        d.record_rounding(if from { &mine } else { &[] }, 1000.0, doc.resolution());
        d.finish(&doc).is_ok()
    };
    let (little, more) = (1e-5 - 5e-12, 1e-5 - 9e-12);
    assert!(finish(1e-5, true) && finish(1e-5, false));
    assert!(finish(little, false), "the operation's own rounding");
    assert!(!finish(little, true), "it came so");
    assert!(!finish(more, false), "more than was rounded");
}
