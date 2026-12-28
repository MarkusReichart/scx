//! Bars near one size and near one place, seams beside each neck, temporary.
#![allow(clippy::all, clippy::pedantic, clippy::restriction)]
use scx_boolean::{BooleanOp, boolean};
use scx_brep::{Brep, Document, op::{Cx, NoTrace, Proofs, Scratch, Settings}};
use scx_num::{budget::{Budget, Stop}, fmath, frame::Frame, units::Length, vector3d::{Point3, Vec3}};
use scx_testkit::bodies::made::cylinder;
fn bar(r: f64, along: Vec3, up: Vec3, at: Point3, seam: f64) -> Brep {
    let (s, c) = fmath::sin_cos(seam);
    let frame = Frame::new(at - along * (3.0 * r), along, up * c + along.cross(up) * s).unwrap();
    cylinder(&frame, Length::from_mm(r), Length::from_mm(6.0 * r), &Document::default()).unwrap().body
}
fn with<R>(p: Proofs, f: impl FnOnce(&mut Cx) -> R) -> R {
    let (doc, set, mut scratch, stop) = (Document::default(), Settings::new().with_proofs(p), Scratch::new(), Stop::new());
    f(&mut Cx::new(&doc, &set, &mut scratch, &stop, &NoTrace))
}
fn row(r: f64, place: usize, w: f64, d: f64, s: f64, t: f64, proofs: Proofs) -> String {
    let turn = |v: Vec3| {
        if place == 0 { return v; }
        let (s, c) = fmath::sin_cos(0.7);
        let v = Vec3::new(c * v.x - s * v.y, s * v.x + c * v.y, v.z);
        let (s, c) = fmath::sin_cos(0.4);
        Vec3::new(v.x, c * v.y - s * v.z, s * v.y + c * v.z)
    };
    let o = if place == 2 { Point3::new(1e5, -7e4, 3e4) } else { Point3::new(0.0, 0.0, 0.0) };
    let a = bar(r, turn(Vec3::X), turn(Vec3::Y), o, s);
    let b = bar(r + w, turn(Vec3::Y), turn(Vec3::Z), o + turn(Vec3::Z) * d, t);
    let mut out = String::new();
    for (name, x, y) in [("ab", &a, &b), ("ba", &b, &a)] {
        for (tag, op) in [("I", BooleanOp::Intersect), ("S", BooleanOp::Subtract), ("U", BooleanOp::Union)] {
            let said = match with(proofs, |cx| boolean(x, y, op, cx)) {
                Err(e) => format!("REFUSED[{}]", e.to_string().chars().take(60).collect::<String>()),
                Ok(k) => {
                    let k = k.body;
                    let f = with(proofs, |cx| scx_check::check(&k, cx, scx_check::Scope::Full));
                    let f = f.map_or("ERR".to_owned(), |f| if f.is_clean() { "clean".to_owned() } else if f.list.is_empty() { "UNDEC".to_owned() } else {
                        let mut k: Vec<String> = f.list.iter().map(|x| format!("{x:?}").split([' ', '(', '{']).next().unwrap().to_owned()).collect(); k.sort(); k.dedup(); format!("FOUND-{}", k.join("+")) });
                    let v = scx_mass::volume(&k, scx_mass::RelAccuracy::new(1e-9).unwrap(), &mut Scratch::new(), &mut Budget::unlimited(), &Stop::new());
                    format!("{}/{}/{}:{f}:{}", k.faces().count(), k.edges().count(), k.vertices().count(), v.map_or("none".to_owned(), |v| format!("{:.9e}", v.value)))
                }
            };
            out += &format!("\t{name}{tag} {said}");
        }
    }
    out
}
const Q: f64 = core::f64::consts::FRAC_PI_2;
/// On, just before and just after each neck of the bar whose top is at `top`, and one place off them.
fn seams(top: f64, off: &[f64]) -> Vec<f64> {
    let mut v = vec![0.6131];
    for at in [top, top + 2.0 * Q] { v.push(at); for o in off { v.extend([at - o, at + o]); } }
    v
}
/// Radii, place, differences of the radii, distances, seams of the one and the other, proofs.
type Set = (f64, usize, Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, Proofs);
fn run(sets: Vec<Set>, part: usize, of: usize) {
    let mut jobs = Vec::new();
    for (r, p, ws, ds, ss, ts, how) in sets { for &w in &ws { for &d in &ds { for &s in &ss { for &t in &ts { jobs.push((r, p, w, d, s, t, how)); } } } } }
    let jobs: Vec<_> = jobs.into_iter().enumerate().filter(|(i, _)| i % of == part).map(|x| x.1).collect();
    let (next, done) = (std::sync::atomic::AtomicUsize::new(0), std::sync::atomic::AtomicUsize::new(0));
    let from = std::time::Instant::now();
    std::thread::scope(|sc| { for _ in 0..std::thread::available_parallelism().map_or(8, |n| n.get()) { sc.spawn(|| loop {
        // What is left when the time is up is counted, not lost in silence.
        if from.elapsed().as_secs() > 540 { return }
        let Some(&(r, p, w, d, s, t, how)) = jobs.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) else { return };
        println!("LOOK r{r} p{p} {how:?} w{w:e} d{d:e} s{s} t{t}{}", row(r, p, w, d, s, t, how));
        done.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }); } });
    println!("ASKED {} of {} in {:?}", done.load(std::sync::atomic::Ordering::Relaxed), jobs.len(), from.elapsed());
}
fn both(v: &[f64]) -> Vec<f64> { v.iter().flat_map(|&x| if x == 0.0 { vec![0.0] } else { vec![x, -x] }).collect() }
fn few() -> (Vec<f64>, Vec<f64>) { (vec![0.6131, Q, Q + 1e-6, 3.0 * Q, 3.0 * Q - 1e-5], vec![0.6131, 0.0, 1e-6, 2.0 * Q, 2.0 * Q - 1e-5]) }
/// The sets of a named group.
fn sets(name: &str) -> Vec<Set> {
    use Proofs::{Prove, Sample};
    let (s, t) = few();
    let off = [1e-9, 1e-6, 1e-5, 1e-4];
    let two = [1e-6, 1e-4];
    let near = [0.0, 1e-8, 1e-7, 1e-6, 3e-6, 1e-5];
    let touch = |r: f64, p: usize, xs: &[f64], off: &[f64], how: Proofs| -> Vec<Set> { xs.iter().map(|&x| (r, p, both(&[x]), both(&[x]), seams(Q, off), seams(0.0, off), how)).collect() };
    let xs = [1e-8, 1e-7, 1e-6, 3e-6, 4e-6, 1e-5, 1e-4];
    match name {
        "small" => vec![(0.05, 0, both(&[0.0, 1e-7, 1e-6, 1e-5]), vec![0.0, 1e-7, 1e-6, 1e-5], seams(Q, &two), seams(0.0, &two), Sample)],
        "large" => vec![(5000.0, 0, both(&[0.0, 1e-7, 1e-6, 1e-5]), vec![0.0, 1e-7, 1e-6, 1e-5], s, t, Sample)],
        "tiny" => vec![(0.05, 0, both(&[1e-7, 1e-6, 4e-6]), vec![1e-7, 1e-6, 4e-6], s, t, Prove)],
        "far5" => vec![(5.0, 2, both(&[1e-5]), both(&[1e-5]), s, t, Sample)],
        "far6" => vec![(5.0, 2, both(&[1e-6]), both(&[1e-6]), s, t, Sample)],
        "far7" => vec![(5.0, 2, both(&[1e-7]), both(&[1e-7]), s, t, Sample)],
        "far_p" => vec![(5.0, 2, both(&[1e-6, 1e-5]), vec![1e-6, 1e-5], vec![0.6131, Q, 3.0 * Q], vec![0.0, 1e-6, 2.0 * Q], Prove)],
        "far_d" => vec![(5.0, 2, vec![1e-8, -1e-6, 3e-6, 0.0], vec![0.0, 1e-7, 1e-6], vec![Q, 3.0 * Q - 1e-5], vec![0.0, 2.0 * Q], Sample)],
        "exact" => vec![(5.0, 0, both(&[1.2e-5, 1.6e-5, 2e-5]), vec![6e-6, 8e-6, 9e-6, 1e-5, 1.1e-5], s, t, Prove)],
        "wide" => vec![(5.0, 0, both(&[2e-5, 3e-5, 1e-4]), vec![1e-6, 1e-5, 2e-5, 1e-4], s, t, Sample)],
        "apart" => vec![(5.0, 0, both(&[0.0, 1e-6, 1e-5]), vec![2e-5, 3e-5, 1e-4], s, t, Sample)],
        "touch_s" => touch(5.0, 0, &xs, &off, Sample),
        "touch_p" => touch(5.0, 0, &xs, &two, Prove),
        "turned" => touch(5.0, 1, &[1e-8, 1e-7, 1e-6, 3e-6, 1e-5, 1e-4], &off, Sample),
        "near_s" => vec![(5.0, 0, both(&near), near.to_vec(), seams(Q, &two), seams(0.0, &two), Sample)],
        "near_p" => vec![(5.0, 0, both(&near), near.to_vec(), seams(Q, &[1e-5]), seams(0.0, &[1e-5]), Prove)],
        "turn_p" => vec![(5.0, 1, both(&[1e-7, 1e-6, 1e-5]), vec![1e-7, 1e-6, 1e-5], s, t, Prove)],
        "turn_d" => vec![(5.0, 1, vec![1e-8, -1e-8, 1e-6, -1e-6, 3e-6, -1e-5, 0.0], vec![0.0, 1e-8, 1e-7, 1e-6, 1e-5], s, t, Sample)],
        "grid_s" | "grid_p" => vec![(5.0, 0, both(&[1e-6, 0.0]), vec![1e-6], vec![0.0, 2e-4, -2e-5, Q, 1.5710, 1.5706, 0.6131, 2.0 * Q, 3.0 * Q, 4.7126, 4.71239898], vec![0.0, 2e-4, -2e-5, 2e-6, Q, 0.6131, 2.0 * Q, 3.1418, 3.14159, 3.0 * Q], if name == "grid_p" { Prove } else { Sample })],
        _ => unreachable!(),
    }
}
macro_rules! asked { ($($f:ident $n:literal $p:literal $of:literal;)*) => { $(#[test] fn $f() { run(sets($n), $p, $of); })* } }
asked! {
    ask_small_a "small" 0 2; ask_small_b "small" 1 2; ask_tiny_a "tiny" 0 1; ask_exact_a "exact" 0 1; ask_wide_a "wide" 0 1;
    ask_five_a "far5" 0 2; ask_five_b "far5" 1 2; ask_six_a "far6" 0 2; ask_six_b "far6" 1 2; ask_seven_a "far7" 0 2; ask_seven_b "far7" 1 2;
    ask_fard_a "far_d" 0 1; ask_farp_a "far_p" 0 2; ask_farp_b "far_p" 1 2;
    ask_large_a "large" 0 1; ask_apart_a "apart" 0 1;
    ask_touchs_a "touch_s" 0 3; ask_touchs_b "touch_s" 1 3; ask_touchs_c "touch_s" 2 3; ask_touchp_a "touch_p" 0 2; ask_touchp_b "touch_p" 1 2;
    ask_turned_a "turned" 0 3; ask_turned_b "turned" 1 3; ask_turned_c "turned" 2 3;
    ask_nears_a "near_s" 0 2; ask_nears_b "near_s" 1 2; ask_nearp_a "near_p" 0 2; ask_nearp_b "near_p" 1 2;
    ask_turnp_a "turn_p" 0 1; ask_turnd_a "turn_d" 0 1; ask_grids_a "grid_s" 0 1; ask_gridp_a "grid_p" 0 1;
}
