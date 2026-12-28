// Written for solidcorex. Apache-2.0.
//! What becomes of the two thin sides of a crossing at a small angle, by how thick they are
//! (PF10945).
#![allow(clippy::unwrap_used, clippy::panic, clippy::indexing_slicing)]

use scx_boolean::{BooleanOp, boolean};
use scx_brep::op::{Cx, NoTrace, Scratch, Settings};
use scx_brep::{Brep, Document};
use scx_num::budget::{Budget, Stop};
use scx_num::frame::Frame;
use scx_num::units::Length;
use scx_num::vector3d::{Point3, Vec3};
use scx_testkit::bodies::made::{block, cylinder};

const T: f64 = 1e-5;

fn blk(o: Point3, z: Vec3, x: Vec3, s: [f64; 3]) -> Brep {
    let f = Frame::new(o, z, x).unwrap();
    block(&f, s.map(Length::from_mm), &Document::default())
        .unwrap()
        .body
}

fn rod(o: Point3, z: Vec3, r: f64, h: f64) -> Brep {
    let f = Frame::new(o, z, Vec3::X).unwrap();
    let mm = Length::from_mm;
    cylinder(&f, mm(r), mm(h), &Document::default())
        .unwrap()
        .body
}

fn volume(b: &Brep) -> f64 {
    if b.faces().next().is_none() {
        return 0.0;
    }
    scx_mass::volume(
        b,
        scx_mass::RelAccuracy::new(1e-13).unwrap(),
        &mut Scratch::new(),
        &mut Budget::unlimited(),
        &Stop::new(),
    )
    .map_or(f64::NAN, |m| m.value)
}

/// What is wrong with the five results of `a` and `b`, which share `lens` in volume, kept where it is
/// `thick`; a union fills `filled`, the gap opposite it where that is thin.
fn row(what: &str, [a, b]: [&Brep; 2], (lens, thick): (f64, bool), filled: f64) -> Vec<String> {
    let doc = Document::default();
    let (va, vb) = (volume(a), volume(b));
    let kept = if thick { lens } else { 0.0 };
    let mut wrong = Vec::new();
    for (op, name, x, y, want) in [
        (BooleanOp::Union, "union", a, b, va + vb - lens + filled),
        (
            BooleanOp::Union,
            "union swapped",
            b,
            a,
            va + vb - lens + filled,
        ),
        (BooleanOp::Intersect, "common", a, b, kept),
        (BooleanOp::Subtract, "a less b", a, b, va - kept),
        (BooleanOp::Subtract, "b less a", b, a, vb - kept),
    ] {
        let (settings, mut scratch, stop) = (Settings::new(), Scratch::new(), Stop::new());
        let mut cx = Cx::new(&doc, &settings, &mut scratch, &stop, &NoTrace);
        let (said, right) = match boolean(x, y, op, &mut cx) {
            Err(e) => (format!("refused {}", e.name()), false),
            Ok(done) => {
                let off = (volume(&done.body) - want) / lens;
                let found = scx_check::check(&done.body, &mut cx, scx_check::Scope::Full).unwrap();
                (
                    format!(
                        "off {off:.4} faces {} removed {} warned {} {:?} {:?}",
                        done.body.faces().count(),
                        done.body.removed().len(),
                        done.report.warnings.len(),
                        found.list,
                        found.undecided,
                    ),
                    off.abs() < 1e-3 && found.list.is_empty() && found.undecided.is_empty(),
                )
            }
        };
        println!(
            "ROW {what} {name}: {} {said}",
            if right { "right" } else { "WRONG" }
        );
        if !right {
            wrong.push(format!("{what} {name}: {said}"));
        }
    }
    wrong
}

/// A block's top and a slab's underside that cross within the slab: `sunk` thick what they share at one
/// end, `gap` apart at the other. Each side goes or stays by its own thickness: what is thinner than the
/// resolution goes, and nothing else (PF10945, D190).
#[test]
fn planes_crossing_at_a_hair_keep_each_side_of_the_resolution_or_more() {
    let a = blk(
        Point3::new(-20.0, -10.0, -10.0),
        Vec3::Z,
        Vec3::X,
        [40.0, 20.0, 10.0],
    );
    let mut wrong = Vec::new();
    for sunk in [0.5, 0.9, 1.0, 1.5, 2.0, 2.1] {
        for gap in [0.5, 0.9, 1.0, 1.5, 2.0, 2.1] {
            let (s, g) = (sunk * T, gap * T);
            let k = (s + g) / 10.0;
            let x = Vec3::new(1.0, 0.0, k);
            let z = Vec3::new(-k, 0.0, 1.0);
            let b = blk(Point3::new(-5.0, -4.0, -s), z, x, [10.0, 8.0, 5.0]);
            let over = |d: f64| 0.5 * d * d / k * 8.0;
            wrong.extend(row(
                &format!("planes shared {sunk} gap {gap}"),
                [&a, &b],
                (over(s), sunk >= 1.0),
                if gap < 1.0 { over(g) } else { 0.0 },
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} wrong:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

/// A rod in a hole of its own radius, its axis off the hole's by `off` and leaning across that: `thick`
/// what they share at the hole's two ends, `thick / sqrt(2)` half way, where the crossings have turned by
/// 45 degrees either way.
#[test]
fn a_leaning_rod_and_its_hole_share_the_resolution_or_more() {
    let r = 3.0;
    let hole = {
        let doc = Document::default();
        let (settings, mut scratch, stop) = (Settings::new(), Scratch::new(), Stop::new());
        let mut cx = Cx::new(&doc, &settings, &mut scratch, &stop, &NoTrace);
        let whole = blk(
            Point3::new(-10.0, -10.0, 0.0),
            Vec3::Z,
            Vec3::X,
            [20.0, 20.0, 10.0],
        );
        let bore = rod(Point3::new(0.0, 0.0, -1.0), Vec3::Z, r, 12.0);
        boolean(&whole, &bore, BooleanOp::Subtract, &mut cx)
            .unwrap()
            .body
    };
    let mut wrong = Vec::new();
    for turned in [true, false] {
        for thick in [0.5, 0.9, 1.0, 1.5, 2.0, 2.1] {
            let w = thick * T / 2f64.sqrt();
            // leaning along the offset the crossings stand, leaning across it they turn
            let (o, lean) = if turned {
                (w, Vec3::new(0.0, w / 5.0, 1.0))
            } else {
                (
                    0.75 * thick * T,
                    Vec3::new(0.25 * thick * T / 5.0, 0.0, 1.0),
                )
            };
            let middle = Point3::new(o, 0.0, 5.0);
            let b = rod(middle - lean * 7.0, lean, r, 14.0);
            // the walls' crescent at a height is `2 r c` in area, `c` the axes' distance there
            let n = 1000;
            let shared: f64 = (0..n)
                .map(|i| {
                    let h = 10.0 * (f64::from(i) + 0.5) / f64::from(n) - 5.0;
                    let at = Vec3::new(o + lean.x * h, lean.y * h, 0.0);
                    2.0 * r * at.length() * 10.0 / f64::from(n)
                })
                .sum();
            // the gap on the other side is as thick and as large
            wrong.extend(row(
                &format!("cylinders turned {turned} thick {thick}"),
                [&hole, &b],
                (shared, thick >= 1.0),
                if thick < 1.0 { shared } else { 0.0 },
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} wrong:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}
