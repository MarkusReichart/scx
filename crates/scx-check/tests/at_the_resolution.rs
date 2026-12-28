// Written for solidcorex. Apache-2.0.
//! A wall, a floor or a gap exactly the resolution thick is no fault, and a thinner one is (PF10945,
//! Brett's D190): one body for each shape, made whole, so no operation decides what stays; the
//! thickness of each is its construction's, a rounding over or under what is asked.

#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::unwrap_used,
    clippy::indexing_slicing
)]

use scx_brep::op::{Cx, NoTrace, Scratch, Settings};
use scx_brep::{Brep, Document};
use scx_check::{Findings, Scope};
use scx_num::budget::Stop;
use scx_num::cert::Proofs;
use scx_num::frame::Frame;
use scx_num::units::{Length, Resolution};
use scx_num::vector2d::Point2;
use scx_num::vector3d::{Point3, Vec3};
use scx_planar::{Region, Segment};
use scx_testkit::bodies::made::{self, Hole, Span};

/// The resolution.
const ZONE: f64 = 1e-5;

/// The last places of the largest coordinate each thickness is asked over and under.
const NUDGES: [f64; 3] = [-3.0, 0.0, 3.0];

/// Where a body stands: its origin, and whether it is turned there.
#[derive(Clone, Copy, Debug)]
struct Place {
    at: [f64; 3],
    turned: bool,
}

const PLACES: [Place; 6] = {
    const fn p(at: [f64; 3], turned: bool) -> Place {
        Place { at, turned }
    }
    [
        p([0.0; 3], false),
        p([0.0; 3], true),
        p([1e3, -2e3, 5e2], false),
        p([1e3, -2e3, 5e2], true),
        p([1e5, -2e5, 5e4], false),
        p([1e5, -2e5, 5e4], true),
    ]
};

impl Place {
    fn frame(&self) -> Frame {
        let (x, z) = if self.turned {
            (Vec3::new(0.8, 0.6, 0.0), Vec3::new(0.36, -0.48, 0.8))
        } else {
            (Vec3::X, Vec3::Z)
        };
        let [a, b, c] = self.at;
        Frame::new(Point3::new(a, b, c), z, x).unwrap()
    }
}

/// A document a hundred times finer than the resolution asked about: the makers refuse a size at or
/// under their own document's.
fn fine() -> Document {
    Document::with_resolution(Resolution::new(mm(1e-7)).unwrap())
}

/// `b` as a body of the default resolution, every record as it was.
fn stamped(b: Brep) -> Option<Brep> {
    let doc = Document::default();
    b.into_draft().finish(&doc).ok().map(|x| x.0)
}

fn mm(x: f64) -> Length {
    Length::from_mm(x)
}

/// The prism on the outline `outer` less `holes`, `h` tall.
fn prism(outer: &[[f64; 2]], holes: &[&[[f64; 2]]], h: f64, at: &Place) -> Brep {
    let doc = fine();
    let ring = |q: &[[f64; 2]]| -> Vec<Segment> {
        let p = |i: usize| Point2::new(q[i % q.len()][0], q[i % q.len()][1]);
        (0..q.len())
            .map(|i| Segment::line(p(i), p(i + 1)))
            .collect()
    };
    let holes = holes.iter().map(|h| ring(h)).collect();
    let r = Region::new(ring(outer), holes, doc.resolution()).unwrap();
    let span = Span::new(Length::ZERO, mm(h));
    made::extrude(&r, &at.frame(), span, &doc).unwrap().body
}

fn plate(size: [f64; 2], h: f64, holes: &[Hole], at: &Place) -> Brep {
    made::plate(&at.frame(), size, mm(h), holes, &fine())
        .unwrap()
        .body
}

/// A body of size about `s` with a place `t` thick.
type Make = fn(f64, f64, &Place) -> Brep;

/// The shapes, each by the pair of places that stand apart.
const SHAPES: [(&str, Make); 6] = [
    ("a slot's floor", |s, t, at| {
        let [w, a, b, h] = [6.0, 2.0, 3.0, 2.5].map(|x| x * s);
        let o = [
            [0.0, 0.0],
            [w, 0.0],
            [w, h],
            [b, h],
            [b, t],
            [a, t],
            [a, h],
            [0.0, h],
        ];
        prism(&o, &[], 4.0 * s, at)
    }),
    ("a slit's wall", |s, t, at| {
        let [w, a, b, h] = [6.0, 1.0, 3.0, 4.0].map(|x| x * s);
        let o = [[0.0, 0.0], [w, 0.0], [w, h], [0.0, h]];
        let slit = [[t, a], [t, b], [a, b], [a, a]];
        prism(&o, &[&slit], 2.5 * s, at)
    }),
    ("a slab", |s, t, at| {
        made::block(&at.frame(), [6.0 * s, 4.0 * s, t].map(mm), &fine())
            .unwrap()
            .body
    }),
    ("a hole beside a flat side", |s, t, at| {
        let hole = Hole {
            centre: [s + t, 2.0 * s],
            radius: s,
        };
        plate([6.0 * s, 4.0 * s], 2.5 * s, &[hole], at)
    }),
    ("a hole beside a hole", |s, t, at| {
        let hole = |x: f64| Hole {
            centre: [x, 2.0 * s],
            radius: s,
        };
        plate(
            [6.0 * s, 4.0 * s],
            2.5 * s,
            &[hole(1.5 * s), hole(3.5 * s + t)],
            at,
        )
    }),
    ("a bowl", |s, t, at| {
        made::bowl(&at.frame(), mm(s), mm(s + t), &fine())
            .unwrap()
            .body
    }),
];

fn full(b: &Brep, proofs: Proofs) -> Findings {
    let doc = Document::with_resolution(b.resolution());
    let settings = Settings::new().with_proofs(proofs);
    let (mut scratch, stop) = (Scratch::default(), Stop::new());
    let mut cx = Cx::new(&doc, &settings, &mut scratch, &stop, &NoTrace);
    scx_check::check(b, &mut cx, Scope::Full).unwrap()
}

/// How a shape reads under the resolution, at it and over it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Thin {
    /// Two of its faces, or two edges of one, are read as one place: a definite finding.
    Found,
    /// Not finished: it has an edge that short, which is refused under the resolution.
    Refused,
    /// Clean at any thickness: its two walls come near along a line only.
    Clean,
}

/// The shapes whose thinner bodies are not `Found`.
fn thin(name: &str) -> Thin {
    match name {
        "a slab" => Thin::Refused,
        "a hole beside a flat side" | "a hole beside a hole" => Thin::Clean,
        _ => Thin::Found,
    }
}

/// Just under the resolution, at it and just over it: every shape at three sizes, in six places. "At" is a
/// thickness drawn as `1e-5` and stored up to three last places off it.
#[test]
fn a_place_is_a_fault_only_under_the_resolution() {
    let mut bad = Vec::new();
    for (name, make) in SHAPES {
        for s in [0.01, 1.0, 100.0] {
            for at in PLACES {
                let far = at.at.iter().fold(6.0 * s, |m: f64, x| m.max(x.abs()));
                let under = [0.5, 0.9, 0.99, 0.999].map(|k| (k, 0.0));
                let level = NUDGES.map(|n| (1.0, n));
                for (k, n) in under
                    .into_iter()
                    .chain(level)
                    .chain([(1.01, 0.0), (2.0, 0.0)])
                {
                    let t = k * ZONE + n * far * f64::EPSILON * 0.5;
                    let Some(b) = stamped(make(s, t, &at)) else {
                        // At the origin a slab's thickness is its own largest number, which these last
                        // places of its sides are no rounding of: it is under the resolution.
                        let under = k < 1.0 || (n < 0.0 && at.at == [0.0; 3]);
                        if !(thin(name) == Thin::Refused && under) {
                            bad.push(format!("{name} {s} {at:?} {k} {n}: refused"));
                        }
                        continue;
                    };
                    for proofs in [Proofs::Prove, Proofs::Sample] {
                        let f = full(&b, proofs);
                        let want = k < 1.0 && thin(name) != Thin::Clean;
                        if f.list.is_empty() == want || (k >= 1.0 && !f.undecided.is_empty()) {
                            bad.push(format!(
                                "{name} {s} {at:?} {k} {n} {proofs:?}: {:?} open {:?}",
                                f.list, f.undecided
                            ));
                        }
                    }
                }
            }
        }
    }
    assert!(
        bad.is_empty(),
        "{} rows\n{}",
        bad.len(),
        bad[..bad.len().min(12)].join("\n")
    );
}

/// A slot's floor and a slit's wall moved along their own planes, as far out as the makers go: the thickness is
/// told from the resolution by its own two places, however large a coordinate square to it is (review 1362Z).
#[test]
fn a_far_place_along_a_floor_hides_nothing_of_its_thickness() {
    let mut bad = Vec::new();
    for (name, make) in &SHAPES[..2] {
        for (far, under) in [(18, 0.9999), (24, 0.99), (29, 0.9), (30, 0.6)] {
            let at = Place {
                at: [0.0, 0.0, f64::from(1 << far)],
                turned: false,
            };
            for k in [under, 1.0] {
                let b = stamped(make(1.0, k * ZONE, &at)).unwrap();
                for proofs in [Proofs::Prove, Proofs::Sample] {
                    let f = full(&b, proofs);
                    if f.list.is_empty() == (k < 1.0) || (k == 1.0 && !f.undecided.is_empty()) {
                        bad.push(format!("{name} 2^{far} {k} {proofs:?}: {f:?}"));
                    }
                }
            }
        }
    }
    assert!(bad.is_empty(), "{} rows\n{}", bad.len(), bad.join("\n"));
}

/// Where the coordinates along the thickness itself leave too little of it, neither is said: not a clean body, and
/// at the resolution no fault.
#[test]
fn a_thickness_lost_in_its_own_coordinates_is_left_open() {
    let at = Place {
        at: [f64::from(1 << 30), 0.0, 0.0],
        turned: false,
    };
    // 41 of the 2.4e-7 steps the numbers have there: as near the resolution as they come from below
    let t = 41.0 / f64::from(1 << 22);
    assert!(t < ZONE && t > 0.97 * ZONE);
    let (_, slit) = SHAPES[1];
    for proofs in [Proofs::Prove, Proofs::Sample] {
        let b = stamped(slit(1.0, t, &at)).unwrap();
        let f = full(&b, proofs);
        let xs: Vec<f64> = b.vertices().map(|v| v.point().x - at.at[0]).collect();
        assert!(f.list.is_empty() && !f.undecided.is_empty(), "{xs:?} {f:?}");
    }
}

/// A thickness is as rough as the numbers it was drawn from, also where its two sides end up near zero: a floor and
/// a wall drawn as `25 - 24.99999` are the resolution thick.
#[test]
fn a_thickness_drawn_as_a_difference_is_as_rough_as_its_terms() {
    let t = 25.0 - 24.999_99;
    assert!(t < ZONE && t > ZONE - 1e-14);
    for turned in [false, true] {
        let at = Place {
            at: [0.0; 3],
            turned,
        };
        for (name, make) in &SHAPES[..2] {
            for proofs in [Proofs::Prove, Proofs::Sample] {
                let f = full(&stamped(make(10.0, t, &at)).unwrap(), proofs);
                assert!(f.is_clean(), "{name} {turned} {proofs:?}: {f:?}");
                let f = full(&stamped(make(10.0, 0.9999 * t, &at)).unwrap(), proofs);
                assert!(!f.list.is_empty(), "{name} {turned} {proofs:?}: {f:?}");
            }
        }
    }
}
