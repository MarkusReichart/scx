// Written for solidcorex. Apache-2.0.
//! An edge along a crossing that turns a corner on a crease of one of its faces (row PF11407):
//! the check does not name the turn as a fault of the edge or of its trims, and names every sharp
//! place the corner does not explain.
//!
//! The crossing is `y = m |x|` in `z = 0`, where the plane meets the net `z = y - m |x|`, creased
//! at `x = 0` and with a knot line at `x = 1/2` that it runs straight over: a turn of `theta = 2 atan(m)`. The window of an edge recorded within `a` is `2 a
//! cot(theta / 4)`, for the slope 0.192 about `21 a`.

#![allow(
    missing_docs,
    clippy::pedantic,
    clippy::unwrap_used,
    clippy::panic,
    clippy::indexing_slicing
)]

use scx_brep::op::{Cx, NoTrace, Proofs, Scratch, Settings};
use scx_brep::{Brep, Document, EdgeId};
use scx_check::{Finding, Scope};
use scx_curve::ShapeTest;
use scx_num::budget::Stop;
use scx_nurbs::{KnotVector, NurbsCurve};
use scx_nurbs_surface::{Net, NurbsSurface};

use crate::knee_sharper::between;

const SLOPE: f64 = 0.192;

/// A cubic stretch of the edge: its control points over a range of the parameter.
type Span = ([[f64; 2]; 4], [f64; 2]);

/// The cubic of control values `y` at places evenly spaced over `over`.
fn even(y: [f64; 4], over: [f64; 2]) -> Span {
    let third = (over[1] - over[0]) / 3.0;
    let x = [over[0], over[0] + third, over[0] + 2.0 * third, over[1]];
    ([0, 1, 2, 3].map(|k| [x[k], y[k]]), over)
}

/// `span` moved up by `by`.
fn up_by((p, over): Span, by: f64) -> Span {
    (p.map(|[x, y]| [x, y + by]), over)
}

/// The straight stretch of slope `m` through the origin.
fn line(m: f64, over: [f64; 2]) -> Span {
    swerve(m, 0.0, over[0], over[1] - over[0])
}

/// The cubic on `[x, x + l]` that starts on `y = m x` with the slope `m + by` and ends on it with
/// its slope: with `s` from `x`, `by s (1 - s / l)^2` off it, `4/27 by l` at the most, its
/// second derivative `4 by / l` at `x` and half of it at the end.
fn swerve(m: f64, by: f64, x: f64, l: f64) -> Span {
    let on = |k: f64| m * (x + l * k / 3.0);
    let y = [on(0.0), on(1.0) + by * l / 3.0, on(2.0), on(3.0)];
    even(y, [x, x + l])
}

/// Two cubics from `x` that leave `y = m x` smoothly, stand `h` off it at `x + l` and are back at `x
/// + 2 l`: they lean by `3/2 h / l` against it at the most and bend by `6 h / l^2`.
fn bump(m: f64, h: f64, x: f64, l: f64) -> [Span; 2] {
    let on = |k: f64| m * (x + l * k / 3.0);
    let there = [on(0.0), on(1.0), on(2.0) + h, on(3.0) + h];
    let back = [on(3.0) + h, on(4.0) + h, on(5.0), on(6.0)];
    [even(there, [x, x + l]), even(back, [x + l, x + 2.0 * l])]
}

/// A near cusp in the middle of a cubic along `y = m x` over `[x, x + l]`. With `s` from 0 to 1 it
/// runs along by `k ((s - 1/2)^2 + d)`, `d = 2e-5`, and across by `k e (1 - 6 s + 6 s^2)`, `e = 4e-4`,
/// `k = 1 / (1/12 + d)`: in the middle it leans by `e / (2 d) = 10`, an eighteenth of the span to
/// either side by 0.07 only.
fn near_cusp(m: f64, x: f64, l: f64) -> Span {
    let (d, e) = (2e-5, 4e-4);
    let k = 1.0 / (1.0 / 12.0 + d);
    // the control values of a cubic from 0 whose derivative is `a + b s + c s^2`
    let cubic = |a: f64, b: f64, c: f64| {
        let (one, two) = (a / 3.0, 2.0 * a / 3.0 + b / 6.0);
        [0.0, one, two, a + b / 2.0 + c / 3.0]
    };
    let along = cubic(k * (0.25 + d), -k, k);
    let across = cubic(k * e, -6.0 * k * e, 6.0 * k * e);
    let points = [0, 1, 2, 3].map(|i| {
        let to = x + l * along[i];
        [to, m * to + l * across[i]]
    });
    (points, [x, x + l])
}

/// The spans as one curve; a joint with one derivative is a double knot, so that the check reads
/// the spans beside it as one run, and a corner a triple one.
fn drawn(spans: &[Span]) -> NurbsCurve<2> {
    let mut knots = vec![spans[0].1[0]; 4];
    let mut points = vec![spans[0].0[0]];
    let rate =
        |p: [f64; 2], q: [f64; 2], [a, b]: [f64; 2]| [0, 1].map(|i| (q[i] - p[i]) * 3.0 / (b - a));
    for (i, &(p, over)) in spans.iter().enumerate() {
        points.extend([p[1], p[2]]);
        let end = rate(p[2], p[3], over);
        let smooth = spans.get(i + 1).is_some_and(|&(q, next)| {
            let start = rate(q[0], q[1], next);
            (0..2).all(|i| (start[i] - end[i]).abs() < 1e-6)
        });
        if smooth {
            knots.extend([over[1]; 2]);
        } else {
            points.push(p[3]);
            knots.extend([over[1]; 3]);
        }
    }
    knots.push(spans.last().unwrap().1[1]);
    NurbsCurve::new(KnotVector::new(3, knots).unwrap(), points, None).unwrap()
}

/// The plane and the net of slope `m`, their crossing's edge on `spans` over `|x| <= 1`, recorded
/// within `acc`; the plane's trim runs as the edge does, the net's on the crossing.
fn roof(m: f64, spans: &[Span], acc: f64) -> (Brep, EdgeId) {
    let top = m;
    let lines = || KnotVector::new(1, vec![-1.0, -1.0, 0.0, 0.5, 1.0, 1.0]).unwrap();
    let (lo, hi) = (-1.0, 2.0);
    let xs = [-1.0_f64, 0.0, 0.5, 1.0];
    let rows = xs
        .iter()
        .flat_map(|&x| [lo, hi].map(|y| [x, y, y - m * x.abs()]))
        .collect();
    let across = KnotVector::new(1, vec![lo, lo, hi, hi]).unwrap();
    let net = NurbsSurface::new(lines(), across, Net::new(4, 2, rows).unwrap(), None).unwrap();
    let arch = xs.map(|x| [x, top, top - m * x.abs()]).to_vec();
    let arch = NurbsCurve::new(lines(), arch, None).unwrap();
    let edge = drawn(spans);
    let crossing = xs.map(|x| [x, m * x.abs()]).to_vec();
    let crossing = NurbsCurve::new(lines(), crossing, None).unwrap();
    between(
        (net, arch),
        [1.0, top],
        &edge,
        [edge.clone(), crossing],
        acc,
    )
}

/// What the check lists of the shape of the edge: its curve's test and place, and its trims'
/// places.
fn named(b: &(Brep, EdgeId), proofs: Proofs) -> (Vec<(ShapeTest, f64)>, Vec<f64>) {
    let doc = Document::with_resolution(b.0.resolution());
    let settings = Settings::new().with_proofs(proofs);
    let (mut scratch, stop) = (Scratch::default(), Stop::new());
    let mut cx = Cx::new(&doc, &settings, &mut scratch, &stop, &NoTrace);
    let read = |cx: &mut Cx<'_>| {
        let f = scx_check::check(&b.0, cx, Scope::Full).unwrap();
        let mut out = (Vec::new(), Vec::new());
        for x in &f.list {
            match *x {
                Finding::CurveShape { edge, test, at } if edge == b.1 => out.0.push((test, at)),
                Finding::TrimShape { edge, at, .. } if edge == b.1 => out.1.push(at),
                _ => {}
            }
        }
        out
    };
    let cold = read(&mut cx);
    assert_eq!(
        read(&mut cx),
        cold,
        "{proofs:?}: a warm check answers as a cold one"
    );
    cold
}

const MODES: [Proofs; 2] = [Proofs::Prove, Proofs::Sample];

/// The turn at the crease made on one short cubic span, as the Boolean writes it, and as a true
/// corner at a knot.
#[test]
fn a_turn_on_the_crease_is_no_fault_of_the_edge() {
    let m = SLOPE;
    let l = 4e-6;
    let round = [
        line(-m, [-1.0, 0.0]),
        swerve(m, -2.0 * m, 0.0, l),
        line(m, [l, 1.0]),
    ];
    let corner = [line(-m, [-1.0, 0.0]), line(m, [0.0, 1.0])];
    for proofs in MODES {
        assert_eq!(named(&roof(m, &round, 1e-6), proofs), (vec![], vec![]));
        assert_eq!(named(&roof(m, &corner, 1e-6), proofs), (vec![], vec![]));
    }
}

/// The same edge with a second sharp place, off the crease: far from it, and a little past the
/// window. Each is named where it is, in the curve and in the trim, though the turn on the crease
/// is the sharper.
#[test]
fn a_second_sharp_place_off_the_crease_is_named() {
    let m = SLOPE;
    let l = 4e-6;
    // the window is 2.1e-5
    for x in [0.3, 3e-5] {
        let [up, down] = bump(m, 5e-7, x, l);
        let spans = [
            line(-m, [-1.0, 0.0]),
            swerve(m, -2.0 * m, 0.0, l),
            line(m, [l, x]),
            up,
            down,
            line(m, [x + 2.0 * l, 1.0]),
        ];
        for proofs in MODES {
            let (curve, trims) = named(&roof(m, &spans, 1e-6), proofs);
            let there = |at: f64| (x - 1e-9..=x + 2.0 * l + 1e-9).contains(&at);
            let radius = |&(test, at): &(ShapeTest, f64)| test == ShapeTest::Radius && there(at);
            assert!(
                curve.len() == 1 && curve.iter().all(radius),
                "{x} {proofs:?}: {curve:?}"
            );
            assert!(
                trims.len() == 1 && trims.iter().all(|&t| there(t)),
                "{x} {proofs:?}: {trims:?}"
            );
        }
    }
}

/// A crossing that does not turn at the knot line: the same swerve there is the edge's own fault.
#[test]
fn a_sharp_place_where_the_crossing_does_not_turn_is_named() {
    let (m, l) = (SLOPE, 4e-6);
    let spans = [
        line(-m, [-1.0, 0.0]),
        line(m, [0.0, 0.5]),
        swerve(m, -2.0 * m, 0.5, l),
        line(m, [0.5 + l, 1.0]),
    ];
    for proofs in MODES {
        let (curve, trims) = named(&roof(m, &spans, 1e-6), proofs);
        assert_eq!(
            (curve.len(), trims.len()),
            (1, 1),
            "{proofs:?}: {curve:?} {trims:?}"
        );
    }
}

/// The widest window there is: a crossing that turns by just over half a degree, its edge recorded
/// at the resolution, `9e-3`. A hook that leans by 0.05 in it, `4e-5` long, is named; a turn no sharper
/// than the crossing's own is not.
#[test]
fn a_hook_inside_the_widest_window_is_named() {
    let m = 0.0045;
    let l = 2e-5;
    let at = 2e-3;
    let [up, down] = bump(m, 6.7e-7, at, l);
    let hook = [
        line(-m, [-1.0, 0.0]),
        line(m, [0.0, at]),
        up,
        down,
        line(m, [at + 2.0 * l, 1.0]),
    ];
    let corner = [line(-m, [-1.0, 0.0]), line(m, [0.0, 1.0])];
    for proofs in MODES {
        let (curve, trims) = named(&roof(m, &hook, 1e-5), proofs);
        assert!(
            !curve.is_empty() && !trims.is_empty(),
            "{proofs:?}: {curve:?} {trims:?}"
        );
        assert_eq!(named(&roof(m, &corner, 1e-5), proofs), (vec![], vec![]));
    }
}

/// An edge recorded within `1e-3` that turns `2e-3` past the corner. Its accuracy would excuse a
/// turn as far as `2e-2` away; the window goes by the resolution, `2.1e-4`, and the turn is named.
#[test]
fn a_loose_accuracy_does_not_widen_the_window() {
    let m = SLOPE;
    let (d, l) = (2e-3, 1e-5);
    // from the first arm run on to `d`, the line to the second arm's end
    let back = m * (1.0 + d) / (1.0 - d);
    let on = m - back;
    let spans = [
        line(-m, [-1.0, d]),
        up_by(swerve(back, -m - back, d, l), on),
        up_by(line(back, [d + l, 1.0]), on),
    ];
    for proofs in MODES {
        let (curve, trims) = named(&roof(m, &spans, 1e-3), proofs);
        assert_eq!(
            (curve.len(), trims.len()),
            (1, 1),
            "{proofs:?}: {curve:?} {trims:?}"
        );
    }
}

/// A near cusp in the window, past the turn on the crease, so narrow that the trims' readings and
/// ten places evenly spaced over its span all head along the crossing. The bound over the whole
/// stretch does not hold there, so the trim keeps its finding, and the curve's search finds it.
#[test]
fn a_near_cusp_between_the_places_read_is_named() {
    let (m, l) = (SLOPE, 4e-6);
    let [from, to] = [8e-6, 9e-6];
    let cusp = near_cusp(m, from, to - from);
    let edge = drawn(&[cusp]);
    let theta = 2.0 * m.atan();
    let lean = |f: f64| {
        let [_, d] = edge
            .derivs::<2>(from + (to - from) * f, scx_nurbs::Approach::Above)
            .unwrap();
        ((d[1] / d[0]).atan() - m.atan()).abs()
    };
    for k in 0..9 {
        let [ninth, eighth] = [f64::from(k) / 9.0, (f64::from(k) + 0.5) / 8.0];
        assert!(lean(ninth) < theta / 4.0, "{ninth}");
        assert!(k == 8 || lean(eighth) < theta / 4.0, "{eighth}");
    }
    assert!(lean(0.5) > 1.0, "{}", lean(0.5));
    let spans = [
        line(-m, [-1.0, 0.0]),
        swerve(m, -2.0 * m, 0.0, l),
        line(m, [l, from]),
        cusp,
        line(m, [to, 1.0]),
    ];
    for proofs in MODES {
        let (curve, trims) = named(&roof(m, &spans, 1e-6), proofs);
        assert!(
            !curve.is_empty() && !trims.is_empty(),
            "{proofs:?}: {curve:?} {trims:?}"
        );
    }
}
