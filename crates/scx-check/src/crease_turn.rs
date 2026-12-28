// Written for solidcorex. Apache-2.0.
//! The corner a crossing turns where it runs over a crease of one of its two surfaces (row
//! PF11407), and which readings of tests 8, 13 and 14 it explains.
//!
//! A net with a crease (a tent's ridge) crossed by a wall: the crossing itself has a corner `X`
//! on the crease, and an edge within `a` of it turns there as sharply. The check names the
//! crease on its face ([`Flaw::Crease`](scx_surface::Flaw::Crease)); the edge's turn is no
//! second fault.
//!
//! **How far from the corner.** Let the crossing's arms leave `X` along `d-` and `d+`, a turn
//! of `theta`. The gentlest way round within `a` is the arc that touches both arms moved out by
//! `a` and passes `a` inside `X`: `R (sec(theta/2) - 1) = a + a sec(theta/2)`, so `R = a
//! cot^2(theta/4)`. It joins the moved arm `R tan(theta/2)` from the moved corner, which lies `a
//! tan(theta/2)` behind `X` along the arm, so `L = (R - a) tan(theta/2) = 2 a cot(theta/4)` from
//! `X`, about `8 a / theta`. Past `L` a curve within `a` can run as straight as the arm: nothing
//! sharp there is the crease's. Within it the curve has to turn by `theta`, on a radius of `R`
//! at the most somewhere, and a sharper turn is only nearer the true corner.
//!
//! A reading is the crease's only where all of these hold:
//!
//! 1. the edge is a recorded crossing of its two faces ([`reads_knees`], or one the Boolean traced
//!    owing [`Owed::ScxRetry`], whose debt is the way it was found, not how near it lies; it is
//!    then listed as unchecked owing that) and both faces' points at `t` are within its accuracy
//!    ([`crate::knee`], condition 2);
//! 2. `X` is a common point of the crease's iso line and the other surface, solved from the two
//!    surfaces; the surface's own check calls the knot line creased
//!    ([`scx_surface::creased_at`]); and `theta` is over the half degree that test asks of a
//!    crease;
//! 3. the place read is within `hypot(L, a)` of `X`. `a` is the edge's accuracy (for a trim's
//!    image with the use's own bound), and no more than the body's resolution: a loosely
//!    recorded edge is not excused over a longer stretch (nor less than the rounding of its
//!    place). At the least turn and the resolution
//!    `1e-5` the window is `9.2e-3` mm, the longest there is;
//! 4. the curve passes `X` from one arm to the other, both its ends further away than the window;
//! 5. the curve heads along the crossing over the window: the angles to `d-` and to `d+` add up
//!    to `2 theta` at the most. Inside the turn they add up to `theta`; a cubic span from one arm
//!    to the other heads past an arm by a third of `theta` (`5/3 theta`). A hook or a fold back
//!    is a fault within the window too;
//! 6. the arms are straight against the turn over it, `8 k L <= theta` with `k` their curvature
//!    ([`scx_surface::meet_curvature`]): they then sag by `a / 2` at the most. And no other full
//!    knot line of either surface lies within the window of `X`.
//!
//! **Basis.** As a knee's: the record and the surfaces' own jets, rounding aside. The headings
//! are read at the trims' sample places ([`SAMPLES`](crate::trims::SAMPLES) a span and each knot
//! from both sides); they only refuse, so one missed between two samples leaves a finding out of a
//! stretch no longer than the window.
//!
//! **Work.** Asked only of a failed reading that is no true knee, on an edge with a net's full
//! knot line beside it.

use scx_brep::{Edge, EdgeShape};
use scx_curve::Curve;
use scx_num::cert::{Basis, Owed};
use scx_num::fmath::{hypot, tan};
use scx_num::tol::rounding_of_copies;
use scx_num::vector2d::Point2;
use scx_num::vector3d::{Point3, Vec3};
use scx_nurbs::Approach;
use scx_nurbs_surface::{NurbsSurface, ParamAxis};
use scx_surface::{Surface, creased_at, meet_curvature};

use crate::knee::{feet, reads_knees};

/// The least turn of a crossing that counts as a corner: the half degree by which test 4 asks a
/// crease's tangents to turn ([`scx_surface::creased_at`]).
const LEAST_TURN_DEG: f64 = 0.5;

/// A crossing's corner on a crease (module docs).
struct Corner {
    at: Point3,
    /// The unit directions of the crossing before and after the crease, across it.
    arms: [Vec3; 2],
    turn: f64,
    /// The arms' greater curvature.
    bend: f64,
    /// How far the nearest other full knot line of either surface is.
    clear: f64,
}

/// The stretch of an edge that rounds a corner: its ends' parameters, outside the window, and
/// whether the edge runs from the first arm to the second.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Stretch {
    pub(crate) over: [f64; 2],
    forward: bool,
}

/// A reading to judge: at the edge's parameter `at`, of a curve that is at `place` there and
/// leaves it along `heads`, within `slack` of the edge.
pub(crate) struct Reading<'a> {
    pub(crate) at: f64,
    pub(crate) place: Point3,
    pub(crate) heads: &'a [Vec3],
    pub(crate) slack: f64,
}

/// The stretch of `edge` round the corner that explains `reading`, on a body of resolution
/// `res`, mm; `None` where no crease does (module docs).
pub(crate) fn round(edge: Edge<'_>, reading: &Reading<'_>, res: f64) -> Option<Stretch> {
    let EdgeShape::Curve { curve, interval } = edge.shape() else {
        return None;
    };
    let basis = &edge.accuracy()?.basis;
    let retried = matches!(
        basis.lead(),
        Basis::Sampled {
            owed: Owed::ScxRetry,
        }
    );
    if !retried && !reads_knees(basis) {
        return None;
    }
    let ([a, b], acc) = feet(edge, reading.at)?;
    let rounding = rounding_of_copies(reading.place.max_dimension()).mm();
    let slack = (acc + reading.slack).max(rounding).min(res);
    let ends = [interval.min(), interval.max()];
    [(a, b), (b, a)].into_iter().find_map(|(on, by)| {
        let Surface::Nurbs(net) = on.surface else {
            return None;
        };
        [ParamAxis::U, ParamAxis::V].into_iter().find_map(|axis| {
            let from = if axis == ParamAxis::U {
                on.uv.x
            } else {
                on.uv.y
            };
            let near = |k: f64| (k - from).abs();
            let knot = full_knots(net, axis).min_by(|&p, &q| near(p).total_cmp(&near(q)))?;
            let corner = corner(net, on, by, axis, knot, slack)?;
            let long = 2.0 * slack / tan(corner.turn / 4.0);
            let window = hypot(long, slack);
            let within = |p: Point3| p.distance(corner.at) <= window;
            if !within(reading.place)
                || !within(curve.point(reading.at))
                || corner.clear <= window
                || 8.0 * corner.bend * long > corner.turn
            {
                return None;
            }
            let found = stretch(curve, ends, reading.at, &corner, window)?;
            // last, as it reads iso lines of the whole net
            (reading.heads.iter().all(|&h| corner.heads(h, &found))
                && along(curve, &corner, &found)
                && creased_at(net, axis, knot))
            .then_some(found)
        })
    })
}

/// The interior knots of `axis` repeated at least the degree: where a net may crease.
fn full_knots(s: &NurbsSurface<3>, axis: ParamAxis) -> impl Iterator<Item = f64> + '_ {
    let p = s.degree(axis);
    let ends = s.knot_vector(axis).domain();
    s.knot_vector(axis)
        .breakpoints()
        .filter(move |&(k, m)| m >= p && k > ends.min() && k < ends.max())
        .map(|(k, _)| k)
}

/// The distance from `uv` on `s` to its nearest full knot line but `(axis, knot)`, along the
/// partial that crosses it.
fn next_line(s: &Surface, uv: Point2, but: Option<(ParamAxis, f64)>) -> Option<f64> {
    let Surface::Nurbs(net) = s else {
        return Some(f64::INFINITY);
    };
    let mut least = f64::INFINITY;
    for side in [Approach::Below, Approach::Above] {
        let jet = s.jet::<1>(uv, [side; 2]);
        for (axis, x, d) in [
            (ParamAxis::U, uv.x, jet.get(1, 0)?.length()),
            (ParamAxis::V, uv.y, jet.get(0, 1)?.length()),
        ] {
            least = full_knots(net, axis)
                .filter(|&k| but != Some((axis, k)))
                .map(|k| (k - x).abs() * d)
                .fold(least, f64::min);
        }
    }
    Some(least)
}

/// The corner at the crossing of the iso line `knot` of `axis` of `net` (the surface of `on`)
/// with `by`'s surface, solved from the two feet to well within `slack`.
fn corner(
    net: &NurbsSurface<3>,
    on: crate::knee::Foot<'_>,
    by: crate::knee::Foot<'_>,
    axis: ParamAxis,
    knot: f64,
    slack: f64,
) -> Option<Corner> {
    let across_u = axis == ParamAxis::U;
    let line = |w: f64| {
        if across_u {
            Point2::new(knot, w)
        } else {
            Point2::new(w, knot)
        }
    };
    let other = if across_u { ParamAxis::V } else { ParamAxis::U };
    let ends = net.knot_vector(other).domain();
    // the iso line and the other surface, by Newton steps: `A dw - B du - C dv = gap`
    let mut w = if across_u { on.uv.y } else { on.uv.x };
    let mut uv = by.uv;
    let mut met = false;
    for _ in 0..8 {
        if !(ends.min()..=ends.max()).contains(&w) {
            return None;
        }
        let jet = on.surface.jet::<1>(line(w), [Approach::Below; 2]);
        let a = if across_u {
            jet.get(0, 1)?
        } else {
            jet.get(1, 0)?
        };
        let jet = by.surface.jet::<1>(uv, [Approach::Below; 2]);
        let (b, c) = (jet.get(1, 0)?, jet.get(0, 1)?);
        let gap = by.surface.point(uv) - on.surface.point(line(w));
        // well below the accuracy, or as near as two readings of one place are
        let rounding = rounding_of_copies(on.surface.point(line(w)).max_dimension()).mm();
        met = gap.length() <= rounding.max(slack / 64.0);
        let n = b.cross(c);
        let dw = gap.dot(n) / a.dot(n);
        let left = a * dw - gap;
        let du = left.dot(c.cross(n)) / b.dot(c.cross(n));
        let dv = left.dot(b.cross(n)) / c.dot(b.cross(n));
        if !(dw.is_finite() && du.is_finite() && dv.is_finite()) {
            return None;
        }
        if met {
            break;
        }
        w += dw;
        uv = Point2::new(uv.x + du, uv.y + dv);
    }
    if !met {
        return None;
    }
    let at = line(w);
    let square = by.surface.normal(uv, [Approach::Below; 2])?.as_vec();
    let mut bend = 0.0_f64;
    let mut arm = |side: Approach| -> Option<Vec3> {
        let sides = if across_u {
            [side, Approach::Below]
        } else {
            [Approach::Below, side]
        };
        let jet = on.surface.jet::<1>(at, sides);
        let (su, sv) = (jet.get(1, 0)?, jet.get(0, 1)?);
        let (out, other) = if across_u { (su, sv) } else { (sv, su) };
        let n = su.cross(sv).normalized()?.as_vec();
        let d = n.cross(square).normalized()?.as_vec();
        // the way over the crease from below: `d = p out + q other` with `p > 0`
        let p = d.dot(other.cross(n)) / out.dot(other.cross(n));
        bend = bend.max(meet_curvature(on.surface, at, by.surface, uv, sides)?);
        if p > 0.0 {
            Some(d)
        } else if p < 0.0 {
            Some(-d)
        } else {
            None
        }
    };
    let arms = [arm(Approach::Below)?, arm(Approach::Above)?];
    let turn = arms[0].angle_between(arms[1]).ok()?;
    let clear =
        next_line(on.surface, at, Some((axis, knot)))?.min(next_line(by.surface, uv, None)?);
    (turn > LEAST_TURN_DEG.to_radians()).then_some(Corner {
        at: on.surface.point(at),
        arms,
        turn,
        bend,
        clear,
    })
}

impl Corner {
    /// Whether a curve on `round` that heads along `head` heads along the crossing (condition 5).
    fn heads(&self, head: Vec3, round: &Stretch) -> bool {
        let head = if round.forward { head } else { -head };
        let [a, b] = self.arms.map(|d| head.angle_between(d));
        // a curve at rest has no heading: its reading stands
        matches!((a, b), (Ok(a), Ok(b)) if a + b <= 2.0 * self.turn)
    }
}

/// The stretch of `curve` about `t` within `window` of the corner, its ends just outside;
/// `None` where it reaches an end of `ends` first, or does not pass from one arm to the other
/// (condition 4).
fn stretch(curve: &Curve, ends: [f64; 2], t: f64, corner: &Corner, window: f64) -> Option<Stretch> {
    let outside = |s: f64| curve.point(s).distance(corner.at) > window;
    // the first place outside on the way to `end`, steps doubled, then halved between
    let out = |end: f64| {
        let mut step = (end - t) * f64::EPSILON;
        let mut inside = t;
        let mut s = t + step;
        while !outside(s) {
            if s == end {
                return None;
            }
            inside = s;
            step *= 2.0;
            s = if step.abs() < (end - t).abs() {
                t + step
            } else {
                end
            };
        }
        for _ in 0..52 {
            let mid = 0.5 * inside + 0.5 * s;
            if outside(mid) {
                s = mid;
            } else {
                inside = mid;
            }
        }
        Some(s)
    };
    if !(ends[0] < t && t < ends[1]) {
        return None;
    }
    let over = [out(ends[0])?, out(ends[1])?];
    let [from, to] = over.map(|s| curve.point(s) - corner.at);
    let [back, on] = corner.arms;
    let forward = to.dot(on) > 0.0 && from.dot(back) < 0.0;
    let reversed = from.dot(on) > 0.0 && to.dot(back) < 0.0;
    (forward != reversed).then_some(Stretch { over, forward })
}

/// Whether `curve` heads along the crossing all over `round`, at the trims' sample places of
/// each span and at each knot from both sides.
fn along(curve: &Curve, corner: &Corner, round: &Stretch) -> bool {
    let [lo, hi] = round.over;
    let mut cuts = vec![lo];
    if let Curve::Nurbs(c) = curve {
        let inner = c.knot_vector().breakpoints().map(|(k, _)| k);
        cuts.extend(inner.filter(|&k| k > lo && k < hi));
    }
    cuts.push(hi);
    cuts.windows(2).all(|w| {
        let [a, b] = *w else { return true };
        let n = crate::trims::SAMPLES + 1;
        (0..=n).all(|j| {
            // usize to f64: a sample count, exact
            #[allow(clippy::cast_precision_loss)]
            let s = a + (b - a) * (j as f64 / n as f64);
            let (s, side) = if j == n {
                (b, Approach::Below)
            } else {
                (s, Approach::Above)
            };
            let [head] = curve.jet::<1>(s, side).d;
            corner.heads(head, round)
        })
    })
}
