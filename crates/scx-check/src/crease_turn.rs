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
//! 5. the curve, and a trim's image where one is judged, heads along the crossing over the window: the angles to `d-` and to `d+` add up
//!    to `2 theta` at the most. Inside the turn they add up to `theta`; a cubic span from one arm
//!    to the other heads past an arm by a third of `theta` (`5/3 theta`). A hook or a fold back
//!    is a fault within the window too;
//! 6. the arms are straight against the turn over it, `8 k L <= theta` with `k` their curvature
//!    ([`scx_surface::meet_curvature`]): they then sag by `a / 2` at the most. And no other full
//!    knot line of either surface lies within the window of `X`.
//!
//! **Basis.** As a knee's: the record and the surfaces' own jets, rounding aside. Condition 5 is a
//! bound over the whole stretch, not a reading of samples: of the edge's curve, and of the trim's
//! image where a trim is judged ([`scx_surface::certify_heading`]). On a piece between knots the
//! derivative is within its Taylor terms' magnitudes of its value in the middle; a piece that does
//! not settle is halved, 256 pieces at the most. What is not settled so, and a rational curve or
//! trim, keeps its finding. (A turn that stays within the cone of condition 5 is not told from the
//! corner's, however sharp: within the window it is no further from the crossing than the corner is.)
//!
//! **Work.** Asked only of a failed reading that is no true knee, on an edge with a net's full
//! knot line beside it. Each piece enclosed is a unit of the budget, counted in `work`.

use scx_brep::{Edge, EdgeShape};
use scx_curve::Curve;
use scx_num::cert::{Basis, Owed};
use scx_num::fmath::{hypot, tan};
use scx_num::interval::{Ivl, round_up};
use scx_num::tol::rounding_of_copies;
use scx_num::vector2d::Point2;
use scx_num::vector3d::{Point3, Vec3};
use scx_nurbs::{Approach, MAX_ORDER, NurbsCurve};
use scx_nurbs_surface::{NurbsSurface, ParamAxis};
use scx_surface::{Surface, certify_heading, creased_at, heads_within, meet_curvature};

use crate::knee::{Foot, feet, reads_knees};

/// The least turn of a crossing that counts as a corner: the half degree by which test 4 asks a
/// crease's tangents to turn ([`scx_surface::creased_at`]).
const LEAST_TURN_DEG: f64 = 0.5;

/// The pieces [`along`] encloses at the most, as [`certify_heading`] does.
const MAX_PIECES: usize = 256;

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
/// the edge's curve, or the image of `trim`, a trim and its surface, within `slack` of it.
pub(crate) struct Reading<'a> {
    pub(crate) at: f64,
    pub(crate) place: Point3,
    pub(crate) trim: Option<(&'a NurbsCurve<2>, &'a Surface)>,
    pub(crate) slack: f64,
}

/// The stretch of `edge` round the corner that explains `reading`, on a body of resolution
/// `res`, mm; `None` where no crease does (module docs). The pieces enclosed are counted in `work`.
pub(crate) fn round(
    edge: Edge<'_>,
    reading: &Reading<'_>,
    res: f64,
    work: &mut u64,
) -> Option<Stretch> {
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
    let mut round = |on: Foot<'_>, by: Foot<'_>| {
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
            let trim_heads = |work: &mut u64| {
                reading.trim.is_none_or(|(trim, surface)| {
                    let arms = corner.arms_of(&found);
                    let (held, enclosed) =
                        certify_heading(trim, surface, found.over, arms, 2.0 * corner.turn);
                    *work += enclosed;
                    held.is_ok()
                })
            };
            // the crease last, as it reads iso lines of the whole net
            (along(curve, &corner, &found, work) && trim_heads(work) && creased_at(net, axis, knot))
                .then_some(found)
        })
    };
    round(a, b).or_else(|| round(b, a))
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
    on: Foot<'_>,
    by: Foot<'_>,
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
    /// The arms as a curve on `round` heads along them, either way round.
    fn arms_of(&self, round: &Stretch) -> [Vec3; 2] {
        self.arms.map(|d| if round.forward { d } else { -d })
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

/// Whether `curve` is proved to head along the crossing all over `round` (condition 5; module docs,
/// the basis). The pieces enclosed are counted in `work`.
fn along(curve: &Curve, corner: &Corner, round: &Stretch, work: &mut u64) -> bool {
    let Curve::Nurbs(c) = curve else {
        return false;
    };
    if c.weights().is_some_and(|w| w.iter().any(|&x| x != 1.0)) {
        return false;
    }
    let [lo, hi] = round.over;
    let mut cuts = vec![lo];
    let inner = c.knot_vector().breakpoints().map(|(k, _)| k);
    cuts.extend(inner.filter(|&k| k > lo && k < hi));
    cuts.push(hi);
    let mut pieces: Vec<[f64; 2]> = cuts
        .iter()
        .zip(cuts.iter().skip(1))
        .map(|(&a, &b)| [a, b])
        .collect();
    let arms = corner.arms_of(round);
    let mut enclosed = 0;
    while let Some([a, b]) = pieces.pop() {
        enclosed += 1;
        *work += 1;
        let m = 0.5 * (a + b);
        if enclosed > MAX_PIECES || !(a < m && m < b) {
            return false;
        }
        let gap = round_up((b - m).max(m - a));
        if let Some((middle, lean)) = heading(c, m, gap)
            && heads_within(middle, lean, arms, 2.0 * corner.turn)
        {
            continue;
        }
        pieces.extend([[a, m], [m, b]]);
    }
    true
}

/// The derivative of the polynomial `c` at `m`, and how far, as the tangent of an angle, it turns
/// from that within `gap` of `m` on the span above `m`; `None` where it may vanish there. With
/// `D_j` the derivatives at `m` it is `D_1` and less than `sum |D_j| gap^(j - 1) / (j - 1)!`, `j`
/// from 2, off it.
fn heading(c: &NurbsCurve<3>, m: f64, gap: f64) -> Option<(Vec3, f64)> {
    fn terms<const K: usize>(c: &NurbsCurve<3>, m: f64) -> Vec<[Ivl; 3]> {
        c.jet_over::<Ivl, K>(Ivl::from(m), Approach::Above)
            .1
            .to_vec()
    }
    let d = match c.degree() {
        0..=3 => terms::<3>(c, m),
        4..=7 => terms::<7>(c, m),
        _ => terms::<MAX_ORDER>(c, m),
    };
    let size = |v: &[Ivl; 3]| {
        let square = v.iter().fold(Ivl::from(0.0), |s, x| {
            let x = Ivl::from(x.mag());
            s + x * x
        });
        Ivl::from(square.sqrt().hi)
    };
    let (first, rest) = d.get(..c.degree())?.split_first()?;
    let middle = first.map(|x| x.mid());
    let wide = first.map(|x| x - Ivl::from(x.mid()));
    let (mut off, mut scale) = (size(&wide), Ivl::from(1.0));
    for (j, dj) in rest.iter().enumerate() {
        // usize to f64: a degree, exact
        #[allow(clippy::cast_precision_loss)]
        let order = (j + 1) as f64;
        scale = scale * Ivl::from(gap) / Ivl::from(order);
        off = off + size(dj) * scale;
    }
    let middle = Vec3::from_array(middle);
    // within `off` of it, a direction leans by the sine `off / length` at the most
    let sine = off.hi / middle.length();
    (sine < 1.0).then(|| (middle, sine / (1.0 - sine * sine).sqrt()))
}
