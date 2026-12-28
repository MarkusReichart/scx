// Written for solidcorex. Apache-2.0.
//! Whether two faces that share no vertex stand the resolution apart (row `PF10945`; the `cross`
//! module doc, "Exactly the resolution").
//!
//! The answer is a proof or nothing, of the faces with their edges and vertices as they are recorded: an
//! edge may bow off its face, and a vertex stand off both. Two ways are read:
//!
//! - **a slab**: along the normal of a plane face (or square to a net's corners, [`across`]), one of the
//!   two or of a face beside either, every point of the one lies as far above every point of the other. A floor, a wall
//!   and a gap between flat faces are such; so are two faces whose nearest places are rims, as the side of a
//!   block against the top of the plate beside it, whose own normals do not part them;
//! - **two round faces**: cylinders beside each other at any angle, or one in
//!   the other on axes proved near enough; balls beside or in each other; a ball beside or in a cylinder.
//!   Each face is held between two distances from its own axis or centre ([`Round::held`]), its rims
//!   and vertices with it, and the axes stand as far apart as they are enclosed.
//!
//! How far is far enough is read along the direction the two are parted in ([`Limit`]). Any other pair is
//! left to the search for the least distance, which reads a gap to its own floor
//! only: at exactly the resolution it answers neither way.
//!
//! **Cost.** Every use, neighbour, vertex, hull piece and control point read is charged before, and the stop asked for
//! at each of them but the vertices. A procedural surface that is not its own net is not ranged ([`patches`]). A direction is dropped by the vertices alone where they already
//! lie too near along it, before a hull or a surface is ranged; at most [`DIRECTIONS`] are asked.

use scx_bodyq::face_heights;
use scx_brep::{EdgeShape, Face, Use};
use scx_curve::{Circle, Curve, CurveError};
use scx_num::budget::{Budget, Stop};
use scx_num::frame::Frame;
use scx_num::interval::Ivl;
use scx_num::vector3d::{Point3, Vec3};
use scx_surface::Surface;

use super::Halt;
use crate::clearance::{Limit, Place};

/// The most normals asked for one pair: a face among more flat neighbours than that, each turned another way,
/// is left to the search.
const DIRECTIONS: usize = 32;

/// How many vertices are read between two looks at the stop.
const POLL: usize = 256;

type V3 = [Ivl; 3];

/// Whether every point of one of `faces` is proved a place apart from every point of the other: `Two`
/// where it is, `Open` where they are parted by less and it cannot be told whether that is the
/// resolution, `One` where neither is shown.
pub(super) fn stand_apart(
    faces: [Face<'_>; 2],
    limit: Limit<'_>,
    budget: &mut Budget,
    stop: &Stop,
) -> Result<Place, Halt> {
    let mut told = Place::One;
    if let Some((gap, n)) = round(faces, budget, stop)? {
        let read = match n {
            Some(n) => limit.read([gap, gap], n, budget),
            None if limit.clears(gap, budget) => Place::Two,
            None if gap < 0.5 * limit.reach() => Place::One,
            None => Place::Open,
        };
        match read {
            Place::Two => return Ok(Place::Two),
            Place::Open => told = Place::Open,
            Place::One => {}
        }
    }
    let mut corners = [Vec::new(), Vec::new()];
    for (f, held) in faces.iter().zip(&mut corners) {
        for u in f.uses() {
            step(1, budget, stop)?;
            held.extend([u.edge().start().point(), u.edge().end().point()]);
        }
    }
    let mut asked: Vec<Vec3> = Vec::new();
    // Their own ways first, those of the faces beside them only where none of these parts them.
    let mut ways: Vec<Vec3> = faces.iter().filter_map(|f| across(f.surface())).collect();
    let (mut next, mut walked) = (0, false);
    loop {
        let Some(&n) = ways.get(next) else {
            if walked {
                break;
            }
            walked = true;
            neighbours(faces, budget, stop, |g| ways.extend(across(g.surface())))?;
            continue;
        };
        next += 1;
        step(1, budget, stop)?;
        if asked.iter().any(|&m| m == n || m == n * -1.0) {
            continue;
        }
        if asked.len() == DIRECTIONS {
            break;
        }
        asked.push(n);
        // The vertices alone, first: they lie in the faces, so what parts the faces parts them.
        pay(corners.iter().map(|c| c.len() as u64).sum(), budget)?;
        let range = |c: &[Point3]| -> Result<Option<Ivl>, Halt> {
            let mut held: Option<Ivl> = None;
            for some in c.chunks(POLL) {
                stop.check().map_err(|_| Halt::Cancelled)?;
                for &p in some {
                    let x = dot(vector(p), n);
                    held = Some(held.map_or(x, |h| h.hull(x)));
                }
            }
            Ok(held)
        };
        let [one, two] = &corners;
        if let (Some(a), Some(b)) = (range(one)?, range(two)?) {
            let gap = (b - a).lo.max((a - b).lo);
            if gap <= 0.0 || limit.read([gap, gap], n, budget) == Place::One {
                continue;
            }
        }
        let [a, b] = faces;
        let (Some(a), Some(b)) = (heights(a, n, budget, stop)?, heights(b, n, budget, stop)?)
        else {
            continue;
        };
        let gap = (b - a).lo.max((a - b).lo);
        if gap <= 0.0 {
            continue;
        }
        // `n` is a unit vector to its rounding: what is apart by `d` along it is `d` over its length.
        let gap = (Ivl::from(gap) / length(exactly(n))).lo;
        match limit.read([gap, gap], n, budget) {
            Place::Two => return Ok(Place::Two),
            Place::Open => told = Place::Open,
            Place::One => {}
        }
    }
    Ok(told)
}

/// Gives `each` the face on either side of every edge of the two, once for each edge: a unit and a look at the
/// stop for each.
fn neighbours<'a>(
    faces: [Face<'a>; 2],
    budget: &mut Budget,
    stop: &Stop,
    mut each: impl FnMut(Face<'a>),
) -> Result<(), Halt> {
    let sides = |f: Face<'a>| f.uses().flat_map(|u| u.edge().uses().map(Use::face));
    for g in faces.into_iter().flat_map(sides) {
        step(1, budget, stop)?;
        each(g);
    }
    Ok(())
}

/// The way a flat surface faces: a plane's normal, or square to a net's corners, which is its normal where the
/// net is flat. A guess for [`stand_apart`], which proves what it finds along it.
fn across(s: &Surface) -> Option<Vec3> {
    let net = match s {
        Surface::Plane(p) => return Some(p.frame().z().as_vec()),
        Surface::Nurbs(n) => n,
        _ => return None,
    };
    let net = net.points();
    let (i, j) = (net.nrows().checked_sub(1)?, net.ncols().checked_sub(1)?);
    let at = |i, j| net.get(i, j).map(|&[x, y, z]| Vec3::new(x, y, z));
    let (o, a, b, c) = (at(0, 0)?, at(i, 0)?, at(0, j)?, at(i, j)?);
    let n = (c - o).cross(a - b);
    let long = n.length();
    (long.is_finite() && long > 0.0).then(|| n * (1.0 / long))
}

fn pay(units: u64, budget: &mut Budget) -> Result<(), Halt> {
    budget.charge(units).map_err(|_| Halt::Exhausted)
}

/// [`pay`], and a look at the stop.
fn step(units: u64, budget: &mut Budget, stop: &Stop) -> Result<(), Halt> {
    stop.check().map_err(|_| Halt::Cancelled)?;
    pay(units, budget)
}

/// The range of `face` along `n`, with its edges and vertices where they are recorded. `None` where one of
/// them has no range, or ranging the surface reads more than is paid here ([`patches`]).
fn heights(face: Face<'_>, n: Vec3, budget: &mut Budget, stop: &Stop) -> Result<Option<Ivl>, Halt> {
    // The loops, for the box they are ranged over, then the surface.
    step(face.uses().count() as u64, budget, stop)?;
    let Some(units) = patches(face) else {
        return Ok(None);
    };
    step(units, budget, stop)?;
    let Ok(mut held) = face_heights(face, n) else {
        return Ok(None);
    };
    for u in face.uses() {
        step(1, budget, stop)?;
        let e = u.edge();
        for v in [e.start(), e.end()] {
            held = held.hull(dot(vector(v.point()), n));
        }
        let EdgeShape::Curve { curve, interval } = e.shape() else {
            continue;
        };
        let (a, b) = (interval.min(), interval.max());
        // Each coordinate by itself where the curve is a line or a circle: a hull's rounding is one for all
        // three, and an edge far out along the slab would lose the thickness to it.
        if matches!(curve, Curve::Line(_)) {
            for t in [a, b] {
                held = held.hull(dot(boxed(curve, t), n));
            }
            continue;
        }
        let mut own: Option<Ivl> = None;
        let each = |p: V3| {
            let x = dot(p, n);
            own = Some(own.map_or(x, |o| o.hull(x)));
        };
        let (true, Some(mut own)) = (hull(curve, (a, b), budget, stop, each)?, own) else {
            return Ok(None);
        };
        if let Curve::Circle(c) = curve {
            let p = curve.enclose_over(a, b);
            own = own.narrowed(dot([p.x, p.y, p.z], n)).narrowed(ring(c, n));
        }
        held = held.hull(own);
    }
    Ok(held.is_finite().then_some(held))
}

/// The range of a whole circle along `n`: its centre's, and its radius times how far its plane leans.
fn ring(c: &Circle, n: Vec3) -> Ivl {
    let f = c.frame();
    let [x, y] = [f.x(), f.y()].map(|a| dot(exactly(a.as_vec()), n));
    let lean = (Ivl::from(c.radius().mm()) * (x.square() + y.square()).sqrt()).hi;
    dot(vector(f.origin()), n) + Ivl::new(-lean, lean)
}

/// What ranging a face's surface reads: the control points of a net that is the surface itself. `None` for any other
/// procedural surface, whose fitted net or definition may be of any size: left to the search.
fn patches(face: Face<'_>) -> Option<u64> {
    let net = match face.surface() {
        Surface::Nurbs(n) => &**n,
        Surface::Procedural(p) => {
            p.net_over(&face.uv_whole()?)?;
            p.exact_net()?
        }
        _ => return Some(1),
    };
    Some(net.points().points().len() as u64)
}

/// Gives `each` the points of a hull of `curve` over `[a, b]`, each enclosed; `false` where it has none.
fn hull(
    curve: &Curve,
    (a, b): (f64, f64),
    budget: &mut Budget,
    stop: &Stop,
    mut each: impl FnMut(V3),
) -> Result<bool, Halt> {
    let walked = curve.walk_hull(a, b, budget, stop, |points, off| {
        let off = Ivl::new(-off, off);
        for &p in points {
            each(vector(p).map(|x| x + off));
        }
        true
    });
    match walked {
        Ok(all) => Ok(all == Some(true)),
        Err(CurveError::Exhausted(_)) => Err(Halt::Exhausted),
        // it gives no other than a stop
        Err(_) => Err(Halt::Cancelled),
    }
}

/// A ball's centre, or a cylinder's axis, and its radius.
struct Round<'a> {
    face: Face<'a>,
    frame: &'a Frame,
    radius: f64,
    /// The axis; `None` for a ball.
    axis: Option<V3>,
}

impl<'a> Round<'a> {
    fn of(face: Face<'a>) -> Option<Self> {
        let (frame, radius, axis) = match face.surface() {
            Surface::Sphere(s) => (s.frame(), s.radius().mm(), None),
            Surface::Cylinder(c) => {
                let axis = exactly(c.frame().z().as_vec());
                (c.frame(), c.radius().mm(), Some(axis))
            }
            _ => return None,
        };
        Some(Self {
            face,
            frame,
            radius,
            axis,
        })
    }

    /// How far `p` is from the centre or the axis.
    fn off(&self, p: V3) -> Ivl {
        let w = sub(p, vector(self.frame.origin()));
        match self.axis {
            Some(d) => length(cross(w, d)) / length(d),
            None => length(w),
        }
    }

    /// Between which distances from its centre or axis the face lies, with its edges and vertices; `None`
    /// where an edge is not read. A frame's axes are unit and square to a rounding only, so neither is
    /// the surface at its radius to the last bit.
    fn held(&self, budget: &mut Budget, stop: &Stop) -> Result<Option<Ivl>, Halt> {
        let [x, y, z] =
            [self.frame.x(), self.frame.y(), self.frame.z()].map(|a| exactly(a.as_vec()));
        let r = Ivl::from(self.radius);
        let long = if let Some(d) = self.axis {
            square_to([x, y], d)
        } else {
            let skew = inner(x, y).mag() + inner(y, z).mag() + inner(z, x).mag();
            let [a, b, c] = [x, y, z].map(|v| inner(v, v));
            root(a.hull(b).hull(c) + Ivl::new(-skew, skew) * Ivl::from(2.0))
        };
        let mut held = r * long;
        for u in self.face.uses() {
            step(1, budget, stop)?;
            let e = u.edge();
            for v in [e.start(), e.end()] {
                held = held.hull(self.off(vector(v.point())));
            }
            let EdgeShape::Curve { curve, interval } = e.shape() else {
                continue;
            };
            let (a, b) = (interval.min(), interval.max());
            match curve {
                Curve::Circle(c) => held = held.hull(self.circle(c)),
                Curve::Line(l) => {
                    let Some(d) = self.axis else {
                        return Ok(None);
                    };
                    // Convex along the line: the most is at an end, and the least no less than an end's
                    // less what the line moves across the axis.
                    let ends = [a, b].map(|t| self.off(boxed(curve, t)));
                    let [s, e] = ends;
                    let run = Ivl::from(b) - Ivl::from(a);
                    let moves = length(cross(exactly(l.direction()), d)) / length(d) * run;
                    held = held
                        .hull(s.hull(e))
                        .hull(Ivl::from((s.lo.min(e.lo) - moves.hi).next_down().max(0.0)));
                }
                _ => {
                    // Its hull bounds it from outside alone.
                    let mut far = Ivl::from(0.0);
                    if !hull(curve, (a, b), budget, stop, |p| far = far.hull(self.off(p)))? {
                        return Ok(None);
                    }
                    held = held.hull(far);
                }
            }
        }
        Ok(held.is_finite().then_some(held))
    }

    /// Between which distances from the centre or the axis a whole circle lies.
    fn circle(&self, c: &Circle) -> Ivl {
        let (f, r) = (c.frame(), Ivl::from(c.radius().mm()));
        let (x, y) = (exactly(f.x().as_vec()), exactly(f.y().as_vec()));
        if let Some(d) = self.axis {
            let w = self.off(vector(f.origin())).hi;
            return r * square_to([x, y], d) + Ivl::new(-w, w);
        }
        // `|w + r u|^2`, `w` from the ball's centre to the circle's and `u` round the circle
        let w = sub(vector(f.origin()), vector(self.frame.origin()));
        let lean = (inner(w, x).square() + inner(w, y).square()).sqrt().hi;
        let twice = Ivl::from(2.0) * r * Ivl::new(-lean, lean);
        root(inner(w, w) + r.square() * about([x, y]) + twice)
    }
}

/// The squared length of `cos x + sin y` over every angle.
fn about([x, y]: [V3; 2]) -> Ivl {
    let skew = inner(x, y).mag();
    inner(x, x).hull(inner(y, y)) + Ivl::new(-skew, skew)
}

/// How long `cos x + sin y` is square to `d`, over every angle.
fn square_to([x, y]: [V3; 2], d: V3) -> Ivl {
    let lean = (inner(x, d).square() + inner(y, d).square()) / inner(d, d);
    root(about([x, y]) - Ivl::new(0.0, lean.hi))
}

/// The root of what is no less than zero.
fn root(x: Ivl) -> Ivl {
    Ivl::new(x.lo.max(0.0), x.hi.max(0.0)).sqrt()
}

/// How far two balls or cylinders are proved apart (module doc), and the direction the nearest places stand in.
/// where it is one: one in the other may be nearest any way. `None` for any other pair, and where nothing is proved.
fn round(
    [a, b]: [Face<'_>; 2],
    budget: &mut Budget,
    stop: &Stop,
) -> Result<Option<(f64, Option<Vec3>)>, Halt> {
    let (Some(a), Some(b)) = (Round::of(a), Round::of(b)) else {
        return Ok(None);
    };
    // the wider last; of a ball and a cylinder the cylinder last
    let swap = match (a.axis, b.axis) {
        (None, Some(_)) => false,
        (Some(_), None) => true,
        _ => a.radius > b.radius,
    };
    let (thin, wide) = if swap { (b, a) } else { (a, b) };
    stop.check().map_err(|_| Halt::Cancelled)?;
    let (Some(p), Some(q)) = (thin.held(budget, stop)?, wide.held(budget, stop)?) else {
        return Ok(None);
    };
    let far = match thin.axis {
        // the centre alone
        None => Some((
            wide.off(vector(thin.frame.origin())),
            away(thin.frame.origin(), &wide),
        )),
        Some(z) => axes(&thin, z, &wide, budget, stop)?,
    };
    let Some((off, n)) = far else {
        return Ok(None);
    };
    let beside = (off - Ivl::from(p.hi) - Ivl::from(q.hi)).lo;
    // A ball round a cylinder is not one in the other all along it: then this is below zero.
    let within = (Ivl::from(q.lo) - off - Ivl::from(p.hi)).lo;
    Ok(if beside > 0.0 {
        Some((beside, Some(n)))
    } else if within > 0.0 {
        Some((within, None))
    } else {
        None
    })
}

/// From the centre or the axis of `r` to `p`, square to the axis.
fn away(p: Point3, r: &Round<'_>) -> Vec3 {
    let w = p - r.frame.origin();
    if r.axis.is_none() {
        return w;
    }
    let d = r.frame.z().as_vec();
    w - d * w.dot(d)
}

/// How far the axis `z` of the cylinder `thin` lies from the axis of `wide`, over all of the face on `thin`,
/// enclosed, and which way. The distance from a line, along another, is convex and changes at most as fast as
/// the sine between them, so its ends over the face bound it both ways; lines that lean are no nearer than their
/// common normal is long.
fn axes(
    thin: &Round<'_>,
    z: V3,
    wide: &Round<'_>,
    budget: &mut Budget,
    stop: &Stop,
) -> Result<Option<(Ivl, Vec3)>, Halt> {
    let Some(d) = wide.axis else {
        return Ok(None);
    };
    let (at, up) = (thin.frame.origin(), thin.frame.z().as_vec());
    let Some(high) = heights(thin.face, up, budget, stop)? else {
        return Ok(None);
    };
    let o = vector(at);
    let run = (high - inner(o, z)) / inner(z, z);
    let point = |t: f64| {
        let ([a, b, c], [x, y, z], t) = (o, z, Ivl::from(t));
        [a + x * t, b + y * t, c + z * t]
    };
    let [s, e] = [run.lo, run.hi].map(|t| wide.off(point(t)));
    let n = cross(d, z);
    let sine = length(n) / length(d);
    let way = away(at + up * if s.lo <= e.lo { run.lo } else { run.hi }, wide);
    let moves = sine * (Ivl::from(run.hi) - Ivl::from(run.lo));
    let near = (Ivl::from(s.lo.min(e.lo)) - Ivl::from(moves.hi)).lo;
    let mut held = (near, way);
    if sine.lo > 0.0 {
        let w = sub(o, vector(wide.frame.origin()));
        let normal = (inner(w, n) / length(n)).mig();
        if normal > near {
            let [x, y, w] = n.map(Ivl::mid);
            held = (normal, Vec3::new(x, y, w));
        }
    }
    let off = Ivl::new(held.0.max(0.0), s.hi.max(e.hi));
    Ok(off.is_finite().then_some((off, held.1)))
}

/// A lower bound on the distance from `p` to the whole line or circle `curve` lies on, and the way to its nearest
/// place; `None` for any other curve. In closed form, across the line or in the circle's plane, so that
/// a coordinate along the curve costs it nothing.
pub(crate) fn off_curve(p: Point3, curve: &Curve) -> Option<(f64, Vec3)> {
    let (at, d) = match curve {
        Curve::Line(l) => (l.origin(), l.direction()),
        Curve::Circle(c) => (c.frame().origin(), c.frame().z().as_vec()),
        _ => return None,
    };
    let (w, z) = (sub(vector(p), vector(at)), exactly(d));
    // across the line, or out from the circle's axis
    let out = length(cross(w, z)) / length(z);
    let v = p - at;
    let up = d * (v.dot(d) / d.dot(d));
    let (lo, n) = if let Curve::Circle(c) = curve {
        let f = c.frame();
        let axes = [f.x(), f.y()].map(|a| exactly(a.as_vec()));
        let r = Ivl::from(c.radius().mm());
        // The frame is square and unit to a rounding: how far off its plane, and how far out, the circle is.
        let [x, y] = axes.map(|a| inner(a, z) / length(z));
        let lean = r * (x.square() + y.square()).sqrt();
        let level = Ivl::from(
            ((inner(w, z) / length(z)).mig() - lean.hi)
                .next_down()
                .max(0.0),
        );
        let ring = Ivl::from((out - r * square_to(axes, z)).mig());
        let e = v - up;
        let short = (e.length() - c.radius().mm()) / e.length();
        ((level.square() + ring.square()).sqrt().lo, e * short + up)
    } else {
        (out.lo, v - up)
    };
    (lo.is_finite() && n.length().is_finite()).then_some((lo, n))
}

fn vector(p: Point3) -> V3 {
    [p.x, p.y, p.z].map(Ivl::from)
}

fn exactly(v: Vec3) -> V3 {
    [v.x, v.y, v.z].map(Ivl::from)
}

fn boxed(c: &Curve, t: f64) -> V3 {
    let p = c.point_over(Ivl::from(t));
    [p.x, p.y, p.z]
}

fn sub([a, b, c]: V3, [x, y, z]: V3) -> V3 {
    [a - x, b - y, c - z]
}

fn inner([a, b, c]: V3, [x, y, z]: V3) -> Ivl {
    a * x + b * y + c * z
}

fn dot(p: V3, n: Vec3) -> Ivl {
    inner(p, exactly(n))
}

fn length([x, y, z]: V3) -> Ivl {
    (x.square() + y.square() + z.square()).sqrt()
}

fn cross([a, b, c]: V3, [x, y, z]: V3) -> V3 {
    [b * z - c * y, c * x - a * z, a * y - b * x]
}

#[cfg(test)]
mod tests;
