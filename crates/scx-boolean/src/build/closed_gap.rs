// Written for solidcorex. Apache-2.0.
//! Faces that run on through a closed gap, parted there (#3608).
//!
//! A union closes the gap beside two walls that touch along a line where their solids are joined
//! elsewhere ([`crate::mouth`]): the two walls meet in two lines a hair apart, and what lies between
//! is filled. The union keeps the two sides' faces in one plane apart ([`crate::mouth::crevice_ends`]).
//! But a later cut across the gap, or a common part with a slab, makes one face over both sides,
//! joined through the filled gap alone: past the resolution its two parts share the touch's point.
//!
//! So each face whose boundary passes both lines of a gap and that lies on both sides of the way
//! between them is cut from the one to the other. Where that parts it, each part is a face of its own
//! with the holes in it; where a way round is left (a ring of bosses, two of which overlap), the cut
//! goes again.
//!
//! The gap is read off the body, whichever step closed it: a straight edge between two walls that
//! touch within the resolution, beside the line they touch along. The edge of a round along its flat
//! neighbour lies on that line, and is none.
//!
//! On a curved face the cut is the chord between the two places, straight in uv: how far the face
//! stands off it, under the resolution, is recorded with the edge. Two kinds stay one face: one that
//! stands farther off, as beside a pole of its surface or bent across the gap to less than about half
//! the smaller wall's radius, and one that goes round it, as the wall of a hole across both sides.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use scx_brep::{
    Draft, EdgeGeom, EdgeId, EdgeShape, EdgeUse, FaceId, FaceRecord, LoopRecord, UseGeom, UvSide,
    VertexId,
};
use scx_curve::{Curve, Curve2, CurveError, Line, Line2};
use scx_num::budget::{Budget, Stop};
use scx_num::cert::Recorded;
use scx_num::extent1d::Extent1d;
use scx_num::frame::Sense;
use scx_num::tol::rounding_of_copies;
use scx_num::units::Length;
use scx_num::vector2d::{Point2, Vec2};
use scx_num::vector3d::{Point3, Vec3};
use scx_nurbs::Approach;
use scx_surface::Surface;

use super::{defect, use_end};
use crate::classify::step;
use crate::error::BooleanError;
use crate::imprint::on_loop;
use crate::pinch;

/// A wall, the same for each piece of it: its kind, axis or normal, a point of it and its radius,
/// to the bit.
type Wall = [u64; 7];

/// Two walls that touch, and the side of the touch line a vertex is on.
type Beside = ([Wall; 2], bool);

/// Cuts the faces of `draft` at the gaps they run through (module docs). Gives each face made,
/// after the one it was a part of.
// perf: a look at each straight edge's two walls, and at each use of a face where a gap is found.
pub(super) fn part(
    draft: &mut Draft,
    zone: Length,
    budget: &mut Budget,
    stop: &Stop,
) -> Result<Vec<(FaceId, FaceId)>, BooleanError> {
    let beside = lines(draft, zone.mm(), budget, stop)?;
    let mut made = Vec::new();
    if beside.is_empty() {
        return Ok(made);
    }
    let faces: Vec<FaceId> = draft.faces().map(scx_brep::Face::id).collect();
    for f in faces {
        step(budget, stop)?;
        let ends = through(draft, f, &beside, zone.mm(), budget, stop)?;
        if ends.is_empty() {
            continue;
        }
        pay(
            draft.face(f).ok_or_else(defect)?.uses().count(),
            budget,
            stop,
        )?;
        let mut loops = (draft.face(f).ok_or_else(defect)?.record().loops).clone();
        let mut cuts = BTreeSet::new();
        for [a, b] in ends {
            pay(loops.iter().map(|l| l.uses.len()).sum(), budget, stop)?;
            cuts.insert(cut(draft, f, &mut loops, [a, b])?);
        }
        let parts = regions(draft, f, loops, budget, stop)?;
        let Some((first, rest)) = parts.as_deref().and_then(<[_]>::split_first) else {
            for e in cuts {
                draft.remove_edge(e).ok_or_else(defect)?;
            }
            continue;
        };
        let (surface, sides, over) = {
            let rec = draft.face(f).ok_or_else(defect)?.record();
            (rec.surface.clone(), rec.sides, rec.made_box())
        };
        draft
            .edit_face(f, |r| r.loops.clone_from(first))
            .ok_or_else(defect)?;
        for loops in rest {
            let rec = FaceRecord::new(surface.clone(), sides, loops.clone()).made_on(over);
            made.push((f, draft.add_face(rec).map_err(|_| defect())?));
            // a use that goes to another face is the last of its edge's: about a touch they are ordered
            for e in loops.iter().flat_map(|l| &l.uses).map(|u| u.edge) {
                step(budget, stop)?;
                if draft.edge(e).is_some_and(|x| x.fins().len() > 2) {
                    pinch::order_fins(draft, e, false, zone.mm())?;
                }
            }
        }
        // a cut with one face on both sides parts nothing
        pay(
            rest.iter().flatten().map(|l| l.uses.len()).sum(),
            budget,
            stop,
        )?;
        draft.take_out_slits(cuts, zone);
    }
    Ok(made)
}

/// `n` units, before the work they are for.
fn pay(n: usize, budget: &mut Budget, stop: &Stop) -> Result<(), BooleanError> {
    stop.check()?;
    Ok(budget.charge(u64::try_from(n).unwrap_or(u64::MAX))?)
}

/// The edges of `draft` that part two faces at the end of a gap closed before: those from the one line
/// of the gap to the other. (The rest of a wall's own rim goes the same way, between other faces.)
pub(super) fn ends(
    draft: &Draft,
    zone: Length,
    budget: &mut Budget,
    stop: &Stop,
) -> Result<BTreeSet<EdgeId>, BooleanError> {
    let beside = lines(draft, zone.mm(), budget, stop)?;
    let mut out = BTreeSet::new();
    if beside.is_empty() {
        return Ok(out);
    }
    for e in draft.edges() {
        step(budget, stop)?;
        let [a, b] = e.ends().map(|v| beside.get(&v));
        if let (Some(a), Some(b)) = (a, b) {
            pay(a.len() * b.len(), budget, stop)?;
            if a.iter().any(|(w, side)| b.contains(&(*w, !side))) {
                out.insert(e.id());
            }
        }
    }
    Ok(out)
}

/// The vertices of the lines two touching walls meet in beside their touch, each with the walls and
/// its side of it.
fn lines(
    draft: &Draft,
    zone: f64,
    budget: &mut Budget,
    stop: &Stop,
) -> Result<BTreeMap<VertexId, Vec<Beside>>, BooleanError> {
    let mut out: BTreeMap<VertexId, Vec<Beside>> = BTreeMap::new();
    for e in draft.edges() {
        step(budget, stop)?;
        let Some(EdgeShape::Curve {
            curve: Curve::Line(line),
            interval,
        }) = e.shape()
        else {
            continue;
        };
        let mut fins = e.fins().map(|f| f.face);
        let (Some(f), Some(g), None) = (fins.next(), fins.next(), fins.next()) else {
            continue;
        };
        let (Some(f), Some(g)) = (draft.face(f), draft.face(g)) else {
            continue;
        };
        let along = line.direction() * interval.length();
        let Some((walls, at, across)) = touch([f.surface(), g.surface()], along, zone) else {
            continue;
        };
        let off = (line.point(interval.mid()) - at).dot(across);
        if off.abs() > zone {
            let here = (walls, off > 0.0);
            for v in e.ends() {
                let of_v = out.entry(v).or_default();
                if !of_v.contains(&here) {
                    of_v.push(here);
                }
            }
        }
    }
    Ok(out)
}

/// Where the walls `s` and `t`, two cylinders or a cylinder and a plane, touch within `zone` along a
/// line that runs as `along`: the two in one order, a point of the line and the way across it.
fn touch([s, t]: [&Surface; 2], along: Vec3, zone: f64) -> Option<([Wall; 2], Point3, Vec3)> {
    let key = |s: &Surface| -> Option<Wall> {
        let (kind, frame, r) = match s {
            Surface::Cylinder(k) => (1, k.frame(), k.radius().mm()),
            Surface::Plane(p) => (0, p.frame(), 0.0),
            _ => return None,
        };
        let (o, z) = (frame.origin(), frame.z().as_vec());
        // the kind in the radius: a plane has none
        let last = if kind == 0 { u64::MAX } else { r.to_bits() };
        let [a, b, c] = [o.x, o.y, o.z].map(f64::to_bits);
        let [d, e, f] = [z.x, z.y, z.z].map(f64::to_bits);
        Some([last, a, b, c, d, e, f])
    };
    let (ks, kt) = (key(s)?, key(t)?);
    // in one order, so the way across is one for every edge of the two
    let (first, second, walls) = if ks <= kt {
        (s, t, [ks, kt])
    } else {
        (t, s, [kt, ks])
    };
    let square = |z: Vec3| z.cross(along).length() <= zone;
    let (at, out, axis) = match (first, second) {
        (Surface::Cylinder(a), Surface::Cylinder(b)) => {
            let (z, w) = (a.frame().z().as_vec(), b.frame().z().as_vec());
            let to = b.frame().origin() - a.frame().origin();
            let to = to - z * to.dot(z);
            let (d, ra, rb) = (to.length(), a.radius().mm(), b.radius().mm());
            // side by side, the second in the first, the first in the second
            let way = [(d - ra - rb, 1.0), (ra - rb - d, 1.0), (rb - ra - d, -1.0)];
            let (_, turn) = way.into_iter().find(|(gap, _)| gap.abs() <= zone)?;
            if d <= zone || !square(z) || !square(w) {
                return None;
            }
            let out = to / d * turn;
            (a.frame().origin() + out * ra, out, z)
        }
        (Surface::Cylinder(k), Surface::Plane(p)) | (Surface::Plane(p), Surface::Cylinder(k)) => {
            let (z, n) = (k.frame().z().as_vec(), p.frame().z().as_vec());
            let d = (p.frame().origin() - k.frame().origin()).dot(n);
            let near = (d.abs() - k.radius().mm()).abs() <= zone;
            if !near || !square(z) || (n.dot(along)).abs() > zone {
                return None;
            }
            (k.frame().origin() + n * d, n, z)
        }
        _ => return None,
    };
    Some((walls, at, out.cross(axis)))
}

/// The places where the face `f` runs through a gap: the two vertices of its boundary, one on either
/// line, with the face on both sides of the chord between them.
fn through(
    draft: &Draft,
    f: FaceId,
    beside: &BTreeMap<VertexId, Vec<Beside>>,
    zone: f64,
    budget: &mut Budget,
    stop: &Stop,
) -> Result<Vec<[VertexId; 2]>, BooleanError> {
    let face = draft.face(f).ok_or_else(defect)?;
    let mut found: BTreeMap<[Wall; 2], [Vec<(VertexId, Point2)>; 2]> = BTreeMap::new();
    for u in face.uses() {
        step(budget, stop)?;
        let v = u.start().ok_or_else(defect)?.id();
        for (walls, side) in beside.get(&v).into_iter().flatten() {
            let [off, on] = found.entry(*walls).or_default();
            let at = use_end(u.record(), false);
            let of_side = if *side { on } else { off };
            of_side.push((v, at));
        }
    }
    let mut out = Vec::new();
    if !found.is_empty() {
        face.read_region_within(budget, stop).map_err(|e| match e {
            CurveError::Exhausted(x) => BooleanError::from(x),
            CurveError::Stopped => BooleanError::Cancelled,
            _ => defect(),
        })?;
    }
    let surface = face.surface();
    for [off, on] in found.into_values() {
        // A round hole across the gap runs through it twice: each place goes with the nearest across.
        let near = |(_, p): &(VertexId, Point2), of: &[(VertexId, Point2)]| {
            let far = |q: Point2| surface.point(*p).distance(surface.point(q));
            (0..of.len()).min_by(|&i, &j| {
                let [x, y] = [i, j].map(|k| of.get(k).map_or(f64::INFINITY, |b| far(b.1)));
                x.total_cmp(&y)
            })
        };
        for (i, first) in off.iter().enumerate() {
            pay(off.len() + on.len(), budget, stop)?;
            let Some(second) = near(first, &on).and_then(|k| on.get(k)) else {
                continue;
            };
            if near(second, &off) != Some(i) {
                continue;
            }
            let ((a, p), (b, q)) = (*first, *second);
            // The face runs on either way across the chord, past the resolution: not where the rim of
            // one side alone, or an edge between the two, runs beside it.
            if chord_off(surface, [p, q]) > zone {
                continue;
            }
            let mut within = true;
            for at in either_side(surface, [p, q]) {
                let mut charge = |n: u64| -> Result<(), BooleanError> {
                    stop.check()?;
                    Ok(budget.charge(n)?)
                };
                let side = at
                    .map(|at| face.contains_uv_by(at, &mut charge))
                    .transpose()?;
                within &= side == Some(Some(UvSide::Inside));
            }
            if within {
                out.push([a, b]);
            }
        }
    }
    Ok(out)
}

/// How far the surface stands off the middle of the chord between two of its places near each other.
fn chord_off(s: &Surface, [p, q]: [Point2; 2]) -> f64 {
    let (a, b) = (s.point(p), s.point(q));
    s.point(p + (q - p) * 0.5).distance(a + (b - a) * 0.5)
}

/// The places a quarter of the chord's length beside its middle, square to it on the surface either way.
fn either_side(s: &Surface, [p, q]: [Point2; 2]) -> [Option<Point2>; 2] {
    let mid = p + (q - p) * 0.5;
    let sides = [Approach::Above; 2];
    let jet = s.jet::<1>(mid, sides);
    let chord = s.point(q) - s.point(p);
    [-0.25, 0.25].map(|k| {
        let n = s.normal(mid, sides)?.as_vec();
        let (u, v, way) = (jet.get(1, 0)?, jet.get(0, 1)?, n.cross(chord) * k);
        // the parameters whose step on the surface is nearest to `way`
        let (e, f, g) = (u.dot(u), u.dot(v), v.dot(v));
        let whole = e * g - f * f;
        let (a, b) = (u.dot(way), v.dot(way));
        (whole > 0.0).then(|| mid + Vec2::new(g * a - f * b, e * b - f * a) * (1.0 / whole))
    })
}

/// Cuts `loops`, those of the face `f`, from vertex `a` to `b` by a new straight edge: one loop
/// that passes both is two, and two loops are one.
fn cut(
    draft: &mut Draft,
    f: FaceId,
    loops: &mut Vec<LoopRecord>,
    [a, b]: [VertexId; 2],
) -> Result<EdgeId, BooleanError> {
    let find = |loops: &[LoopRecord], v: VertexId| {
        loops.iter().enumerate().find_map(|(l, lp)| {
            let at = |u: &EdgeUse| {
                draft
                    .edge(u.edge)
                    .is_some_and(|e| e.geometry().start(u.sense) == v)
            };
            lp.uses.iter().position(at).map(|p| (l, p))
        })
    };
    let (l, p) = find(loops, a).ok_or_else(defect)?;
    let (k, q) = find(loops, b).ok_or_else(defect)?;
    let uv = |loops: &[LoopRecord], (l, p): (usize, usize)| {
        loops.get(l)?.uses.get(p).map(|u| use_end(u, false))
    };
    let from = uv(loops, (l, p)).ok_or_else(defect)?;
    let to = uv(loops, (k, q)).ok_or_else(defect)?;
    let surface = draft.face(f).ok_or_else(defect)?.surface();
    let line = Line::through(surface.point(from), surface.point(to)).map_err(|_| defect())?;
    let image = Line2::through(from, to).map_err(|_| defect())?;
    let interval = Extent1d::new(0.0, 1.0).ok_or_else(defect)?;
    let record = if matches!(surface, Surface::Plane(_)) {
        None
    } else {
        // the most at the middle, up to the rounding of the places
        let size = (surface.point(from) - Point3::ORIGIN).length();
        let off = chord_off(surface, [from, to]) * 1.001 + rounding_of_copies(size).mm();
        Recorded::measured(Length::from_mm(off)).map(Arc::new)
    };
    let curve = Curve::Line(line);
    let mut edge = EdgeGeom::new(EdgeShape::Curve { curve, interval }, [a, b]);
    edge.accuracy.clone_from(&record);
    let e = draft.add_edge(edge).map_err(|_| defect())?;
    let along = |sense: Sense| {
        let curve = Curve2::Line(image);
        let mut u = EdgeUse::new(e, sense, UseGeom::Pcurve { curve, interval });
        u.bound.clone_from(&record);
        u
    };
    let first = loops.get_mut(l).ok_or_else(defect)?;
    // from `a` round
    first.uses.rotate_left(p);
    if l == k {
        let turn = first.uses.len();
        let mut back = first.uses.split_off((q + turn - p) % turn);
        first.uses.push(along(Sense::Reversed));
        back.push(along(Sense::Forward));
        loops.push(LoopRecord::new(back));
    } else {
        let mut other = core::mem::take(&mut loops.get_mut(k).ok_or_else(defect)?.uses);
        other.rotate_left(q);
        let first = loops.get_mut(l).ok_or_else(defect)?;
        first.uses.push(along(Sense::Forward));
        first.uses.append(&mut other);
        first.uses.push(along(Sense::Reversed));
        loops.remove(k);
    }
    Ok(e)
}

/// `loops` on the face `f` shared out to the regions they bound, each its outer loop and its
/// holes; `None` where they bound one alone, or where a loop's turn or place is not proved.
fn regions(
    draft: &Draft,
    f: FaceId,
    loops: Vec<LoopRecord>,
    budget: &mut Budget,
    stop: &Stop,
) -> Result<Option<Vec<Vec<LoopRecord>>>, BooleanError> {
    let rec = draft.face(f).ok_or_else(defect)?.record();
    let (mut outer, mut holes) = (Vec::new(), Vec::new());
    for lp in loops {
        let turn = lp.is_outer_paid(&rec.surface, |work| {
            stop.check()?;
            budget.charge(u64::try_from(work).unwrap_or(u64::MAX))?;
            Ok::<_, BooleanError>(())
        })?;
        match turn {
            Some(true) => outer.push(vec![lp]),
            Some(false) => holes.push(lp),
            None => return Ok(None),
        }
    }
    if outer.len() < 2 {
        return Ok(None);
    }
    let alone: Vec<FaceRecord> = (outer.iter())
        .map(|l| FaceRecord::new(rec.surface.clone(), rec.sides, l.clone()))
        .collect();
    for h in holes {
        let mut home = None;
        for (i, o) in alone.iter().enumerate() {
            let uses = o.loops.iter().map(|l| l.uses.len()).sum();
            let mut side = None;
            for p in on_loop(&h) {
                pay(uses, budget, stop)?;
                side = o.contains_uv(p).filter(|s| *s != UvSide::Near);
                if side.is_some() {
                    break;
                }
            }
            match side {
                Some(UvSide::Inside) => home = Some(i),
                Some(_) => {}
                None => return Ok(None),
            }
        }
        let Some(loops) = home.and_then(|i| outer.get_mut(i)) else {
            return Ok(None);
        };
        loops.push(h);
    }
    Ok(Some(outer))
}

#[cfg(test)]
mod tests;
