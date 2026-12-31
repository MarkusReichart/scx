// Written for solidcorex. Apache-2.0.
//! The edge at the end of a closed crevice (#3608).
//!
//! A union closes the crevice beside two walls that touch, and where the walls end in one plane
//! (the tops of two bosses) a short arc of one of them parts the two ends' faces. Its two faces are
//! one plane and have no section, but the wall it runs along has one with that plane: where the
//! wall moves, or both faces together, the edge is that section between its new ends. It places no
//! vertex: the walls' other edges do, and its two faces count there as the one plane they are.
//!
//! Two faces that the change moves apart are a step's ([`super::step`]).

use scx_brep::{Brep, EdgeId, EdgeShape, FaceId, Vertex};
use scx_num::vector3d::Point3;
use scx_surface::Surface;

use super::Work;
use super::flip::plane;

/// The two faces of an edge at a crevice's end and the wall it runs along.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct CreviceEnd {
    pub(super) faces: [FaceId; 2],
    pub(super) wall: FaceId,
}

/// How far `p` is from `s`, a plane or a cylinder.
fn off(s: &Surface, p: Point3) -> Option<f64> {
    match s {
        Surface::Plane(k) => {
            let f = k.frame();
            Some((p - f.origin()).dot(f.z().as_vec()).abs())
        }
        Surface::Cylinder(k) => {
            let (w, z) = (p - k.frame().origin(), k.frame().z().as_vec());
            Some(((w - z * w.dot(z)).length() - k.radius().mm()).abs())
        }
        _ => None,
    }
}

/// The wall among the faces round both `ends` that `at`, points of an edge, are nearest to, where
/// they are within `zone` of it.
fn wall_along(
    body: &Brep,
    ends: [Vertex<'_>; 2],
    not: [FaceId; 2],
    at: [Point3; 3],
    zone: f64,
) -> Option<FaceId> {
    let round = |v: Vertex<'_>| -> Vec<FaceId> {
        (v.edges().flat_map(|e| e.fins().map(|f| f.face)))
            .filter(|f| !not.contains(f))
            .collect()
    };
    let [first, last] = ends.map(round);
    (first.into_iter().filter(|f| last.contains(f)))
        .filter_map(|f| {
            let s = body.face(f)?.surface();
            let far = at.map(|p| off(s, p));
            let far = far.into_iter().try_fold(0.0, |m: f64, d| Some(m.max(d?)))?;
            (far <= zone).then_some((f, far))
        })
        .min_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(&b.0)))
        .map(|(f, _)| f)
}

impl Work<'_, '_> {
    /// `e` as the edge at a closed crevice's end, its two faces one plane before the change and
    /// after it (module docs).
    pub(super) fn crevice_end(&self, e: EdgeId) -> Option<CreviceEnd> {
        let edge = self.body.edge(e)?;
        let mut fins = edge.fins().map(|f| f.face);
        let (a, b, None) = (fins.next()?, fins.next()?, fins.next()) else {
            return None;
        };
        if a == b {
            return None;
        }
        let was = |f: FaceId| plane(self.body.face(f)?.surface());
        let now = |f: FaceId| plane(self.surface(f)?);
        let (old, new) = ([was(a)?, was(b)?], [now(a)?, now(b)?]);
        let EdgeShape::Curve { curve, interval } = edge.shape() else {
            return None;
        };
        let at = [interval.min(), interval.max()].map(|t| curve.point(t));
        // the old ends, gone with the first face's plane
        let gone = at.map(|p| p - new[0].1 * (p - new[0].0).dot(new[0].1));
        if !self.one_plane(old[0], old[1], at) || !self.one_plane(new[0], new[1], gone) {
            return None;
        }
        let [first, last] = at;
        let at = [first, curve.point(interval.mid()), last];
        let ends = [edge.start(), edge.end()];
        let wall = wall_along(self.body, ends, [a, b], at, self.res.zone().mm())?;
        Some(CreviceEnd {
            faces: [a, b],
            wall,
        })
    }
}
