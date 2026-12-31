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

use std::collections::BTreeSet;

use scx_brep::{EdgeId, EdgeShape, FaceId};
use scx_num::vector3d::Point3;
use scx_surface::Surface;

use super::Work;
use super::flip::plane;
use crate::crevice::Halted;
use crate::error::LocalError;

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

impl Work<'_, '_> {
    /// `e` as the edge at a closed crevice's end, its two faces one plane before the change and
    /// after it (module docs). Each edge round its ends is paid for before it is read.
    pub(super) fn crevice_end(&mut self, e: EdgeId) -> Result<Option<CreviceEnd>, LocalError> {
        self.pay_one()?;
        let Some((faces, at)) = self.in_one_plane(e) else {
            return Ok(None);
        };
        let (body, zone) = (self.body, self.res.zone().mm());
        let Some(edge) = body.edge(e) else {
            return Ok(None);
        };
        // the wall round both ends the edge is nearest to, within the zone
        let mut round = [BTreeSet::new(), BTreeSet::new()];
        for (v, round) in [edge.start(), edge.end()].into_iter().zip(&mut round) {
            for x in v.edges() {
                self.pay_one()?;
                round.extend(x.fins().map(|f| f.face).filter(|f| !faces.contains(f)));
            }
        }
        let [first, last] = round;
        let far = |f: FaceId| {
            let s = body.face(f)?.surface();
            let mut each = at.into_iter().map(|p| off(s, p));
            each.try_fold(0.0, |m: f64, d| Some(m.max(d?)))
        };
        Ok((first.intersection(&last))
            .filter_map(|&f| Some((f, far(f)?)))
            .filter(|&(_, d)| d <= zone)
            .min_by(|a, b| a.1.total_cmp(&b.1))
            .map(|(wall, _)| CreviceEnd { faces, wall }))
    }

    /// One unit, before what it pays for.
    fn pay_one(&mut self) -> Result<(), Halted> {
        self.stop.check()?;
        Ok(self.budget.charge(1)?)
    }

    /// The two faces of `e` where they are one plane before the change and after it, and the edge's
    /// first point, middle and last.
    fn in_one_plane(&self, e: EdgeId) -> Option<([FaceId; 2], [Point3; 3])> {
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
        let at = [interval.min(), interval.mid(), interval.max()].map(|t| curve.point(t));
        let ends = [at[0], at[2]];
        // the old ends, gone with the first face's plane
        let gone = ends.map(|p| p - new[0].1 * (p - new[0].0).dot(new[0].1));
        let one = self.one_plane(old[0], old[1], ends) && self.one_plane(new[0], new[1], gone);
        one.then_some(([a, b], at))
    }
}
