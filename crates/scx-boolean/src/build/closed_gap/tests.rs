// Written for solidcorex. Apache-2.0.
//! The tops of bosses in a row written as one face, as a cut across the gaps between them leaves its
//! face: parted at each gap, every reading paid for first.
#![allow(clippy::unwrap_used, clippy::panic, clippy::indexing_slicing)]

use scx_brep::op::PlainCx;
use scx_brep::{Brep, Document};
use scx_num::frame::Frame;
use scx_surface::Surface;
use scx_testkit::bodies::made;

use super::*;
use crate::{BooleanOp, boolean};

/// `n` bosses of radius 3 on one plate, each touching the next, their tops one face.
fn row(n: u32) -> Brep {
    let doc = Document::default();
    let at = |x: f64, y: f64, z: f64| Frame::new(Point3::new(x, y, z), Vec3::Z, Vec3::X).unwrap();
    let size = [6.0 * f64::from(n) + 8.0, 20.0, 2.0].map(Length::from_mm);
    let mut body = made::block(&at(-7.0, -10.0, -2.0), size, &doc)
        .unwrap()
        .body;
    for i in 0..n {
        let [r, h] = [3.0, 6.0].map(Length::from_mm);
        let boss = made::cylinder(&at(6.0 * f64::from(i), 0.0, -1.0), r, h, &doc);
        let mut plain = PlainCx::new();
        let one = boolean(
            &body,
            &boss.unwrap().body,
            BooleanOp::Union,
            &mut plain.cx(&doc),
        );
        body = one.unwrap().body;
    }
    let mut draft = body.edit();
    let flat = |f| matches!(body.face(f).unwrap().surface(), Surface::Plane(_));
    let ends: Vec<EdgeId> = (body.edges())
        .filter(|e| e.fins().all(|f| flat(f.face)) && e.start().point().z > 4.0)
        .map(scx_brep::Edge::id)
        .collect();
    for e in ends {
        // the two on one surface, as pieces of the face of a tool are
        let fins: Vec<FaceId> = draft.edge(e).unwrap().fins().map(|f| f.face).collect();
        let on = draft.face(fins[0]).unwrap().surface().clone();
        draft.edit_face(fins[1], |r| r.surface = on).unwrap();
        draft.write_pcurves(fins[1], &doc).unwrap();
        draft.merge_faces_across(e, &BTreeSet::new(), &doc).unwrap();
    }
    draft.finish(&doc).unwrap().0
}

/// What [`part`] makes of `body` with a grant of `units`, and what it took.
fn parted(body: &Brep, units: u64, stop: &Stop) -> (Result<(usize, Brep), BooleanError>, u64) {
    let mut budget = Budget::new(units);
    let mut draft = body.edit();
    let made = part(&mut draft, Length::from_mm(1e-5), &mut budget, stop);
    let done = made.map(|m| (m.len(), draft.finish(&Document::default()).unwrap().0));
    (done, budget.used())
}

#[test]
fn a_face_through_closed_gaps_is_one_on_each_side_of_them() {
    for n in [2, 3] {
        let body = row(n);
        let before = body.faces().len();
        let (done, _) = parted(&body, u64::MAX, &Stop::new());
        let (made, after) = done.unwrap();
        assert_eq!(
            (made, after.faces().len()),
            (n as usize - 1, before + n as usize - 1)
        );
        // and parted once
        assert_eq!(parted(&after, u64::MAX, &Stop::new()).0.unwrap().0, 0);
    }
}

#[test]
fn nothing_is_read_without_a_grant_or_past_a_stop() {
    let body = row(2);
    let stop = Stop::new();
    let (none, used) = parted(&body, 0, &stop);
    assert!(
        matches!(none, Err(BooleanError::Exhausted { .. })),
        "{used}"
    );
    stop.set();
    let (halted, used) = parted(&body, u64::MAX, &stop);
    assert!(matches!(halted, Err(BooleanError::Cancelled)));
    assert_eq!(used, 0);
}

#[test]
fn a_short_grant_is_no_answer() {
    let body = row(2);
    let (_, all) = parted(&body, u64::MAX, &Stop::new());
    for units in 0..all {
        let (short, _) = parted(&body, units, &Stop::new());
        assert!(
            matches!(short, Err(BooleanError::Exhausted { .. })),
            "{units} of {all}"
        );
    }
    assert!(parted(&body, all, &Stop::new()).0.is_ok());
}

#[test]
fn ten_times_the_bosses_take_ten_times_the_work() {
    let work = |n: u32| parted(&row(n), u64::MAX, &Stop::new()).1;
    let (few, many) = (work(2), work(20));
    assert!(many >= 7 * few, "{few} and {many}");
}
