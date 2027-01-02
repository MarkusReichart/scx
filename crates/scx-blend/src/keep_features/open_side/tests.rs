// Written for solidcorex. Apache-2.0.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use scx_boolean::{BooleanOp, boolean};
use scx_brep::Document;
use scx_brep::op::PlainCx;
use scx_make::{Span, extrude};
use scx_num::budget::Stop;
use scx_num::error::ErrorKind;
use scx_num::units::Length;
use scx_surface::blend::Section;

use super::*;

fn prism(p: &[[f64; 2]], [lo, hi]: [f64; 2]) -> Brep {
    let doc = Document::default();
    let at = |i: usize| Point2::new(p[i % p.len()][0], p[i % p.len()][1]);
    let sides = (0..p.len())
        .map(|i| Segment::line(at(i), at(i + 1)))
        .collect();
    let region = Region::new(sides, Vec::new(), doc.resolution()).unwrap();
    let span = Span::new(Length::from_mm(lo), Length::from_mm(hi));
    extrude(&region, &Frame::WORLD, span, &mut PlainCx::new().cx(&doc))
        .unwrap()
        .body
}

/// A plate along x with `n` pockets open at its near side, each 2 wide, from y -3 on, and a bar on it
/// whose foot stands at y 0.
fn comb(n: u32) -> Brep {
    let long = 4.0 * f64::from(n);
    let mut outline = vec![[0.0, 4.0], [0.0, -6.0]];
    for i in 0..n {
        let x = 4.0 * f64::from(i) + 1.0;
        outline.extend([[x, -6.0], [x, -3.0], [x + 2.0, -3.0], [x + 2.0, -6.0]]);
    }
    outline.extend([[long, -6.0], [long, 4.0]]);
    let doc = Document::default();
    let mut plain = PlainCx::new();
    let join = |a: &Brep, b: &Brep, plain: &mut PlainCx| {
        boolean(a, b, BooleanOp::Union, &mut plain.cx(&doc))
            .unwrap()
            .body
    };
    let under = prism(
        &[[0.0, -6.0], [long, -6.0], [long, 4.0], [0.0, 4.0]],
        [-5.0, -2.0],
    );
    let bar = prism(
        &[[0.5, 0.0], [long - 0.5, 0.0], [long - 0.5, 3.0], [0.5, 3.0]],
        [0.0, 6.0],
    );
    let plate = join(&prism(&outline, [-2.0, 0.0]), &under, &mut plain);
    join(&plate, &bar, &mut plain)
}

/// The bar's near foot, rounded by `r`.
fn foot(b: &Brep, r: f64) -> BlendAsk {
    let on = |p: Point3| p.y.abs() < 1e-9 && p.z.abs() < 1e-9;
    let edge = (b.edges()).find(|e| on(e.start().point()) && on(e.end().point()));
    BlendAsk {
        edges: vec![edge.unwrap().id()],
        size: Size::Radius(Length::from_mm(r)),
        section: Section::Circle,
    }
}

fn found(b: &Brep, r: f64, budget: &mut Budget, stop: &Stop) -> Result<usize, InsertError> {
    let doc = Document::default();
    let mut plain = PlainCx::new();
    let mut cx = plain.cx(&doc);
    cx.stop = stop;
    let ask = foot(b, r);
    let asked = ask.edges.iter().copied().collect();
    cuts(b, &[ask], (&asked, &BTreeSet::new()), budget, &cx).map(|f| f.len())
}

/// Each pocket in the round's reach is a cut, and none is where the round ends short of them or at them, to within
/// twice the resolution.
#[test]
fn the_pockets_in_reach_are_read() {
    let b = comb(3);
    for (r, n) in [(2.0, 0), (3.0, 0), (3.00001, 0), (3.0001, 3), (4.0, 3)] {
        let got = found(&b, r, &mut Budget::unlimited(), &Stop::new()).unwrap();
        assert_eq!(got, n, "{r}");
    }
}

/// A ball about the corner at (2, -12) of a boss to its left and above, of reach 10: it turns from the one side to
/// the other, and never back over the boss's far side.
#[test]
fn a_ball_reaches_ahead_of_its_corner_only() {
    let at = |x: f64, y: f64| Point2::new(x, y);
    let past = [Vec2::new(0.0, -1.0), Vec2::new(1.0, 0.0)];
    let foot = Foot {
        edge: comb(1).edges().next().unwrap().id(),
        shape: Shape::Line(
            [at(2.0, 12.0), at(2.0, -12.0)],
            [End::Free, End::Ball(10.0, past)],
        ),
        far: 10.0,
    };
    for (from, to, over) in [
        (at(-7.0, -11.0), at(-7.0, -5.0), false),
        (at(-7.0, -14.0), at(-7.0, -30.0), false),
        (at(9.0, -19.0), at(9.0, -30.0), true),
        (at(9.0, -20.0), at(9.0, -30.0), false),
        (at(-20.0, -14.0), at(20.0, -14.0), true),
    ] {
        assert_eq!(foot.turns_over([from, to]), over, "{from:?} {to:?}");
    }
}

#[test]
fn nothing_is_read_without_a_grant_or_past_a_stop() {
    let b = comb(3);
    let got = found(&b, 4.0, &mut Budget::new(0), &Stop::new());
    assert!(matches!(got, Err(InsertError::Exhausted(_))), "{got:?}");
    let stop = Stop::new();
    stop.set();
    let mut all = Budget::unlimited();
    let got = found(&b, 4.0, &mut all, &stop);
    assert!(matches!(got, Err(InsertError::Stopped)), "{got:?}");
    assert_eq!(all.used(), 0);
}

/// Every grant short of the whole cost ends as that, never as an answer about the cuts.
#[test]
fn a_short_grant_is_no_answer() {
    let b = comb(3);
    let on = |limit: u64| {
        let mut budget = Budget::new(limit);
        found(&b, 4.0, &mut budget, &Stop::new()).map(|n| (n, budget.used()))
    };
    let (n, cost) = on(u64::MAX).unwrap();
    assert_eq!(n, 3);
    for limit in 0..cost {
        let got = on(limit);
        let kind = got.as_ref().map_err(InsertError::kind);
        assert_eq!(
            kind.err(),
            Some(ErrorKind::Exhausted),
            "{limit} of {cost}: {got:?}"
        );
    }
    assert_eq!(on(cost).unwrap(), (n, cost));
}

/// Ten times the pockets report about ten times the work, with the round over them and short of them.
#[test]
fn the_work_goes_with_the_outline() {
    for r in [2.0, 4.0] {
        let work = |n: u32| {
            let mut budget = Budget::unlimited();
            found(&comb(n), r, &mut budget, &Stop::new()).unwrap();
            budget.used()
        };
        let (few, many) = (work(12), work(120));
        assert!(many >= 5 * few && many <= 15 * few, "{r}: {few}, {many}");
    }
}
