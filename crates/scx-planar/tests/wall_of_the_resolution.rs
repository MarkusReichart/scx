//! Row PF10945, Brett's D190: a wall between two loops of exactly the resolution stays, only a thinner one
//! goes. The loops are read as the solids' faces are.

use core::f64::consts::PI;

use scx_num::frame::Sense;
use scx_num::units::{Length, Resolution};
use scx_num::vector2d::{Point2, UnitVec2};
use scx_planar::{PlanarError, Region, Segment};

/// The ring between two circles about (`x`, 0), the wall `t` thick at its thinnest, the hole `by` off.
fn ring(x: f64, by: f64, t: f64) -> Result<Region, PlanarError> {
    let circle = |x: f64, r: f64| Segment::Circle {
        centre: Point2::new(x, 0.0),
        radius: r,
        seam: UnitVec2::X,
        sense: Sense::Forward,
    };
    let inner = 2.0 - by - t;
    let res = Resolution::new(Length::from_mm(1e-5)).unwrap();
    Region::new(vec![circle(x, 2.0)], vec![vec![circle(x + by, inner)]], res)
}

#[test]
fn a_wall_of_exactly_the_resolution_stands_between_two_loops_and_a_thinner_one_does_not() {
    for x in [0.0_f64, 17.0, -250.0, 1e5, -1e5] {
        // The rounding of copies as far out as the outline reaches is all that is allowed under the
        // resolution: 3.6e-10 at 1e5.
        let rounding = scx_num::tol::rounding_of_copies(x.abs() + 2.0).mm();
        for by in [0.0, 0.5] {
            for t in [0.5e-5, 0.9e-5, 0.99e-5, 1e-5 - 3.0 * rounding] {
                assert!(
                    matches!(ring(x, by, t), Err(PlanarError::Touching { .. })),
                    "{x} {by} {t:e}"
                );
            }
            for t in [1e-5 - 0.3 * rounding, 1e-5, 1.01e-5] {
                let made = ring(x, by, t).unwrap_or_else(|e| panic!("{x} {by} {t:e}: {e:?}"));
                assert_eq!(made.holes().len(), 1, "{x} {by} {t:e}");
                // By hand: the outer disc less the hole.
                let want = PI * (4.0 - (2.0 - by - t) * (2.0 - by - t));
                let off = (made.area() - want).abs();
                assert!(off < 1e-9 + 1e-15 * x * x, "{x} {by} {t:e}: {off:e}");
            }
        }
    }
}
