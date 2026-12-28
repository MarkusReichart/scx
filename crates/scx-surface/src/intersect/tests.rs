// Written for solidcorex. Apache-2.0.
//! How far whole turns move a conic's angle, against the angle itself.

#![allow(clippy::unwrap_used)]

use core::f64::consts::FRAC_PI_2;

use scx_curve::Ellipse;

use super::*;

/// Review 1276T of row PF7507: the angle pi/2 on a closed ellipse, one semiaxis much shorter than
/// the other, whose extent starts 134217729 turns on. Placing it there moves it by 6.65e-8 and the
/// turn that joins the curve's two ends by 5.56e-8 more, the same way: the end of the joined
/// piece is 1.2211e-7 off (exact arithmetic on the doubles), past what either alone allows. A
/// curve that is not closed has no such join.
#[test]
fn a_cut_carried_over_a_closed_conics_join_is_charged_both_turns() {
    let frame = Frame::new(Point3::ORIGIN, Vec3::Z, Vec3::X).unwrap();
    let (a, b) = (Length::from_mm(2.0), Length::from_mm(0.01));
    let c = Curve::from(Ellipse::new(frame, a, b, Sense::Forward).unwrap());
    let lo = 134_217_729.0 * TAU;
    let closed = Path::of(&c, &Extent1d::new(lo, lo + TAU).unwrap()).unwrap();
    assert!(closed.closed);
    let t = FRAC_PI_2;
    let to = closed.turned(t);
    let on = to + TAU;
    // The sine of the angle from `t`: the cross product of the two directions.
    let off = |x: f64| fmath::sin(x) * fmath::cos(t) - fmath::cos(x) * fmath::sin(t);
    assert!((off(to).abs() - 6.647_38e-8).abs() < 1e-12, "{}", off(to));
    assert!((off(on).abs() - 1.221_10e-7).abs() < 1e-12, "{}", off(on));
    let each = closed.turn_error(t, to).max(closed.turn_error(to, on));
    assert!(each < off(on).abs(), "{each}");
    let charged = closed.placing_error(t);
    assert!(
        charged >= off(on).abs() && charged < 2.0 * off(on).abs(),
        "{charged}"
    );
    let open = Path::of(&c, &Extent1d::new(lo, lo + 2.0).unwrap()).unwrap();
    assert_eq!(open.placing_error(t), open.turn_error(t, to));
}

/// Row PF10945: a rim and a wall of radius 1.5, their centres `2e-5` apart, cross where the common chord
/// halves the offset, a resolution from the place of each that faces across it. They meet at `1.3e-5`
/// radians, and read off the wall's distance alone the crossing was `1.9e-12` along the rim from there.
/// The same for unlike radii, a rim that runs the other way, and in turned frames far from the origin.
#[test]
fn a_rim_crosses_a_wall_beside_it_on_their_common_chord() {
    let mm = Length::from_mm;
    let (r, d) = (1.5, 2e-5);
    for (z, x, along) in [
        (Vec3::Z, Vec3::X, Vec3::new(0.0, -1.0, 0.0)),
        (Vec3::X, Vec3::new(0.0, 0.6, 0.8), Vec3::Y),
    ] {
        for (home, less, sense) in [
            (Point3::ORIGIN, 0.0, Sense::Forward),
            (Point3::ORIGIN, 1e-5, Sense::Reversed),
            (Point3::new(0.0, 16.0, 32.0), 0.0, Sense::Reversed),
        ] {
            let wall_frame = Frame::new(home, z, x).unwrap();
            let wall =
                Surface::from(crate::Cylinder::new(wall_frame, mm(r), Sense::Forward).unwrap());
            let centre = home + along * d;
            // the offset as the two centres are stored
            let to = centre - home;
            let rim_r = r - less;
            let frame = Frame::new(centre + z * 3.0, z, x).unwrap();
            let rim = Curve::from(scx_curve::Circle::new(frame, mm(rim_r), sense).unwrap());
            let hits = intersect_curve(
                &rim,
                &Extent1d::new(0.0, TAU).unwrap(),
                &wall,
                &Extent2d::from_bounds(0.0, -10.0, TAU * r, 10.0).unwrap(),
                Resolution::new(mm(1e-6)).unwrap(),
                &mut Budget::unlimited(),
                &Stop::new(),
            )
            .unwrap();
            assert_eq!(hits.len(), 2, "{hits:?}");
            // how far along the offset the common chord stands from the rim's centre
            let off = to.length();
            let chord = ((r - rim_r) * (r + rim_r) - off * off) / (2.0 * off);
            for h in hits {
                let CurveSurfaceHit::Point { point, contact, .. } = h else {
                    panic!("{h:?}")
                };
                assert_eq!(contact, Contact::Crossing);
                let at = (point - (centre + z * 3.0)).dot(to) / off;
                // the units of the coordinates, and of the parameter times the radius
                assert!(
                    (at - chord).abs() < 2e-14,
                    "{home:?} {less}: {at:e} {chord:e}"
                );
            }
        }
    }
}
