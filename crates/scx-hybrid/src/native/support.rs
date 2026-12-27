// Written for solidcorex. Apache-2.0.
//! Lower bounds against whole supporting surfaces, independent of trims.
use scx_bodyq::{CylinderFace, Nearest, OutwardPlane};
use scx_num::{frame::Frame, interval::Ivl, vector3d::Point3};
use scx_nurbs_surface::NurbsSurface;

type WeightedNet<'a> = (&'a [[f64; 3]], &'a [f64]);

/// [`control_hull`] of a whole net. A piece cut from a periodic net's copies is read on that net's
/// formula, and where two copies meet it stores only one of their two end rows: its own controls
/// do not hold the surface, so they prove nothing.
pub(super) fn net_beyond(
    n: &NurbsSurface<3>,
    p: Point3,
    w: Point3,
    budget: &mut scx_num::budget::Budget,
    stop: &scx_num::budget::Stop,
) -> Result<bool, scx_field::Error> {
    if !core::ptr::eq(n.formula(), n) {
        return Ok(false);
    }
    // Both accessors borrow the same optional rational net.
    let weighted = n
        .weighted_points()
        .zip(n.weights())
        .map(|(h, r)| (h.points(), r.points()));
    control_hull(n.points().points(), weighted, p, w, budget, stop)
}

// Let w be the boundary witness already found and p the query. If every
// control c satisfies (c - w) · (p - w) <= 0, so does every point of the
// spline surface by convexity. The entire surface is then at least
// |p - w| away. This comparison includes equality and needs no tolerance.
pub(super) fn control_hull(
    points: &[[f64; 3]],
    weighted: Option<WeightedNet<'_>>,
    p: Point3,
    w: Point3,
    budget: &mut scx_num::budget::Budget,
    stop: &scx_num::budget::Stop,
) -> Result<bool, scx_field::Error> {
    if points.is_empty() || p == w {
        return Ok(false);
    }
    for &c in points {
        scx_field::charge(budget, stop, 1)?;
        if scx_num::predicates::angle_dot_sign(w, c.into(), p).is_gt() {
            return Ok(false);
        }
    }
    // Cartesian P and homogeneous H = r P can be rounded separately.
    // Check both nets. For positive weights the rational surface is a
    // convex combination of H/r. Multiply the inequality by r so we
    // never round H/r back onto the supporting plane.
    if let Some((numerators, weights)) = weighted {
        if numerators.len() != points.len() || weights.len() != points.len() {
            return Ok(false);
        }
        for (&h, &r) in numerators.iter().zip(weights) {
            scx_field::charge(budget, stop, 1)?;
            if !r.is_finite()
                || r <= 0.
                || !h.iter().all(|x| x.is_finite())
                || scx_num::predicates::homogeneous_angle_dot_sign(w, h.into(), r, p).is_gt()
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

// The same supporting half-space test for an entire plane. Use both
// stored parametric directions directly. A rounded normal need not be
// exactly perpendicular to either one. This includes a tie on the rim.
pub(super) fn plane_beyond(frame: &Frame, p: Point3, w: Point3) -> bool {
    use scx_num::predicates::{angle_dot_sign, dot_sign};
    p != w
        && dot_sign(w, p, frame.x().as_vec()).is_eq()
        && dot_sign(w, p, frame.y().as_vec()).is_eq()
        && angle_dot_sign(w, frame.origin(), p).is_le()
}

fn offset(p: Point3, origin: Point3) -> [Ivl; 3] {
    let delta = |x, y| Ivl::from(x).sub_ulp(Ivl::from(y));
    [
        delta(p.x, origin.x),
        delta(p.y, origin.y),
        delta(p.z, origin.z),
    ]
}

fn norm([x, y, z]: [Ivl; 3]) -> Ivl {
    x.mul_ulp(x)
        .add_ulp(y.mul_ulp(y))
        .add_ulp(z.mul_ulp(z))
        .sqrt_ulp()
}

// Signed distance to the supporting plane, even when the projected
// point is too close to a trim to classify it.
pub(super) fn plane(c: OutwardPlane, p: Point3) -> Ivl {
    let [x, y, z] = offset(p, c.point);
    let normal = c.outward.to_point().to_array().map(Ivl::from);
    let [u, v, w] = normal;
    x.mul_ulp(u)
        .add_ulp(y.mul_ulp(v))
        .add_ulp(z.mul_ulp(w))
        .div_ulp(norm(normal))
}

// A stored frame A can differ slightly from an orthogonal matrix.
// The Gershgorin discs of AᵀA enclose every squared stretch, including
// the effect of non-orthogonal columns. Preserve signed permutations.
fn squared_stretch(f: &Frame) -> Ivl {
    if f.signed_axis_offsets(f.origin()).is_some() {
        return Ivl::from(1.);
    }
    let [x, y, z] = [f.x(), f.y(), f.z()].map(|a| a.as_vec().to_array().map(Ivl::from));
    let dot = |[a, b, c]: [Ivl; 3], [u, v, w]: [Ivl; 3]| {
        a.mul_ulp(u).add_ulp(b.mul_ulp(v)).add_ulp(c.mul_ulp(w))
    };
    let disc = |r, s, t| {
        let radius = Ivl::from(dot(r, s).mag())
            .add_ulp(Ivl::from(dot(r, t).mag()))
            .hi;
        dot(r, r).add_ulp(Ivl::new(-radius, radius))
    };
    disc(x, y, z).hull(disc(y, x, z)).hull(disc(z, x, y))
}

// For a sphere these are the radii of A(r u), |u| = 1. A cylinder's
// distance to its axis is min_h |A(r u, h)|, |u| = 1 in two dimensions.
// Every height gives the same lower bound and h = 0 gives the upper.
fn radii(f: &Frame, radius: f64) -> Ivl {
    let squared = squared_stretch(f);
    if squared == Ivl::from(1.) {
        Ivl::from(radius)
    } else {
        Ivl::from(radius).mul_ulp(squared.sqrt_ulp())
    }
}

// For any nonzero axis a, rho = |(p - origin) x a| / |a|.
fn axis_distance(c: CylinderFace, p: Point3) -> Ivl {
    let [x, y, z] = offset(p, c.axis_point);
    let axis = c.axis.to_point().to_array().map(Ivl::from);
    let [u, v, w] = axis;
    let cross = [
        y.mul_ulp(w).sub_ulp(z.mul_ulp(v)),
        z.mul_ulp(u).sub_ulp(x.mul_ulp(w)),
        x.mul_ulp(v).sub_ulp(y.mul_ulp(u)),
    ];
    norm(cross).div_ulp(norm(axis))
}

pub(super) fn cylinder(c: CylinderFace, frame: &Frame, p: Point3) -> Ivl {
    axis_distance(c, p).sub_ulp(radii(frame, c.radius.mm()))
}

// The entire supporting sphere is a superset of any trim. Preserve
// exact coordinate-axis distances, including the centre and both poles,
// only where the radius is exact in world coordinates.
pub(super) fn sphere(s: &scx_surface::Sphere, p: Point3) -> Ivl {
    let c = s.frame().origin();
    let r = radii(s.frame(), s.radius().mm());
    let mut nonzero = p
        .to_array()
        .into_iter()
        .zip(c.to_array())
        .filter(|(a, b)| a != b);
    let (x, y) = nonzero.next().unwrap_or((0., 0.));
    if nonzero.next().is_none() {
        let d = Ivl::difference(x.max(y), x.min(y));
        if d.lo == d.hi && r.lo == r.hi {
            return Ivl::difference(d.lo, r.lo);
        }
    }
    norm(offset(p, c)).sub_ulp(r)
}

// Write the support as r B u with |u| = 1. For a cylinder first
// project off the free axis, so B is the projected pair of columns.
// As in radii(), the eigenvalues of G = BᵀB stay in [a, b] for both
// shapes. Let x be the query offset, projected the same way.
//
// At an interior minimum Bᵀx = r(G - λI)u. The tangent second
// derivative gives λ <= b. A distinct tie v needs λ >= a: the
// squared distance change is r² (v-u)ᵀ(G-λI)(v-u), plus any squared
// axial displacement. Hence sqrt(a) |x| <= |Bᵀx| <= r (b-a).
// Outside this band a smooth interior minimum cannot have a tie.
fn isolated(frame: &Frame, radius: f64, rho: Ivl, zone: f64) -> bool {
    let g = squared_stretch(frame);
    if !g.is_finite() || !g.is_positive() || !rho.is_finite() {
        return false;
    }
    let band = Ivl::difference(g.hi, g.lo)
        .mul_ulp(Ivl::from(radius))
        .div_ulp(g.sqrt_ulp());
    band.is_finite() && rho.lo > zone.max(band.hi)
}

pub(super) fn cylinder_isolated(c: CylinderFace, frame: &Frame, p: Point3, zone: f64) -> bool {
    isolated(frame, c.radius.mm(), axis_distance(c, p), zone)
}

pub(super) fn sphere_isolated(s: &scx_surface::Sphere, p: Point3, zone: f64) -> bool {
    let f = s.frame();
    isolated(f, s.radius().mm(), norm(offset(p, f.origin())), zone)
}

// A great-circle arc can itself attain the minimum over the complete
// sphere. The kernel already compared its foot with both endpoints.
// Never assume that a removed pole or the rest of that circle is present.
pub(super) fn radial_edge(
    face: scx_brep::Face<'_>,
    s: &scx_surface::Sphere,
    p: Point3,
    budget: &mut scx_num::budget::Budget,
    stop: &scx_num::budget::Stop,
) -> Result<bool, scx_field::Error> {
    // The circle checks prove their own frame. Its nominal radius
    // need not be a radius of a sphere with a different stored frame.
    if s.frame().signed_axis_offsets(s.frame().origin()).is_none() {
        return Ok(false);
    }
    for use_ in face.uses() {
        scx_field::charge(budget, stop, 1)?;
        let edge = use_.edge();
        if let scx_brep::EdgeShape::Curve {
            curve: scx_curve::Curve::Circle(circle),
            interval,
        } = edge.shape()
            && edge.geometry().accuracy.is_none()
            && circle.frame().origin() == s.frame().origin()
            && circle.radius() == s.radius()
        {
            if circle.covers_radial_foot(p, interval) {
                return Ok(true);
            }
            // STEP can put the retained pole exactly at the start of
            // the meridian. The edge search compares the stored vertex.
            if circle.radial_endpoint_at_zero(p, interval) {
                let vertex = if interval.min() == 0. {
                    edge.start()
                } else {
                    edge.end()
                };
                if vertex.accuracy().is_none() && vertex.point() == circle.point(0.) {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

// Account for the rim's recorded deviation and the coincidence zone.
// Recompute an upper endpoint for distance to the *other* witness from
// its coordinates, also retaining the kernel's distance if larger.
pub(super) fn farther(gap: Ivl, p: Point3, hit: &Nearest, zone: f64, rim: f64) -> bool {
    gap.is_finite() && upper(p, hit, zone, rim).is_some_and(|limit| gap.mig() > limit)
}

pub(super) fn upper(p: Point3, hit: &Nearest, zone: f64, rim: f64) -> Option<f64> {
    let witness = norm(offset(p, hit.point));
    let limit = Ivl::from(witness.hi.max(hit.distance.mm()))
        .add_ulp(Ivl::from(zone))
        .add_ulp(Ivl::from(rim));
    (witness.is_finite() && limit.is_finite()).then_some(limit.hi)
}
