// Written for solidcorex.
use super::super::{Op, Refinement, mesh_with_budget, refined_with_budget};
use super::{Aabb, Error, Field, MeshError, TICKS, Vec3, segments};
use crate::{Mesh, Settings, embedding::Contact};
use scx_field::Sphere;
use scx_num::budget::{Budget, Stop};

const DOMAIN: Aabb = Aabb {
    min: [-1.; 3],
    max: [1.; 3],
};
const SETTINGS: Settings = Settings {
    tolerance: 0.5,
    max_cells: 100_000,
};
const SEARCH: Refinement = Refinement {
    max_probes: 100_000,
    fit: false,
};

fn pocket(options: Refinement, cells: usize, budget: &mut Budget) -> Result<Mesh, MeshError> {
    let ball = Sphere {
        center: [0.11, 0.113, 0.092],
        radius: 0.018,
    };
    refined_with_budget(
        &[&ball],
        &[Op::Field(0)],
        DOMAIN,
        Settings {
            max_cells: cells,
            ..SETTINGS
        },
        options,
        budget,
        &Stop::new(),
    )
}

#[test]
fn each_optional_sample_charges_the_mesh_and_the_provider() -> Result<(), MeshError> {
    let run = |max_probes| {
        let mut budget = Budget::unlimited();
        pocket(
            Refinement {
                max_probes,
                ..SEARCH
            },
            SETTINGS.max_cells,
            &mut budget,
        )?;
        Ok::<_, MeshError>(budget.used())
    };
    let base = run(0)?;
    for limit in [1, 2, 5, 17] {
        assert_eq!(run(limit)?, base + 2 * limit as u64);
    }
    Ok(())
}

#[test]
fn a_hidden_ball_needs_both_a_witness_and_room_for_the_new_cells() -> Result<(), MeshError> {
    let coarse = pocket(
        Refinement {
            max_probes: 1,
            ..SEARCH
        },
        SETTINGS.max_cells,
        &mut Budget::unlimited(),
    )?;
    assert!(coarse.triangles.is_empty());
    assert_eq!(coarse.unresolved.len(), 1);
    let mut budget = Budget::unlimited();
    let mut found = pocket(SEARCH, SETTINGS.max_cells, &mut budget)?;
    assert!(!found.triangles.is_empty());
    let fitted = pocket(
        Refinement {
            fit: true,
            ..SEARCH
        },
        found.visited_cells,
        &mut Budget::unlimited(),
    )?;
    assert_eq!(found.triangles, fitted.triangles);
    assert_eq!(found.unresolved.len(), fitted.unresolved.len());
    assert_ne!(found.vertices, fitted.vertices);
    let mut exact = Budget::new(budget.used());
    let replay = pocket(SEARCH, found.visited_cells, &mut exact)?;
    assert_eq!(exact.remaining(), 0);
    assert_eq!(found.vertices, replay.vertices);
    assert_eq!(found.triangles, replay.triangles);
    assert!(matches!(
        pocket(SEARCH, found.visited_cells - 1, &mut Budget::unlimited()),
        Err(MeshError::Budget)
    ));
    assert!(matches!(
        pocket(
            SEARCH,
            found.visited_cells,
            &mut Budget::new(budget.used() - 1)
        ),
        Err(MeshError::Field(Error::Limit))
    ));
    found.unresolved.clear(); // Check the supplied triangles alone.
    assert!(found.is_closed_preview());
    assert!(matches!(found.self_contact(1_000_000)?, Contact::Clear));
    Ok(())
}

fn euler(mesh: &Mesh) -> usize {
    // A closed triangular surface has three edges per two faces.
    mesh.vertices.len() - mesh.triangles.len() / 2
}

#[test]
fn the_overlap_between_grid_lines_connects_two_balls() -> Result<(), MeshError> {
    for axis in 0..3 {
        let sphere = |x| {
            let mut center = [x, 0.124, 0.117];
            center.rotate_right(axis);
            Sphere {
                center,
                radius: 0.325,
            }
        };
        let a = sphere(-0.20);
        let b = sphere(0.44);
        let fields: [&dyn Field; 2] = [&a, &b];
        let program = [Op::Field(0), Op::Field(1), Op::Union];
        let stop = Stop::new();
        let mut base = Budget::unlimited();
        let raw = mesh_with_budget(&fields, &program, DOMAIN, SETTINGS, &mut base, &stop)?;
        let run = |options, budget: &mut Budget| {
            refined_with_budget(&fields, &program, DOMAIN, SETTINGS, options, budget, &stop)
        };
        let mut disabled = Budget::unlimited();
        let off = run(
            Refinement {
                max_probes: 0,
                ..SEARCH
            },
            &mut disabled,
        )?;
        assert_eq!(base.used(), disabled.used());
        assert_eq!(raw.vertices, off.vertices);
        assert_eq!(raw.triangles, off.triangles);
        assert_eq!(euler(&raw), 4);
        let mut joined = run(SEARCH, &mut Budget::unlimited())?;
        assert_eq!(euler(&joined), 2);
        joined.unresolved.clear();
        assert!(joined.is_closed_preview());
        assert!(matches!(joined.self_contact(20_000_000)?, Contact::Clear));
    }
    Ok(())
}

#[test]
fn optional_probes_propagate_hard_errors_and_preserve_uncertainty() -> Result<(), MeshError> {
    struct OffGrid(Error);
    impl Field for OffGrid {
        fn sample(&self, _: Vec3) -> Result<f64, Error> {
            Err(Error::Defect)
        }
        fn sample_with(&self, p: Vec3, _: &mut Budget, stop: &Stop) -> Result<f64, Error> {
            if p.into_iter().all(|x| x.abs() == 1.) {
                return Ok(1.);
            }
            match self.0 {
                Error::Cancelled => {
                    stop.set();
                    Ok(1.)
                }
                Error::Invalid => Ok(f64::NAN),
                e => Err(e),
            }
        }
    }
    let run = |err| {
        refined_with_budget(
            &[&OffGrid(err)],
            &[Op::Field(0)],
            DOMAIN,
            Settings {
                tolerance: 4.,
                max_cells: 1,
            },
            SEARCH,
            &mut Budget::unlimited(),
            &Stop::new(),
        )
    };
    for err in [Error::Unknown, Error::Unsupported] {
        let mesh = run(err)?;
        assert_eq!(mesh.unresolved.len(), 1);
        assert!(mesh.triangles.is_empty());
    }
    assert!(matches!(run(Error::Invalid), Err(MeshError::InvalidInput)));
    assert!(matches!(
        run(Error::Cancelled),
        Err(MeshError::Field(Error::Cancelled))
    ));
    assert!(matches!(
        run(Error::Defect),
        Err(MeshError::Field(Error::Defect))
    ));
    Ok(())
}

#[test]
fn a_rounded_endpoint_or_exhausted_grid_index_is_refused() {
    let cuts = [(0, TICKS / 2)];
    assert!(matches!(
        segments(&cuts, 0, 1., 1f64.next_up()),
        Err(MeshError::Precision)
    ));
    assert!(matches!(
        segments(&cuts, u32::MAX, 0., 1.),
        Err(MeshError::Precision)
    ));
}
