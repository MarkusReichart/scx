// Written for solidcorex. Apache-2.0.
use super::*;
use core::f64::consts::TAU;
use scx_num::fmath::hypot;

const GRID: Screw<'static> = Screw {
    ends: [-1., 3.5],
    pitch: 2.,
    phases: &[0., 0.1875, 0.625],
    sectors: 13,
    radii: [0.5, 3.],
    width: 1e-7,
    max_vertices: 1024,
};

// A clipped rod with a rotating section. The largest radius follows
// the second station. Both end discs have zero field in their interiors.
struct Rod(Screw<'static>);

impl Field for Rod {
    fn sample(&self, [x, y, z]: Vec3) -> Result<f64, Error> {
        let [a, b] = self.0.ends;
        let theta = TAU * ((z - a) / self.0.pitch.abs() - 0.1875) * self.0.pitch.signum();
        let (s, c) = sin_cos(theta);
        Ok((hypot(x, y) - 1.5 - 0.25 * (x * c + y * s))
            .max(a - z)
            .max(z - b))
    }
    fn sample_with(&self, p: Vec3, budget: &mut Budget, stop: &Stop) -> Result<f64, Error> {
        charge(budget, stop, 3)?;
        self.sample(p)
    }
}

#[test]
fn crest_runs_edge_to_edge_between_cap_fans() -> Result<(), Error> {
    for pitch in [2., -2.] {
        let g = Screw { pitch, ..GRID };
        let m = g.preview(&Rod(g), &mut Budget::unlimited(), &Stop::new())?;
        let shells = m.shell_orientations(1_000_000).map_err(|_| Error::Defect)?;
        assert!(matches!(shells.as_slice(),[shell] if shell.outward));
        let mut crest = Vec::new();
        for (id, &[x, y, z]) in m.vertices.iter().enumerate().skip(2) {
            let r = hypot(x, y);
            let angle = TAU * ((z + 1.) / 2. - 0.1875) * pitch.signum();
            let (s, c) = sin_cos(angle);
            let expected = 1.5 / (1. - 0.25 * (x * c + y * s) / r);
            assert!((r - expected).abs() <= g.width);
            if (r - 2.).abs() < g.width {
                crest.push((z, id as u32));
            }
        }
        crest.sort_by(|a, b| a.0.total_cmp(&b.0));
        assert_eq!(crest.first().map(|p| p.0), Some(-1.));
        assert_eq!(crest.last().map(|p| p.0), Some(3.5));
        assert!(crest.len() > 2 * g.sectors as usize);
        for pair in crest.windows(2) {
            let &[(_, a), (_, b)] = pair else {
                return Err(Error::Defect);
            };
            assert_eq!(
                m.triangles
                    .iter()
                    .filter(|t| t.contains(&a) && t.contains(&b))
                    .count(),
                2
            );
        }
    }
    Ok(())
}

#[test]
fn partial_and_complete_turns_reuse_the_first_ray() -> Result<(), Error> {
    for h in [0.125, 1., 2., 2.25, 6.] {
        for phases in [&[0.][..], &[0.125, 0.25, 0.875][..]] {
            let g = Screw {
                ends: [0., h],
                sectors: 3,
                phases,
                ..GRID
            };
            let mesh = g.preview(&Rod(g), &mut Budget::unlimited(), &Stop::new())?;
            assert!(mesh.is_closed_preview());
            assert_eq!(mesh.triangles.len(), 2 * mesh.vertices.len() - 4);
        }
    }
    Ok(())
}

#[test]
fn exact_work_replays_and_short_budget_refuses() -> Result<(), Error> {
    let mut budget = Budget::unlimited();
    let stop = Stop::new();
    let m = GRID.preview(&Rod(GRID), &mut budget, &stop)?;
    let mut exact = Budget::new(budget.used());
    let again = GRID.preview(&Rod(GRID), &mut exact, &stop)?;
    assert_eq!(again.vertices, m.vertices);
    assert_eq!(again.triangles, m.triangles);
    assert_eq!(exact.remaining(), 0);
    let mut short = Budget::new(budget.used() - 1);
    assert!(matches!(
        GRID.preview(&Rod(GRID), &mut short, &stop),
        Err(Error::Limit)
    ));
    assert_eq!(short.used(), budget.used());
    Ok(())
}

#[test]
fn bad_grid_and_failed_brackets_never_publish_partial_output() {
    let run = |s: Screw<'_>| s.preview(&Rod(GRID), &mut Budget::unlimited(), &Stop::new());
    for g in [
        Screw { pitch: 0., ..GRID },
        Screw { sectors: 2, ..GRID },
        Screw {
            phases: &[],
            ..GRID
        },
        Screw {
            phases: &[0.2, 0.2],
            ..GRID
        },
        Screw {
            phases: &[0.2, f64::NAN],
            ..GRID
        },
        Screw {
            ends: [1., 1.],
            ..GRID
        },
        Screw {
            radii: [-1., 2.],
            ..GRID
        },
        Screw { width: 0., ..GRID },
    ] {
        assert!(matches!(run(g), Err(Error::Invalid)));
    }
    for radii in [[0., 1.], [2.5, 3.]] {
        assert!(matches!(run(Screw { radii, ..GRID }), Err(Error::Unknown)));
    }
    for g in [
        Screw {
            max_vertices: 35,
            ..GRID
        },
        Screw {
            pitch: f64::MIN_POSITIVE,
            ..GRID
        },
    ] {
        assert!(matches!(run(g), Err(Error::Limit)));
    }
}

#[test]
fn provider_errors_stop_and_nonfinite_samples_propagate() {
    struct Broken(Result<f64, Error>, bool);
    impl Field for Broken {
        fn sample(&self, _: Vec3) -> Result<f64, Error> {
            Err(Error::Defect)
        }
        fn sample_with(&self, _: Vec3, _: &mut Budget, stop: &Stop) -> Result<f64, Error> {
            if self.1 {
                stop.set();
            }
            self.0
        }
    }
    for (answer, cancel, error) in [
        (Ok(f64::NAN), false, Error::Invalid),
        (Ok(-1.), true, Error::Cancelled),
        (Err(Error::Unsupported), true, Error::Cancelled),
        (Err(Error::Missing), false, Error::Missing),
        (Err(Error::Defect), true, Error::Defect),
    ] {
        assert_eq!(
            GRID.preview(
                &Broken(answer, cancel),
                &mut Budget::unlimited(),
                &Stop::new()
            )
            .err(),
            Some(error)
        );
    }
}

#[test]
fn hollow_core_is_not_capped_as_a_solid() {
    struct Tube;
    impl Field for Tube {
        fn sample(&self, [x, y, _]: Vec3) -> Result<f64, Error> {
            Ok((hypot(x, y) - 1.).abs() - 0.75)
        }
        fn sample_with(&self, p: Vec3, budget: &mut Budget, stop: &Stop) -> Result<f64, Error> {
            charge(budget, stop, 1)?;
            self.sample(p)
        }
    }
    // The bracket by itself crosses the outer wall. The axis is outside.
    assert!(matches!(
        GRID.preview(&Tube, &mut Budget::unlimited(), &Stop::new()),
        Err(Error::Unknown)
    ));
}

// Subtracting the integer turns first leaves a positive residual for
// 3.1 and a negative one for 3.3, either of which can split the seam.
#[test]
fn top_station_rounds_onto_first_ray() -> Result<(), Error> {
    for (h, phases) in [(3.1, &[0.1]), (3.3, &[0.3])] {
        for pitch in [1., -1.] {
            let grid = Screw {
                ends: [0., h],
                pitch,
                phases,
                ..GRID
            };
            let mut budget = Budget::unlimited();
            let stop = Stop::new();
            assert_eq!(
                grid.events(h, &mut budget, &stop)?,
                [0., 1. - phases[0], 1.]
            );
            let mesh = grid.preview(&Rod(grid), &mut budget, &stop)?;
            assert!(mesh.is_closed_preview());
            let first = mesh.vertices.iter().filter(|&&[x, y, _]| x > 0. && y == 0.);
            assert_eq!(first.clone().count(), 5);
            assert_eq!(first.filter(|p| p[2] == h).count(), 1);
        }
    }
    Ok(())
}

#[test]
fn distinct_top_height_preserves_the_last_crossing() -> Result<(), Error> {
    let grid = Screw {
        ends: [-3.1, 0.],
        pitch: 1.,
        phases: &[0.1],
        ..GRID
    };
    let delta = 3.1_f64.fract() - 0.1;
    assert!(delta > 0.);
    let events = grid.events(3.1, &mut Budget::unlimited(), &Stop::new())?;
    assert_eq!(events, [0., delta, 0.9, 1.]);
    Ok(())
}

#[test]
fn adjacent_distinct_rows_still_refuse_when_heights_collapse() {
    for pitch in [1., -1.] {
        let grid = Screw {
            ends: [0., 3.1],
            pitch,
            phases: &const { [0.1, 0.1_f64.next_up()] },
            ..GRID
        };
        assert!(matches!(
            grid.preview(&Rod(grid), &mut Budget::unlimited(), &Stop::new()),
            Err(Error::Unknown)
        ));
    }
}

#[test]
fn metered_crossings_match_sorted_cap_events() -> Result<(), Error> {
    let phases = [
        0.,
        0.1,
        0.125,
        0.25,
        0.3,
        0.5,
        0.75,
        0.875,
        1.0_f64.next_down(),
    ];
    for h in [0.0625_f64, 1., 2.25, 3.1, 3.3, 4.9375] {
        for pitch in [1., -1.] {
            let grid = Screw {
                ends: [0., h],
                pitch,
                phases: &phases,
                ..GRID
            };
            let f = h.fract();
            let mut expected = vec![0., 1.];
            for p in phases {
                expected.push(1. - p);
                if h.floor() + p != h {
                    expected.push(if p <= f { f - p } else { 1. + f - p });
                }
            }
            expected.sort_unstable_by(f64::total_cmp);
            expected.dedup();
            let mut budget = Budget::unlimited();
            let stop = Stop::new();
            assert_eq!(grid.events(h, &mut budget, &stop)?, expected);
            assert!(budget.used() <= 3 * phases.len() as u64 + 1);
            let mut short = Budget::new(phases.len() as u64 + 1);
            assert_eq!(grid.events(h, &mut short, &stop), Err(Error::Limit));
            assert_eq!(short.used(), phases.len() as u64 + 2);
        }
    }
    Ok(())
}
