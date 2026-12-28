// Written for solidcorex.
//! Fit each shared vertex against all its active constraints.
//! Connectivity and uncertainty are fixed before this optional step.
use super::{Build, Error, Mesh, MeshError, Vec3, mid, norm, sub};
use crate::embedding::Contact;

fn dot([x, y, z]: Vec3, [a, b, c]: Vec3) -> f64 {
    x * a + y * b + z * c
}
fn cross([x, y, z]: Vec3, [a, b, c]: Vec3) -> Vec3 {
    [y * c - z * b, z * a - x * c, x * b - y * a]
}
fn add(p: Vec3, q: Vec3, k: f64) -> Vec3 {
    let [x, y, z] = q;
    [p[0] + k * x, p[1] + k * y, p[2] + k * z]
}

fn at(points: &[Vec3], id: u32) -> Result<Vec3, MeshError> {
    points
        .get(id as usize)
        .copied()
        .ok_or(MeshError::InvalidInput)
}

// Compare oriented areas using the original polygon as a reference.
fn aligned(
    original: &[Vec3],
    current: &[Vec3],
    p: Vec3,
    target: Vec3,
    [a, b]: [u32; 2],
) -> Result<bool, MeshError> {
    let before = cross(sub(at(original, a)?, p), sub(at(original, b)?, p));
    let after = cross(sub(at(current, a)?, target), sub(at(current, b)?, target));
    let area2 = dot(before, before);
    let alignment = dot(before, after);
    Ok(area2.is_normal() && alignment.is_finite() && alignment >= 0.02 * area2)
}

impl Build<'_, '_> {
    // Solve the linearized constraints in the orthogonal complement of
    // earlier rows. A small pivot gives an unreliable seam direction.
    fn project(
        &mut self,
        start: Vec3,
        mut p: Vec3,
        mask: u64,
        radius: f64,
    ) -> Result<Option<Vec3>, MeshError> {
        // Nearly tangent supports can take more Newton steps to agree.
        // Keep the same conditioning, residual-step and travel guards.
        let iterations = if mask.count_ones() > 1 { 8 } else { 4 };
        for _ in 0..iterations {
            let mut basis = [[0.; 3]; 3];
            let mut delta = [0.; 3];
            let mut bits = mask;
            for row in 0..mask.count_ones() as usize {
                self.work.step()?;
                let i = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let &f = self.fields.get(i).ok_or(MeshError::InvalidInput)?;
                let g = match self.work.gradient(f, p) {
                    Ok(g) if g.iter().all(|x| x.is_finite()) => g,
                    Ok(_) => return Err(MeshError::InvalidInput),
                    Err(Error::Unsupported | Error::Unknown) => return Ok(None),
                    Err(e) => return Err(MeshError::Field(e)),
                };
                let value = self.work.sample(f, p).map_err(MeshError::Field)?;
                if !value.is_finite() {
                    return Err(MeshError::InvalidInput);
                }
                let mut v = g;
                for &normal in basis.iter().take(row) {
                    v = add(v, normal, -dot(v, normal));
                }
                let len = norm(v);
                if !len.is_normal() || len <= norm(g) * 0.015 {
                    return Ok(None);
                }
                let dir = v.map(|x| x / len);
                *basis.get_mut(row).ok_or(MeshError::InvalidInput)? = dir;
                delta = add(delta, dir, (-value - dot(g, delta)) / len);
            }
            p = add(p, delta, 1.);
            if !p.iter().all(|x| x.is_finite()) || norm(sub(p, start)) > radius {
                return Ok(None);
            }
            if norm(delta) <= radius * 1.0e-9 {
                return Ok(Some(p));
            }
        }
        Ok(None)
    }

    fn fit_vertex(
        &mut self,
        original: &[Vec3],
        masks: &[u64],
        i: usize,
        fan: &[[u32; 2]],
        radius: f64,
    ) -> Result<(), MeshError> {
        let &mask = masks.get(i).ok_or(MeshError::InvalidInput)?;
        if !(1..=3).contains(&mask.count_ones()) {
            return Ok(());
        }
        let &p = original.get(i).ok_or(MeshError::InvalidInput)?;
        let &current = self.mesh.vertices.get(i).ok_or(MeshError::InvalidInput)?;
        // Slide along a patch or crease only when its neighbours carry
        // every defining constraint. Each fan neighbour occurs once as a.
        let mut offset = [0.; 3];
        let mut count = 0u32;
        for &[a, _] in fan {
            self.work.step()?;
            let &other = masks.get(a as usize).ok_or(MeshError::InvalidInput)?;
            if other & mask == mask {
                offset = add(offset, sub(at(&self.mesh.vertices, a)?, current), 1.);
                count += 1;
            }
        }
        let start = if count >= 2 && mask.count_ones() < 3 {
            add(current, offset, 0.55 / f64::from(count))
        } else {
            p
        };
        // A slide can leave the useful part of a short intersection.
        // Also try projecting the unredistributed seam vertex.
        let retry = (mask.count_ones() >= 2 && start != current).then_some(current);
        'candidate: for start in std::iter::once(start).chain(retry) {
            let Some(target) = self.project(p, start, mask, radius)? else {
                continue;
            };
            if target == current
                || target
                    .iter()
                    .zip(self.domain.min)
                    .zip(self.domain.max)
                    .any(|((&x, lo), hi)| x <= lo || x >= hi)
            {
                continue;
            }
            // Test against the original normals, using already accepted
            // positions for earlier neighbours. The last move on a triangle
            // therefore checks its final shape.
            for &[a, b] in fan {
                self.work.step()?;
                if !aligned(original, &self.mesh.vertices, p, target, [a, b])? {
                    continue 'candidate;
                }
            }
            *self
                .mesh
                .vertices
                .get_mut(i)
                .ok_or(MeshError::InvalidInput)? = target;
            break;
        }
        Ok(())
    }

    pub(super) fn fit_vertices(&mut self, diagonal: f64) -> Result<(), MeshError> {
        let mut masks = vec![0u64; self.mesh.vertices.len()];
        let mut seams = Vec::new();
        for (key, &id) in &self.index {
            self.work.step()?;
            *masks.get_mut(id as usize).ok_or(MeshError::InvalidInput)? = key.zeros;
            if key.zeros.count_ones() > 1 {
                seams.push(id);
            }
        }
        let mut fans = vec![Vec::new(); masks.len()];
        for &[a, b, c] in &self.mesh.triangles {
            self.work.step()?;
            for [x, y, z] in [[a, b, c], [b, c, a], [c, a, b]] {
                fans.get_mut(x as usize)
                    .ok_or(MeshError::InvalidInput)?
                    .push([y, z]);
            }
        }
        let original = self.mesh.vertices.clone();
        for _ in 0..3 {
            for (i, fan) in fans.iter().enumerate() {
                self.work.step()?;
                self.fit_vertex(&original, &masks, i, fan, diagonal * 0.45)?;
            }
        }

        if !seams.is_empty() {
            self.guard_seams(&original, &masks, &fans, seams)?;
        }
        Ok(())
    }

    // On a sharp crease two individually well oriented faces can cross
    // beyond their shared vertex. Check these fans after all fitting.
    fn guard_seams(
        &mut self,
        original: &[Vec3],
        masks: &[u64],
        fans: &[Vec<[u32; 2]>],
        mut pending: Vec<u32>,
    ) -> Result<(), MeshError> {
        let seam = |id: u32| -> Result<bool, MeshError> {
            Ok(masks
                .get(id as usize)
                .ok_or(MeshError::InvalidInput)?
                .count_ones()
                > 1)
        };
        // Reuse the exact indexed contact test with a local triangle list.
        // Move the vertex storage once, retaining the original vertex IDs.
        let mut local = Mesh {
            vertices: std::mem::take(&mut self.mesh.vertices),
            ..Mesh::default()
        };
        let mut backed = vec![false; original.len()];
        while let Some(i) = pending.pop() {
            self.work.step()?;
            let fan = fans.get(i as usize).ok_or(MeshError::InvalidInput)?;
            let mut affected = Vec::new();
            if *backed.get(i as usize).ok_or(MeshError::InvalidInput)? {
                // A rollback can invert another face sharing this vertex.
                for &[a, b] in fan {
                    self.work.step()?;
                    if !aligned(
                        original,
                        &local.vertices,
                        at(original, i)?,
                        at(&local.vertices, i)?,
                        [a, b],
                    )? {
                        affected.extend([i, a, b]);
                    }
                }
            }
            if affected.is_empty() && seam(i)? {
                local.triangles.clear();
                for &[a, b] in fan {
                    self.work.step()?;
                    local.triangles.push([i, a, b]);
                }
                if let Contact::Found(a, b) = local.contacts(usize::MAX, &mut self.work)? {
                    for j in [a, b] {
                        affected.extend(*local.triangles.get(j).ok_or(MeshError::InvalidInput)?);
                    }
                }
            }
            if affected.is_empty() {
                continue;
            }
            // Prefer to keep the intersection itself on both surfaces.
            // Retreat its patch neighbours first. Each vertex can bisect
            // its displacement once, then only revert to the original.
            affected.sort_unstable();
            affected.dedup();
            for retreat_seams in [false, true] {
                let mut changed = false;
                for &id in &affected {
                    self.work.step()?;
                    if seam(id)? != retreat_seams {
                        continue;
                    }
                    let v = id as usize;
                    let point = local.vertices.get_mut(v).ok_or(MeshError::InvalidInput)?;
                    let p = at(original, id)?;
                    if *point == p {
                        continue;
                    }
                    let flag = backed.get_mut(v).ok_or(MeshError::InvalidInput)?;
                    *point = if *flag { p } else { mid(*point, p) };
                    *flag = true;
                    changed = true;
                    if id != i {
                        pending.push(id);
                    }
                    for &[other, _] in fans.get(v).ok_or(MeshError::InvalidInput)? {
                        self.work.step()?;
                        if other != i && seam(other)? {
                            pending.push(other);
                        }
                    }
                }
                if changed {
                    pending.push(i);
                    break;
                }
            }
        }
        self.mesh.vertices = local.vertices;
        Ok(())
    }
}
