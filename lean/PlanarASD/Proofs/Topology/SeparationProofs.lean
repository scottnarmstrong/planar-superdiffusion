module

public import PlanarASD.Statements.Background.Topology.Separation
public import PlanarASD.Statements.Background.Topology.Families
import PlanarASD.Proofs.Topology.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The separation statements of the topological background

Proofs of `RegionSpaces.Stmt` (`u.pathcomp`, §6.2), `FrontierConnected.Stmt` (`u.boundary`, proof of
Lemma 8.3, proof of Lemma 10.2), `SeparatingComponent.Stmt` (`u.sep.one`, §10.2),
`SeparatingContinuum.Stmt` (`u.sep.two`, §10.2) and `ExteriorConnected.Stmt` (proof of Lemma 8.3).
-/

public section

open Set

namespace PlanarASD

private theorem convex_closedRect (a b : Plane) : Convex ℝ (closedRect a b) := by
  intro x hx y hy s t hs ht hst i
  have e : (s • x + t • y) i = s * x i + t * y i := by simp
  rw [e]
  constructor
  · calc a i = s * a i + t * a i := by rw [← add_mul, hst, one_mul]
      _ ≤ s * x i + t * y i := add_le_add (mul_le_mul_of_nonneg_left (hx i).1 hs)
        (mul_le_mul_of_nonneg_left (hy i).1 ht)
  · calc s * x i + t * y i ≤ s * b i + t * b i := add_le_add
          (mul_le_mul_of_nonneg_left (hx i).2 hs) (mul_le_mul_of_nonneg_left (hy i).2 ht)
      _ = b i := by rw [← add_mul, hst, one_mul]

private theorem locallyPathConnectedSpace_of_isRegion {B : Set Plane} (hB : IsRegion B) :
    LocallyPathConnectedSpace B := by
  rcases hB with ⟨a, b, -, rfl⟩ | ⟨z, r, -, rfl⟩ | ⟨z, r, R, hr, hrR, rfl⟩
  · exact (convex_closedRect a b).locallyPathConnectedSpace
  · exact (convex_closedBall z r).locallyPathConnectedSpace
  · have := locallyPathConnectedSpace_annulus hr hrR.le
    refine locallyPathConnectedSpace_of_retraction
      (X := {w : Plane | r ≤ ‖w‖ ∧ ‖w‖ ≤ R})
      (r := fun w => ⟨(w : Plane) + z, by
        change r ≤ dist ((w : Plane) + z) z ∧ dist ((w : Plane) + z) z ≤ R
        rw [dist_eq_norm, add_sub_cancel_right]; exact w.2⟩)
      (i := fun x => ⟨(x : Plane) - z, by
        change r ≤ ‖(x : Plane) - z‖ ∧ ‖(x : Plane) - z‖ ≤ R
        rw [← dist_eq_norm]; exact x.2⟩) ?_ ?_ ?_
    · exact (continuous_subtype_val.add continuous_const).subtype_mk _
    · exact (continuous_subtype_val.sub continuous_const).subtype_mk _
    · intro x
      exact Subtype.ext (sub_add_cancel (x : Plane) z)

/-- Step `u.pathcomp`, §6.2: closed rectangles, disks and annuli are locally path connected, and
closed rectangles are simply connected. -/
theorem RegionSpaces.proof : RegionSpaces.Stmt := by
  refine ⟨fun B hB => ?_, fun a b hab => ?_⟩
  · have := locallyPathConnectedSpace_of_isRegion hB
    refine ⟨this, fun O hO x y hy => ?_⟩
    have hx : x ∈ O := by
      by_contra h
      rw [connectedComponentIn_eq_empty h] at hy
      exact hy
    have hc : IsConnected (connectedComponentIn O x) := isConnected_connectedComponentIn_iff.2 hx
    exact (hO.connectedComponentIn.isConnected_iff_isPathConnected.1 hc).joinedIn x
      (mem_connectedComponentIn hx) y hy
  · exact simplyConnectedSpace_of_convex (convex_closedRect a b)
      ⟨a, fun i => ⟨le_rfl, hab i⟩⟩

/-- Step `u.boundary`: the boundary of a component of the complement of a closed connected set is
connected (proof of Lemma 8.3, proof of Lemma 10.2). -/
theorem FrontierConnected.proof : FrontierConnected.Stmt := by
  intro X _ _ _ _ C hC hCc y
  exact isPreconnected_frontier_component hC hCc y

/-- Step `u.sep.one`, §10.2: a component of a separating closed set separates. -/
theorem SeparatingComponent.proof : SeparatingComponent.Stmt := by
  intro X _ _ _ _ E hE x y hx hy hsep
  obtain ⟨z, hz, h⟩ := exists_component_separates hE hx hy (fun S hS hxS hyS =>
    hsep S (subset_univ S) hS ⟨x, hxS, rfl⟩ ⟨y, hyS, rfl⟩)
  refine ⟨z, hz, fun S _ hS hxS hyS => ?_⟩
  obtain ⟨x', hx', hxx⟩ := hxS
  obtain ⟨y', hy', hyy⟩ := hyS
  rw [mem_singleton_iff] at hxx hyy
  exact h S hS (hxx ▸ hx') (hyy ▸ hy')

/-- Step `u.sep.two`, §10.2: two components of a compact set are separated by a closed connected set
that does not meet it. -/
theorem SeparatingContinuum.proof : SeparatingContinuum.Stmt := by
  intro X _ _ _ E hE x hx y hy hxy
  obtain ⟨K, hK1, hK2, hK3, hK⟩ := exists_connected_separating_components hE hx hy hxy
  exact ⟨K, hK1, hK2, hK3, fun S _ hS h1 h2 => hK S hS h1 h2⟩

/-- The closed exterior of a disk is connected (proof of Lemma 8.3). -/
theorem ExteriorConnected.proof : ExteriorConnected.Stmt :=
  fun _ hr => isConnected_exterior hr

end PlanarASD
