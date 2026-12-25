module

public import PlanarASD.Proofs.PDE.Spaces.Test

/-! The rotation `J` as a continuous linear map and its elementary identities, §1.1. -/

public section

open MeasureTheory
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarASD

namespace Spaces

theorem rot_apply_zero (a : Plane) : rot a 0 = -a 1 := by simp [rot]

theorem rot_apply_one (a : Plane) : rot a 1 = a 0 := by simp [rot]

theorem inner_rot (a b : Plane) : ⟪rot a, b⟫ = a 0 * b 1 - a 1 * b 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, rot_apply_zero, rot_apply_one]
  ring

/-- `J ξ · ξ = 0`. -/
theorem inner_rot_self (a : Plane) : ⟪rot a, a⟫ = 0 := by
  rw [inner_rot]; ring

theorem inner_rot_comm (a b : Plane) : ⟪rot a, b⟫ = -⟪rot b, a⟫ := by
  rw [inner_rot, inner_rot]; ring

theorem norm_rot (a : Plane) : ‖rot a‖ = ‖a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [rot_apply_zero, rot_apply_one, Fin.sum_univ_two, add_comm]

/-- `J` as a continuous linear map. -/
noncomputable def rotL : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := rot
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp [rot_apply_zero, rot_apply_one]; ring
      map_smul' := fun c a => by
        ext i; fin_cases i <;> simp [rot_apply_zero, rot_apply_one] }

theorem rotL_apply (a : Plane) : rotL a = rot a := (rfl)

theorem rot_add (a b : Plane) : rot (a + b) = rot a + rot b := by
  simp only [← rotL_apply, map_add]

theorem rot_sub (a b : Plane) : rot (a - b) = rot a - rot b := by
  simp only [← rotL_apply, map_sub]

theorem rot_smul (c : ℝ) (a : Plane) : rot (c • a) = c • rot a := by
  simp only [← rotL_apply, map_smul]

theorem rot_zero : rot 0 = 0 := by
  rw [← rotL_apply, map_zero]

theorem continuous_rot : Continuous rot := by
  have h : rot = rotL := funext fun a => (rotL_apply a).symm
  rw [h]
  exact rotL.continuous

theorem memLp_rot {κ : Measure Plane} {q : ℝ≥0∞} {p : Plane → Plane} (hp : MemLp p q κ) :
    MemLp (fun x => rot (p x)) q κ :=
  hp.of_le (continuous_rot.comp_aestronglyMeasurable hp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => (norm_rot _).le)

end Spaces

end PlanarASD
