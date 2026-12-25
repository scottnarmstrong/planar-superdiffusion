module

public import PlanarASD.Proofs.PDE.Spaces.Affine
import PlanarASD.Bridge.Poincare

/-! The Poincaré inequalities on every square, for `H¹₀` and for the difference to the mean, with
one absolute constant (used in §5.1 and in the proofs of Lemmas 5.7 and 13.3). -/

public section

open MeasureTheory Filter Set

namespace PlanarASD

open Spaces

/-- The Poincaré inequalities on a square. -/
theorem exists_poincare : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l →
    ∀ (u : Plane → ℝ) (p : Plane → Plane),
    (IsH10 (openSquare z l) u p →
      ∫ x in openSquare z l, u x ^ 2 ≤ C * l ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2) ∧
    (IsH1 (openSquare z l) u p →
      ∫ x in openSquare z l, (u x - ⨍ y in openSquare z l, u y) ^ 2 ≤
        C * l ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2) := by
  obtain ⟨C, hC, H⟩ := Bridge.exists_poincare_unit
  refine ⟨C, hC, fun z l hl u p => ?_⟩
  have hpre := preimage_openSquare z hl
  have hc : (0 : ℝ) < (l ^ 2)⁻¹ := by positivity
  have hI : ∀ f : Plane → ℝ, ∫ y in openSquare 0 1, f (z + l • y) =
      (l ^ 2)⁻¹ * ∫ x in openSquare z l, f x := fun f => by
    rw [← hpre]
    exact setIntegral_affine z hl.ne' _ f
  have hgrad : ∫ y in openSquare 0 1, ‖l • p (z + l • y)‖ ^ 2 =
      (l ^ 2)⁻¹ * (l ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2) := by
    rw [← integral_const_mul (l ^ 2), ← hI]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have scale : ∀ A : ℝ, (l ^ 2)⁻¹ * A ≤
      C * ((l ^ 2)⁻¹ * (l ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2)) →
      A ≤ C * l ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2 := fun A h => by
    refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) hc
    ring
  constructor
  · intro h
    have h' := h.comp_affine z hl.ne'
    rw [hpre] at h'
    have key := (H _ _).1 h'
    rw [hI fun x => u x ^ 2, hgrad] at key
    exact scale _ key
  · intro h
    have h' := h.comp_affine z hl.ne'
    rw [hpre] at h'
    have key := (H _ _).2 h'
    have havg : ⨍ y in openSquare 0 1, u (z + l • y) = ⨍ x in openSquare z l, u x := by
      have hfin := isFiniteMeasure_openSquare z l
      have hfin' := isFiniteMeasure_openSquare 0 1
      have hvol : (volume.restrict (openSquare 0 1)).real univ =
          (l ^ 2)⁻¹ * (volume.restrict (openSquare z l)).real univ := by
        have := hI fun _ => 1
        simpa only [integral_const, smul_eq_mul, mul_one] using this
      rw [average_eq, average_eq, hI u, hvol, smul_eq_mul, smul_eq_mul, mul_inv]
      have h0 : (l ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [havg, hI fun x => (u x - ⨍ y in openSquare z l, u y) ^ 2, hgrad] at key
    exact scale _ key

end PlanarASD
