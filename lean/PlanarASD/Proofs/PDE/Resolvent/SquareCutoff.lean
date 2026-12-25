module

public import PlanarASD.Proofs.PDE.Resolvent.Basic
import PlanarASD.Proofs.PDE.Resolvent.Step
import PlanarASD.Proofs.PDE.Resolvent.Sobolev
import PlanarASD.Proofs.PDE.Resolvent.Equation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Cut-off functions between concentric squares

Tool for (12.11), proof of Lemma 12.3: smooth functions that are one on a square and zero
outside a larger one, with the gradient bounded by a constant over the distance. Also the area
of a square. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Resolvent

/-- Smooth, with values in `[0,1]` and gradient at most `M`. -/
structure IsCut (M : ℝ) (χ : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) χ
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1
  grad : ∀ x, ‖∇ χ x‖ ≤ M

theorem IsCut.mul {M N : ℝ} {χ ξ : Plane → ℝ} (h : IsCut M χ) (k : IsCut N ξ) :
    IsCut (M + N) (fun x => χ x * ξ x) where
  contDiff := h.contDiff.mul k.contDiff
  nonneg x := mul_nonneg (h.nonneg x) (k.nonneg x)
  le_one x := (mul_le_of_le_one_left (k.nonneg x) (h.le_one x)).trans (k.le_one x)
  grad x := by
    rw [gradient_mul k.contDiff h.contDiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (h.nonneg x), Real.norm_of_nonneg (k.nonneg x)]
    have h1 := mul_le_of_le_one_left (norm_nonneg (∇ ξ x)) (h.le_one x)
    have h2 := mul_le_of_le_one_left (norm_nonneg (∇ χ x)) (k.le_one x)
    linarith [h.grad x, k.grad x]

open Real (smoothTransition)

private theorem isCut_step {B : ℝ} (hB : ∀ s, |deriv smoothTransition s| ≤ B) (i : Fin 2)
    (s c : ℝ) : IsCut (B * |s|) (fun x : Plane => smoothTransition (s * x i + c)) where
  contDiff := by
    refine smoothTransition.contDiff.comp ((contDiff_const.mul ?_).add contDiff_const)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  nonneg x := smoothTransition.nonneg _
  le_one x := smoothTransition.le_one _
  grad x := by
    have h1 : HasFDerivAt (fun x : Plane => s * x i + c)
        (s • (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul s).add_const c
    have h2 := (hasDerivAt_step (s * x i + c)).comp_hasFDerivAt x h1
    rw [norm_gradient]
    change ‖fderiv ℝ (smoothTransition ∘ fun x : Plane => s * x i + c) x‖ ≤ _
    rw [h2.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h3 : ‖(EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact PiLp.norm_apply_le v i
    gcongr
    · exact (abs_nonneg _).trans (hB 0)
    · exact hB _
    · exact mul_le_of_le_one_right (abs_nonneg s) h3

/-- Cut-off functions between the squares of half sides `a < b`. The constant is absolute. -/
theorem exists_square_cutoff : ∃ K : ℝ, 0 < K ∧ ∀ (z : Plane) (a b : ℝ), 0 < a → a < b →
    ∃ χ : Plane → ℝ, IsCut (K / (b - a)) χ ∧ IsTest (openSquare z (2 * b)) χ ∧
      ∀ x ∈ openSquare z (2 * a), χ x = 1 := by
  obtain ⟨B, hB0, hB⟩ := exists_deriv_step_le
  refine ⟨8 * B, by positivity, fun z a b ha hab => ?_⟩
  set d := (b - a) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  -- one on `|x i - z i| ≤ a`, zero on `|x i - z i| ≥ a + d`
  let g (i : Fin 2) (x : Plane) : ℝ := smoothTransition (d⁻¹ * x i + (a + d - z i) / d) *
    smoothTransition (-d⁻¹ * x i + (a + d + z i) / d)
  have e1 (i : Fin 2) (x : Plane) : d⁻¹ * x i + (a + d - z i) / d = (a + d + (x i - z i)) / d := by
    field_simp; ring
  have e2 (i : Fin 2) (x : Plane) : -d⁻¹ * x i + (a + d + z i) / d =
      (a + d - (x i - z i)) / d := by
    field_simp; ring
  have g1 (i : Fin 2) (x : Plane) (h : |x i - z i| ≤ a) : g i x = 1 := by
    have := abs_le.1 h
    simp only [g]
    rw [e1, e2, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul]
    · rw [le_div_iff₀ hd0]; linarith
    · rw [le_div_iff₀ hd0]; linarith
  have g0 (i : Fin 2) (x : Plane) (h : a + d ≤ |x i - z i|) : g i x = 0 := by
    simp only [g]
    rw [e1, e2]
    rcases le_abs.1 h with h | h
    · rw [smoothTransition.zero_of_nonpos (x := (a + d - (x i - z i)) / d), mul_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
    · rw [smoothTransition.zero_of_nonpos (x := (a + d + (x i - z i)) / d), zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
  have hc (i : Fin 2) : IsCut (B * |d⁻¹| + B * |-d⁻¹|) (g i) :=
    (isCut_step hB i _ _).mul (isCut_step hB i _ _)
  have hχ := (hc 0).mul (hc 1)
  have hK : B * |d⁻¹| + B * |-d⁻¹| + (B * |d⁻¹| + B * |-d⁻¹|) = 8 * B / (b - a) := by
    have : b - a = 2 * d := by rw [hd]; ring
    rw [this, abs_neg, abs_of_pos (inv_pos.2 hd0)]
    field_simp; ring
  rw [hK] at hχ
  let S : Set Plane := {x | ∀ i, |x i - z i| ≤ a + d}
  have hS : IsClosed S := by
    have : S = ⋂ i, {x : Plane | |x i - z i| ≤ a + d} := by ext x; simp [S]
    rw [this]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs
  have hsub : S ⊆ openSquare z (2 * b) := fun x hx i => by
    have := hx i
    have h3 : a + d < b := by rw [hd]; linarith
    linarith
  have hsupp : tsupport (fun x => g 0 x * g 1 x) ⊆ S := by
    refine closure_minimal (fun x hx i => ?_) hS
    by_contra h
    refine hx ?_
    have h0 := g0 i x (not_le.1 h).le
    fin_cases i
    · change g 0 x = 0 at h0
      simp [h0]
    · change g 1 x = 0 at h0
      simp [h0]
  refine ⟨_, hχ, ⟨hχ.contDiff, ?_, hsupp.trans hsub⟩, fun x hx => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall z |2 * b|) fun x hx => ?_
    by_contra h
    exact hx (openSquare_subset_closedBall z _ (hsub (hsupp (subset_tsupport _ h))))
  · have h (i : Fin 2) : |x i - z i| ≤ a := by linarith [hx i]
    simp only [g1 0 x (h 0), g1 1 x (h 1), one_mul]

/-- The area of a square. -/
theorem volume_openSquare (z : Plane) (l : ℝ) :
    volume (openSquare z l) = ENNReal.ofReal l ^ 2 := by
  have h : openSquare z l = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun i => Set.Ioo (z i - l / 2) (z i + l / 2)) := by
    ext x
    simp only [openSquare, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo]
    refine forall_congr' fun i => ?_
    rw [abs_lt]
    change _ ↔ z i - l / 2 < x i ∧ x i < z i + l / 2
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  simp [sq]

end PlanarASD.Resolvent
