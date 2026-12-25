module

public import PlanarASD.Statements.Field.Stream
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Linarith

/-! # The functions of the independent shifts

For the proof of Proposition 6.2: products of a function of one coordinate, at the scale `w`, and
of a cutoff function that equals one on `B`. For `ShallowProbability` the bound by `w⁻²` of the norm
of `H²` suffices; the paper interpolates between `H¹` and `H²`. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD.Depth

private theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  have h : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun j => by
    exact_mod_cast le_top
  exact h 2

/-- The derivatives of `x ↦ χ ((x_k - s) / w)`. -/
private theorem norm_profile_le {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {j : ℕ} {K : ℝ}
    (hK : ∀ t, ‖iteratedFDeriv ℝ j χ t‖ ≤ K) (k : Fin 2) {w : ℝ} (hw : 0 < w) (s : ℝ) (x : Plane) :
    ‖iteratedFDeriv ℝ j (fun x : Plane => χ (w⁻¹ * (x k - s))) x‖ ≤ K * w⁻¹ ^ j := by
  let L : Plane →L[ℝ] ℝ := w⁻¹ • EuclideanSpace.proj k
  have hL : ‖L‖ ≤ w⁻¹ := by
    refine L.opNorm_le_bound (by positivity) fun y => ?_
    change ‖w⁻¹ * y k‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ w⁻¹)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y k) (by positivity)
  have heq : (fun x : Plane => χ (w⁻¹ * (x k - s))) = (fun t => χ (t - w⁻¹ * s)) ∘ L := by
    funext x
    change _ = χ (w⁻¹ * x k - w⁻¹ * s)
    rw [mul_sub]
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun t => χ (t - w⁻¹ * s) :=
    hχ.comp (contDiff_id.sub contDiff_const)
  rw [heq, L.iteratedFDeriv_comp_right hsm x (i := j) (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_sub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hK _) (pow_le_pow_left₀ (norm_nonneg _) hL j) (by positivity)
    ((norm_nonneg _).trans (hK 0))

private theorem exists_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 < K ∧ ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ K := by
  have h : ∀ j, ∃ K, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ K := fun j =>
    (hc.iteratedFDeriv j).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose K hK using h
  refine ⟨1 + |K 0| + |K 1| + |K 2|, by positivity, fun j hj x => (hK j x).trans ?_⟩
  have h0 := le_abs_self (K j)
  interval_cases j <;> linarith [abs_nonneg (K 0), abs_nonneg (K 1), abs_nonneg (K 2)]

/-- The functions of the proof of Proposition 6.2: there is a profile `χ` such that for all `w ≤ 1`
and `s` the function `κ w² χ ((x_k - s) / w)` on `B` has an extension with a norm in `H²` of at most
one. -/
theorem exists_bumps (hS : SobolevTools.Stmt) (R : ℝ) (hR : 0 < R) :
    ∃ (κ : ℝ) (χ : ℝ → ℝ), 0 < κ ∧ Continuous χ ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ χ 0 = 1 ∧
      (∀ t, χ t ≠ 0 → |t| < 1 / 2) ∧
      ∀ (k : Fin 2) (w s : ℝ), 0 < w → w ≤ 1 → ∃ F : C(Plane, ℝ), ContDiff ℝ (⊤ : ℕ∞) F ∧
        HasCompactSupport F ∧ (∀ z ∈ tsupport F, |z k - s| ≤ w / 4) ∧ sobolevSq 2 F ≤ 1 ∧
        ∀ x ∈ Metric.closedBall (0 : Plane) R, F x = κ * w ^ 2 * χ (w⁻¹ * (x k - s)) := by
  obtain ⟨C, hC⟩ := hS
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ζ : ContDiffBump (0 : Plane) := ⟨R, R + 1, hR, by linarith⟩
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contDiff
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := ζ.contDiff
  obtain ⟨K₁, hK₁, h1⟩ := exists_bound hχ χ.hasCompactSupport
  obtain ⟨K₂, hK₂, h2⟩ := exists_bound hζ ζ.hasCompactSupport
  set D : ℝ := 1 + (4 * K₁ * K₂) ^ 2 with hD
  set V : ℝ := volume.real (Metric.closedBall (0 : Plane) (R + 1)) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set A : ℝ := 1 + C * V * D with hA
  have hD0 : 0 < D := by positivity
  have hA1 : 1 ≤ A := by
    have : 0 ≤ C * V * D := by positivity
    linarith
  have hsupp : ∀ t, χ t ≠ 0 → |t| < 1 / 4 := fun t ht => by
    have : t ∈ Function.support χ := ht
    rw [χ.support_eq] at this
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at this
  refine ⟨A⁻¹, χ, by positivity, χ.continuous, fun t => ⟨χ.nonneg, χ.le_one⟩,
    χ.one_of_mem_closedBall (by simp [χ.rIn_pos.le]), fun t ht => (hsupp t ht).trans (by norm_num),
    ?_⟩
  intro k w s hw hw1
  set r : ℝ := A⁻¹ * w ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hprof : ContDiff ℝ (⊤ : ℕ∞) fun x : Plane => χ (w⁻¹ * (x k - s)) :=
    hχ.comp (contDiff_const.mul (((EuclideanSpace.proj k : Plane →L[ℝ] ℝ).contDiff).sub
      contDiff_const))
  let H : Plane → ℝ := fun x => χ (w⁻¹ * (x k - s)) * ζ x
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := hprof.mul hζ
  have hHc : HasCompactSupport H := ζ.hasCompactSupport.mul_left
  have hF : ContDiff ℝ (⊤ : ℕ∞) (r • H) := hH.const_smul r
  have hFc : HasCompactSupport (r • H) := hHc.smul_left (f := fun _ => r)
  have hw2 : 1 ≤ w⁻¹ := one_le_inv₀ hw |>.2 hw1
  have hbound : ∀ x, ‖iteratedFDeriv ℝ 2 H x‖ ≤ 4 * K₁ * K₂ * w⁻¹ ^ 2 := by
    intro x
    refine (norm_iteratedFDeriv_mul_le hprof hζ x (n := 2) two_le_smooth).trans ?_
    have h : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun x : Plane => χ (w⁻¹ * (x k - s))) x‖ *
        ‖iteratedFDeriv ℝ (2 - i) ζ x‖ ≤ K₁ * w⁻¹ ^ 2 * K₂ := fun i hi =>
      mul_le_mul ((norm_profile_le hχ (h1 i hi) k hw s x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw2 hi) hK₁.le)) (h2 _ (by lia) x)
        (norm_nonneg _) (by positivity)
    have e0 := h 0 (by norm_num)
    have e1 := h 1 (by norm_num)
    have e2 := h 2 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_assoc]
    norm_num [Nat.choose] at e0 e1 e2 ⊢
    linarith
  have hFsupp : tsupport (r • H) ⊆ Metric.closedBall 0 (R + 1) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have h0 : ζ x ≠ 0 := fun h => hx (by simp [H, h])
    have h3 : x ∈ Function.support ζ := h0
    rw [ζ.support_eq] at h3
    exact Metric.ball_subset_closedBall h3
  have hint : ∫⁻ x, (‖(r • H) x‖ₑ ^ 2 + ‖iteratedFDeriv ℝ 2 (r • H) x‖ₑ ^ 2) ≤
      ENNReal.ofReal (A⁻¹ ^ 2 * D * V) := by
    have hpt : ∀ x, ‖(r • H) x‖ₑ ^ 2 + ‖iteratedFDeriv ℝ 2 (r • H) x‖ₑ ^ 2 ≤
        (Metric.closedBall (0 : Plane) (R + 1)).indicator
          (fun _ => ENNReal.ofReal (A⁻¹ ^ 2 * D)) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : Plane) (R + 1)
      · rw [indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : ‖(r • H) x‖ ≤ A⁻¹ := by
          have h3 : |H x| ≤ 1 := by
            simp only [H, abs_mul, abs_of_nonneg χ.nonneg, abs_of_nonneg ζ.nonneg]
            exact (mul_le_of_le_one_left ζ.nonneg χ.le_one).trans ζ.le_one
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hr0.le]
          calc r * ‖H x‖ ≤ r * 1 := mul_le_mul_of_nonneg_left h3 hr0.le
            _ ≤ A⁻¹ := by
              rw [mul_one, hr]
              exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hw.le hw1)
        have e2 : ‖iteratedFDeriv ℝ 2 (r • H) x‖ ≤ A⁻¹ * (4 * K₁ * K₂) := by
          rw [iteratedFDeriv_const_smul_apply (hH.contDiffAt.of_le two_le_smooth),
            norm_smul, Real.norm_of_nonneg hr0.le]
          refine (mul_le_mul_of_nonneg_left (hbound x) hr0.le).trans_eq ?_
          rw [hr]
          field_simp
        have e3 := pow_le_pow_left₀ (norm_nonneg _) e1 2
        have e4 := pow_le_pow_left₀ (norm_nonneg _) e2 2
        rw [hD, mul_add, mul_one, ← mul_pow]
        exact add_le_add e3 e4
      · have hx' : x ∉ tsupport (r • H) := fun h => hx (hFsupp h)
        rw [image_eq_zero_of_notMem_tsupport hx', show iteratedFDeriv ℝ 2 (r • H) x = 0 from
          image_eq_zero_of_notMem_tsupport fun h => hx' (tsupport_iteratedFDeriv_subset 2 h)]
        simp
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
      ENNReal.ofReal_mul (p := A⁻¹ ^ 2 * D) (by positivity), hV,
      ofReal_measureReal (measure_closedBall_lt_top.ne)]
  refine ⟨⟨r • H, hF.continuous⟩, hF, hFc, fun z hz => ?_, ?_, fun x hx => ?_⟩
  · have hcl : IsClosed {z : Plane | |z k - s| ≤ w / 4} :=
      isClosed_le (by fun_prop) continuous_const
    refine closure_minimal (fun x hx => ?_) hcl hz
    have h0 : χ (w⁻¹ * (x k - s)) ≠ 0 := fun h => hx (by simp [H, h])
    have h3 := hsupp _ h0
    rw [abs_mul, abs_of_pos (inv_pos.2 hw), inv_mul_lt_iff₀ hw] at h3
    change |x k - s| ≤ w / 4
    linarith
  · have h3 := (hC (r • H) hF hFc).2.2.2 2 (by simp)
    refine (h3.trans (mul_le_mul_right hint _)).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
      ENNReal.ofReal_le_one]
    have h4 : C * V * D ≤ A ^ 2 := by nlinarith
    calc (C : ℝ) * (A⁻¹ ^ 2 * D * V) = C * V * D / A ^ 2 := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).2 h4
  · change r * (χ (w⁻¹ * (x k - s)) * ζ x) = _
    rw [ζ.one_of_mem_closedBall hx, mul_one]

end PlanarASD.Depth
