module

public import PlanarASD.Statements.Background.Gauss.Shift
import PlanarASD.Proofs.Gauss.Decay.Kernels
import PlanarASD.Proofs.Gauss.Decay.Sobolev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # The value at the centre of the second region

For `DecayOfCorrelations.Stmt`: step `u.centre`, proof of Lemma 4.6. The
sum of the coefficients of a combination of increments `ψ x - ψ y`, `x ∉ B_R(y)`, is bounded by
`C R ^ (-γ)` times its standard deviation. It is the inner product with a shift
of the noise, which is obtained from `SmoothShift` and `BumpSumNorm`. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD.Decay

/-- **Step `u.centre`**: a vector of the noise space, of norm at most `C R ^ (-γ)`, whose inner
product with every increment `ψ x - ψ y`, `x ∉ B_R(y)`, is one. -/
theorem exists_centre (hSS : SmoothShift.Stmt) (hBS : BumpSumNorm.Stmt) {φ : Plane → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) (b : ℝ)
    (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ ∈ Icc b (1 - b), ∀ gx : Plane → NoiseSpace μ,
      (∀ x, gx x =ᵐ[noiseMeasure μ] streamKernel γ φ x) → ∀ (y : Plane) (R : ℝ), 0 < R →
      ∃ w : NoiseSpace μ, ‖w‖ ^ 2 ≤ C * R ^ (-(2 * γ)) ∧
        ∀ x, R ≤ ‖x - y‖ → ⟪w, gx x - gx y⟫ = 1 := by
  obtain ⟨CSS, hCSS⟩ := hSS φ μ hφ hμ b hb
  obtain ⟨CBS, hCBS⟩ := hBS b hb
  obtain ⟨K, hK, hsob⟩ := exists_sobolevSq_two_le
  let η : ContDiffBump (0 : Plane) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hηs : ContDiff ℝ (⊤ : ℕ∞) (η : Plane → ℝ) := η.contDiff
  have hηt : tsupport (η : Plane → ℝ) = Metric.closedBall 0 1 := η.tsupport_eq
  have hbounds : ∀ i : ℕ, ∃ B : ℝ, ∀ v, ‖iteratedFDeriv ℝ i (η : Plane → ℝ) v‖ ≤ B := fun i =>
    (η.hasCompactSupport.iteratedFDeriv i).exists_bound_of_continuous
      (hηs.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  choose Bi hBi using hbounds
  set B : ℝ := |Bi 0| + |Bi 1| + |Bi 2| with hB
  have hB0 : 0 ≤ B := by positivity
  have hηb : ∀ i ≤ 2, ∀ v, ‖iteratedFDeriv ℝ i (η : Plane → ℝ) v‖ ≤ B := by
    intro i hi v
    refine (hBi i v).trans ((le_abs_self _).trans ?_)
    have h0 := abs_nonneg (Bi 0)
    have h1 := abs_nonneg (Bi 1)
    have h2 := abs_nonneg (Bi 2)
    interval_cases i <;> linarith
  set M : ℝ := Real.sqrt K * B + 1 with hM
  have hM0 : 0 < M := by positivity
  set F : Plane → ℝ := fun v => M⁻¹ * η v with hF
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_const.mul hηs
  have hFc : HasCompactSupport F := η.hasCompactSupport.mul_left
  have hFt : tsupport F ⊆ Metric.closedBall 0 2 :=
    (tsupport_mul_subset_right (f := fun _ => M⁻¹)).trans
      (hηt.subset.trans (Metric.closedBall_subset_closedBall one_le_two))
  have hFb : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ B / M := by
    intro j hj x
    have h : iteratedFDeriv ℝ j F x = M⁻¹ • iteratedFDeriv ℝ j (η : Plane → ℝ) x :=
      iteratedFDeriv_const_smul_apply' (i := j) (a := M⁻¹)
        (hηs.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [h, norm_smul, norm_inv, Real.norm_of_nonneg hM0.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hηb j hj x) hM0.le
  have hF2 : sobolevSq 2 F ≤ 1 := by
    refine (hsob F hFs 0 hFt (B / M) (by positivity) hFb).trans
      (ENNReal.ofReal_le_one.mpr ?_)
    have h1 : Real.sqrt K * (B / M) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hM0, hM]
      linarith
    have h2 := pow_le_one₀ (n := 2) (by positivity) h1
    rwa [mul_pow, Real.sq_sqrt hK.le] at h2
  refine ⟨CSS * (CBS * M ^ 2), by positivity, fun γ hγ gx hgx y R hR => ?_⟩
  set H : Plane → ℝ := fun z => η (R⁻¹ • (z - y)) with hH
  have hHs : ContDiff ℝ (⊤ : ℕ∞) H :=
    hηs.comp ((contDiff_id.sub contDiff_const).const_smul R⁻¹)
  have hHc : HasCompactSupport H := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y R) fun z hz => ?_
    have h1 : R⁻¹ • (z - y) ∈ tsupport (η : Plane → ℝ) := subset_tsupport _ hz
    rw [hηt, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_le_iff₀ hR, mul_one] at h1
    rwa [Metric.mem_closedBall, dist_eq_norm]
  have hHn : homSobolevSq (1 + γ) H ≤ CBS * ENNReal.ofReal ((M * R ^ (-γ)) ^ 2) := by
    have h := hCBS γ hγ 1 1 (fun _ => M * R ^ (-γ)) (fun _ => R) (fun _ => y) (fun _ => F)
      (fun _ => hR) (fun _ => hFs) (fun _ => hFc) (fun _ => hF2)
      (fun z => le_trans (Set.ncard_le_ncard (Set.subset_univ _)) (by simp))
    have e : (fun z => ∑ _j : Fin 1, M * R ^ (-γ) * R ^ γ * F (R⁻¹ • (z - y))) = H := by
      funext z
      have : R ^ (-γ) * R ^ γ = 1 := by
        rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
      rw [Fin.sum_univ_one, hF, hH]
      calc M * R ^ (-γ) * R ^ γ * (M⁻¹ * η (R⁻¹ • (z - y)))
          = (M * M⁻¹) * (R ^ (-γ) * R ^ γ) * η (R⁻¹ • (z - y)) := by ring
        _ = η (R⁻¹ • (z - y)) := by rw [this, mul_inv_cancel₀ hM0.ne', one_mul, one_mul]
    rw [e] at h
    simpa using h
  obtain ⟨h, hhn, hhH⟩ := (hCSS γ hγ H hHs hHc).1
  have hin : ∀ x, ⟪gx x, h⟫ = H x - H 0 := by
    intro x
    rw [inner_eq_integral, ← hhH x]
    refine integral_congr_ae ?_
    filter_upwards [hgx x] with q hq
    rw [hq]
  refine ⟨-h, ?_, fun x hx => ?_⟩
  · have h1 : ‖h‖ₑ ^ 2 ≤ CSS * (CBS * ENNReal.ofReal ((M * R ^ (-γ)) ^ 2)) :=
      hhn.trans (mul_le_mul_right hHn _)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg h), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_coe_nnreal (p := CBS), ← ENNReal.ofReal_mul CBS.coe_nonneg,
      ← ENNReal.ofReal_mul CSS.coe_nonneg] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have h3 : (R ^ (-γ)) ^ 2 = R ^ (-(2 * γ)) := by
      rw [← Real.rpow_mul_natCast hR.le]
      congr 1
      push_cast
      ring
    rw [norm_neg]
    refine h2.trans (le_of_eq ?_)
    rw [mul_pow, h3]
    ring
  · have hHx : H x = 0 := by
      refine η.zero_of_le_dist ?_
      change 1 ≤ dist (R⁻¹ • (x - y)) 0
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, le_inv_mul_iff₀ hR,
        mul_one]
      exact hx
    have hHy : H y = 1 := by
      simp only [hH, sub_self, smul_zero]
      exact η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
    rw [inner_neg_left, real_inner_comm, inner_sub_left, hin, hin, hHx, hHy]
    ring

end PlanarASD.Decay
