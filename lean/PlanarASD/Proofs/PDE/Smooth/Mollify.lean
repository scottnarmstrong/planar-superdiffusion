module

public import PlanarASD.Statements.Background.PDE.Analysis
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Mollification of a Hölder function keeps the Hölder bound, gives a smooth function and is
uniformly close (proof of Proposition 9.2). -/

public section

open MeasureTheory Filter Topology
open scoped Convolution

namespace PlanarASD

/-- Mollification of a Hölder function (proof of Proposition 9.2). -/
theorem mollify_holder {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (_hβ' : β ≤ 1) {ψ : Plane → ℝ}
    (hψ : ∀ x y, |ψ x - ψ y| ≤ A * ‖x - y‖ ^ β) (φ : ContDiffBump (0 : Plane)) :
    let ψ' := convolution (φ.normed volume) ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume
    ContDiff ℝ (⊤ : ℕ∞) ψ' ∧ (∀ x y, |ψ' x - ψ' y| ≤ A * ‖x - y‖ ^ β) ∧
      ∀ x, |ψ' x - ψ x| ≤ A * φ.rOut ^ β := by
  intro ψ'
  have hc : Continuous ψ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun y : Plane => A * ‖y - x‖ ^ β) (𝓝 x) (𝓝 0) := by
      have : Continuous fun y : Plane => A * ‖y - x‖ ^ β :=
        continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
          fun _ => Or.inr hβ.le)
      simpa [Real.zero_rpow hβ.ne'] using this.tendsto x
    refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) h0
    rw [Real.dist_eq]
    exact hψ y x
  have hint : ∀ x, Integrable (fun t => φ.normed volume t * ψ (x - t)) volume := fun x =>
    (φ.continuous_normed.mul (hc.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport (φ.hasCompactSupport_normed.mul_right)
  have hval : ∀ x, ψ' x = ∫ t, φ.normed volume t * ψ (x - t) := fun x => by
    simp only [ψ', convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  refine ⟨?_, fun x y => ?_, fun x => ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hc.locallyIntegrable
  · rw [hval, hval, ← integral_sub (hint x) (hint y), ← Real.norm_eq_abs]
    calc ‖∫ t, φ.normed volume t * ψ (x - t) - φ.normed volume t * ψ (y - t)‖
        ≤ ∫ t, φ.normed volume t * (A * ‖x - y‖ ^ β) := by
          refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
            (Eventually.of_forall fun t => ?_)
          rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
          simpa using hψ (x - t) (y - t)
      _ = A * ‖x - y‖ ^ β := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hc.aestronglyMeasurable fun y hy => ?_
    rw [Real.dist_eq]
    refine (hψ y x).trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact Real.rpow_le_rpow (norm_nonneg _) hy.le hβ.le

/-- `MollifyHolder.Stmt`, from `mollify_holder`. -/
theorem MollifyHolder.proof : MollifyHolder.Stmt :=
  fun _ _ hA hβ hβ' _ hψ φ => mollify_holder hA hβ hβ' hψ φ

end PlanarASD
