module

public import PlanarASD.Statements.Section3.Barrier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Proposition 3.3 from its four parts. -/

public section

open MeasureTheory Set

namespace PlanarASD

/-- There is a function `η` as in §8.2. -/
theorem exists_isMollifier : ∃ η : Plane → ℝ, IsMollifier η := by
  let g : Plane → ℝ := fun x => Real.smoothTransition (1 - 4 * ‖x‖ ^ 2)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))
  have hg0 : ∀ x, 0 ≤ g x := fun x => Real.smoothTransition.nonneg _
  have hsupp : tsupport g ⊆ Metric.closedBall 0 (1 / 2) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h
    push Not at h
    exact hx (Real.smoothTransition.zero_of_nonpos (by nlinarith))
  have hc : HasCompactSupport g :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g) hsupp
  have hI : 0 < ∫ x, g x :=
    hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hg0 (x := 0)
      (by simp [g, Real.smoothTransition.one_of_one_le])
  refine ⟨fun x => (∫ x, g x)⁻¹ * g x, contDiff_const.mul hg, ?_, fun x => ?_, fun x y h => ?_, ?_⟩
  · refine (closure_mono fun x hx => ?_).trans
      (hsupp.trans (Metric.closedBall_subset_ball (by norm_num)))
    exact right_ne_zero_of_mul hx
  · exact mul_nonneg (inv_nonneg.2 hI.le) (hg0 x)
  · simp only [g, h]
  · rw [integral_const_mul, inv_mul_cancel₀ hI.ne']

/-- **Proposition 3.3** from its parts. -/
theorem Barrier.proof_of (h1 : BarrierValues.Stmt) (h2 : BarrierPlace.Stmt) (h3 : BarrierCost.Stmt)
    (h4 : BarrierLocal.Stmt) : Barrier.Stmt := by
  obtain ⟨η, hη⟩ := exists_isMollifier
  intro φ μ _ hφ hμ γ hγ α hα
  refine ⟨trialV η, trialQ η, fun r hr hr' f hf => ?_, h3 φ μ hφ hμ γ hγ α hα η hη,
    h4 φ μ hφ hμ γ hγ α hα η hη⟩
  have hr0 : 0 < r := by obtain ⟨n, rfl⟩ := hr; positivity
  exact ⟨h1 η hη r hr0 hr' f hf, h2 η hη r hr0 hr' f hf⟩

end PlanarASD
