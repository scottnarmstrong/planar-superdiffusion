module

public import PlanarASD.Statements.Background.Process.InteriorHolder
import PlanarASD.Proofs.PDE.Interior.Campanato
import PlanarASD.Proofs.PDE.Interior.OscillationStep
import PlanarASD.Proofs.PDE.Regularity.Modulus
import PlanarASD.Proofs.PDE.Resolvent.Skew
import PlanarASD.Proofs.PDE.Spaces.Facts

/-! # The interior Hölder estimate

Proof of `InteriorHolder.Stmt` (§12.1). The step of `OscillationStep` is iterated in the disks of
radius `δ^j r/2` around each point of `B_{r/2}(x)`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

open Resolvent Interior

/-- The interior Hölder estimate. -/
theorem InteriorHolder.proof : InteriorHolder.Stmt := by
  intro ν m hν
  obtain ⟨δ, C, hδ, hδ2, hC, step⟩ :=
    exists_oscillation_step InteriorModulus.proof hν (le_max_right m 0)
  have hδ1 : δ < 1 := by linarith
  have hlog : Real.log δ < 0 := Real.log_neg hδ hδ1
  have hlog' : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  set a := Real.log (3 / 4) / Real.log δ with ha
  have ha0 : 0 < a := div_pos_of_neg_of_neg hlog' hlog
  have hτa : (3 / 4 : ℝ) = δ ^ a := by
    rw [Real.rpow_def_of_pos hδ, ha, mul_div_cancel₀ _ hlog.ne, Real.exp_log (by norm_num)]
  refine ⟨a, ha0, ?_, fun r hr => ?_⟩
  · rw [ha, div_le_one_of_neg hlog]
    exact Real.log_le_log hδ (by linarith)
  set R := r / 2 with hR
  have hR0 : 0 < R := by positivity
  refine ⟨2 * (6 / (1 - 3 / 4) * (3 / 4)⁻¹ * R⁻¹ ^ a) * (1 + 4 * C * R ^ 2), by positivity, ?_⟩
  intro ψ g u p x K hψ hψm hg hgK hu heq hub
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hK : 0 ≤ K := (abs_nonneg _).trans (hgK x hx)
  have hBo : IsOpen (Metric.ball x r) := Metric.isOpen_ball
  -- the stream is bounded, and the constant `ψ x` can be subtracted
  have mψ : MemLp ψ ∞ (volume.restrict (Metric.ball x r)) := by
    refine memLp_top_of_bound (hψ.aestronglyMeasurable hBo.measurableSet) (m + |ψ x|) ?_
    refine ae_restrict_of_forall_mem hBo.measurableSet fun y hy => ?_
    calc ‖ψ y‖ = |(ψ y - ψ x) + ψ x| := by rw [Real.norm_eq_abs]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith [hψm y hy])
  have mψ0 : MemLp (fun y => ψ y - ψ x) ∞ (volume.restrict (Metric.ball x r)) := by
    refine memLp_top_of_bound (mψ.aestronglyMeasurable.sub aestronglyMeasurable_const) m ?_
    exact ae_restrict_of_forall_mem hBo.measurableSet fun y hy => hψm y hy
  have heq0 : ∀ φ, IsTest (Metric.ball x r) φ →
      ∫ y in Metric.ball x r, ⟪flux ν (fun y => ψ y - ψ x) p y, ∇ φ y⟫ =
        ∫ y in Metric.ball x r, g y * φ y := fun φ hφ => by
    rw [integral_flux_sub_const hu mψ _ hφ, heq φ hφ]
  set M := K * (1 + 4 * C * R ^ 2) with hM
  have hM0 : 0 ≤ M := by positivity
  have decay : ∀ y ∈ Metric.ball x R, ∀ j : ℕ, ∃ c : ℝ,
      ∀ᵐ z ∂volume.restrict (Metric.ball y (δ ^ j * R)), |u z - c| ≤ M * (3 / 4) ^ j := by
    intro y hy j
    have hsub (j : ℕ) : Metric.ball y (δ ^ j * R) ⊆ Metric.ball x r := by
      refine Metric.ball_subset_ball' ?_
      have h1 : δ ^ j * R ≤ R := mul_le_of_le_one_left hR0.le (pow_le_one₀ hδ.le hδ1.le)
      have h2 := Metric.mem_ball.1 hy
      linarith
    induction j with
    | zero =>
      refine ⟨0, ?_⟩
      filter_upwards [ae_mono (Measure.restrict_mono_set volume (hsub 0)) hub] with z hz
      rw [sub_zero, pow_zero, mul_one]
      exact hz.trans (le_mul_of_one_le_right hK (by
        linarith [show 0 ≤ 4 * C * R ^ 2 by positivity]))
    | succ j ih =>
      obtain ⟨c, hc⟩ := ih
      have hs := hsub j
      obtain ⟨c', hc'⟩ := step (fun y => ψ y - ψ x) g u p y (δ ^ j * R) K c _ (by positivity) hK
        (mψ0.mono_measure (Measure.restrict_mono_set volume hs))
        (fun z hz => (hψm z (hs hz)).trans (le_max_left _ _)) hg (fun z hz => hgK z (hs hz))
        (H1Restrict.proof _ _ Metric.isOpen_ball hs _ _ hu)
        (fun φ hφ => by
          have := eqn_restrict hs (lam := 0) (u := u) (f := g)
            (fun φ hφ => by simpa using heq0 φ hφ) hφ
          simpa using this) hc
      refine ⟨c', ?_⟩
      rw [pow_succ' δ j, mul_assoc δ]
      filter_upwards [hc'] with z hz
      refine hz.trans ?_
      have h1 : (δ ^ j) ^ 2 ≤ (3 / 4) ^ j := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) j
      have h2 : C * K * (δ ^ j * R) ^ 2 ≤ C * K * R ^ 2 * (3 / 4) ^ j := by
        rw [mul_pow, mul_comm ((δ ^ j) ^ 2), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 4 * (C * K * R ^ 2) * (3 / 4) ^ j ≤ M * (3 / 4) ^ j := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hM]; linarith
      rw [pow_succ (3 / 4 : ℝ) j]
      linarith
  obtain ⟨v, hv, hv'⟩ := exists_holder_version hδ hδ1 (by norm_num) (by norm_num) hR0 hM0 ha0 hτa
    decay
  refine ⟨v, hv, fun y hy y' hy' => (hv' y hy y' hy').trans (le_of_eq ?_)⟩
  rw [hM]; ring

end PlanarASD
