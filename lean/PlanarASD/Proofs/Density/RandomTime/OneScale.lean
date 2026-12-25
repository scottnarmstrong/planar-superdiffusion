module

public import PlanarASD.Statements.Density.SmallBalls
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.RandomTime.Slow
import PlanarASD.Proofs.Density.RandomTime.Times
import PlanarASD.Proofs.Main.StartingPoints

/-! # Small balls at one scale

The deterministic part of the proof of Proposition 12.10(ii): the bound of Nash at the scales below
`ν^{1/γ}`, and (12.34) with the inequality of Hölder at the others. The exponent `k` of the paper is
replaced by `q ≥ 32/γ`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD.RandomTime

theorem volume_ball_plane (y : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball y r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr, mul_comm,
    ENNReal.ofReal_mul Real.pi_pos.le]

theorem volume_closedBall_plane (y : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall y r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_plane y hr]

/-- The scales below `ν^{1/γ}`, proof of Proposition 12.10. -/
theorem exists_nash_ball : ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ ν ∈ Ioc (0 : ℝ) 1,
    ∀ b ∈ Ioc (0 : ℝ) 1, b ≤ ν ^ (1 / γ) → ∀ (ψ : Plane → ℝ) (P : Kernel Plane Path),
      IsSublinear ψ → IsDiffusion ν ψ P → ∀ t : ℝ≥0, 1 / 9 ≤ t → ∀ y : Plane,
        P 0 {X | ‖X t - y‖ ≤ b} ≤ ENNReal.ofReal (C * b ^ (γ / 2)) := by
  obtain ⟨C, hC, h⟩ := DiffusionDensity.proof
  refine ⟨9 * C * Real.pi, by positivity, fun γ hγ ν hν b hb hbν ψ P hψ hP t ht y => ?_⟩
  obtain ⟨p, hp, hbd⟩ := h ν ψ P hν.1 hψ hP
  have hb0 := hb.1
  have hν0 := hν.1
  have ht' : (1 / 9 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hS : MeasurableSet (Metric.closedBall y b) := measurableSet_closedBall
  have e1 : P 0 {X | ‖X t - y‖ ≤ b} = ∫⁻ v in Metric.closedBall y b, ENNReal.ofReal (p t 0 v) := by
    have h1 : P 0 {X | ‖X t - y‖ ≤ b} = (P 0).map (fun X => X t) (Metric.closedBall y b) := by
      rw [Measure.map_apply (ContinuousMap.measurable_eval t) hS]
      congr 1
    rw [h1, hp.law t (NNReal.coe_pos.1 ht0) 0, withDensity_apply _ hS]
  rw [e1]
  calc _ ≤ ∫⁻ _ in Metric.closedBall y b, ENNReal.ofReal (C / (ν * t)) :=
        lintegral_mono fun v => ENNReal.ofReal_le_ofReal ((hbd t ht0).1 0 v)
    _ = ENNReal.ofReal (C / (ν * t) * (Real.pi * b ^ 2)) := by
        rw [setLIntegral_const, volume_closedBall_plane y hb0.le,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : b ^ γ ≤ ν := by
          have := Real.rpow_le_rpow hb0.le hbν hγ.1.le
          rwa [← Real.rpow_mul hν0.le, one_div_mul_cancel hγ.1.ne', Real.rpow_one] at this
        have h3 : C / (ν * t) ≤ 9 * C * (b ^ γ)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : C * b ^ γ ≤ C * ν := by gcongr
          have h5 : C * ν * 1 ≤ C * ν * (9 * t) := by gcongr; linarith
          linarith
        have h6 : (b ^ γ)⁻¹ * b ^ 2 ≤ b ^ (γ / 2) := by
          rw [← Real.rpow_neg hb0.le, ← Real.rpow_two, ← Real.rpow_add hb0]
          exact Real.rpow_le_rpow_of_exponent_ge hb0 hb.2 (by linarith [hγ.2])
        calc C / (ν * t) * (Real.pi * b ^ 2) ≤ 9 * C * (b ^ γ)⁻¹ * (Real.pi * b ^ 2) := by gcongr
          _ = 9 * C * Real.pi * ((b ^ γ)⁻¹ * b ^ 2) := by ring
          _ ≤ _ := by gcongr

/-- The integral over a disk by the inequality of Hölder. -/
theorem setLIntegral_ball_le {h : Plane → ℝ≥0∞} (hh : Measurable h) {q : ℝ} (hq : 1 < q)
    (y : Plane) {r : ℝ} (hr : 0 ≤ r) {S : Set Plane} (hS : Metric.ball y r ⊆ S) :
    ∫⁻ v in Metric.ball y r, h v ≤
      ENNReal.ofReal ((Real.pi * r ^ 2) ^ (1 - 1 / q)) * (∫⁻ v in S, h v ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hc := Real.HolderConjugate.conjExponent hq
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.ball y r)) hc
    hh.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, one_mul] at h1
  have e : 1 / q.conjExponent = 1 - 1 / q := by
    have := hc.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  rw [e, volume_ball_plane y hr, ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by rw [sub_nonneg, div_le_one hq0]; exact hq.le), mul_comm] at h1
  refine h1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono_set hS)
    (by positivity)) _)

/-- (12.34) with the inequality of Hölder, proof of Proposition 12.10. -/
theorem exists_slow_ball : ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ ν ∈ Ioc (0 : ℝ) 1,
    ∀ b ∈ Ioc (0 : ℝ) 1, ∀ q : ℝ, 1 < q →
    ∀ (ψ : C(Plane, ℝ)) (P : Kernel Plane Path) (p : ℝ → Plane → Plane → ℝ), IsSublinear ψ →
      IsDiffusion ν ψ P → IsTransitionDensity P p → ∀ F : Set C(Plane, ℝ), MeasurableSet F →
      (∀ f : C(Plane, ℝ), IsSublinear f → f ∉ F → ∀ L, IsDiffusion ν f L →
        L 0 (reaches 0 (b ^ (1 - γ / 8)) (b ^ (2 - γ)).toNNReal) ≤ 2⁻¹) →
      ∀ t : ℝ≥0, 1 / 9 ≤ t → t ≤ 1 → ∀ y : Plane, ‖y‖ ≤ b⁻¹ →
        P 0 {X | ‖X t - y‖ ≤ b ∧ recentre (X t) ψ ∉ F} ≤
          ENNReal.ofReal (C * b ^ (3 * γ / 4 - 2 / q)) *
            (∫⁻ v in Metric.ball 0 (4 * b⁻¹),
              timeDensity p ((timeLaw ν).conv (timeLaw ν)) 0 v ^ q) ^ (1 / q) := by
  obtain ⟨C, hC, h⟩ := SlowStay.proof
  refine ⟨C * (9 * Real.pi), by positivity,
    fun γ hγ ν hν b hb q hq ψ P p hψ hP hp F hF hslow t ht1 ht2 y hy => ?_⟩
  have hb0 := hb.1
  have hq0 : 0 < q := by linarith
  have h1q : 1 / q < 1 := (div_lt_one hq0).2 hq
  have h1 := h γ hγ ν hν b hb ψ P p hψ hP hp F hF
    (fun a ha L hL => hslow _ (hψ.recentre a) ha L hL) t ht1 ht2 y
  set θ := (timeLaw ν).conv (timeLaw ν) with hθ
  have hprob := isProbabilityMeasure_timeLaw ν
  have hm : Measurable fun v => timeDensity p θ 0 v :=
    (measurable_timeDensity hp (conv_zero_left (timeLaw_zero ν))).comp
      (measurable_const.prodMk measurable_id)
  set ρ := b ^ (1 - γ / 8) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hb0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hb0.le hb.2 (by linarith [hγ.2])
  have hb1 : 1 ≤ b⁻¹ := (one_le_inv₀ hb0).2 hb.2
  have hsub : Metric.ball y (3 * ρ) ⊆ Metric.ball 0 (4 * b⁻¹) := by
    refine Metric.ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith
  have h2 := setLIntegral_ball_le hm hq y (by positivity : 0 ≤ 3 * ρ) hsub
  set I := (∫⁻ v in Metric.ball 0 (4 * b⁻¹), timeDensity p θ 0 v ^ q) ^ (1 / q)
  have hβ0 : 0 < b ^ (2 - γ) := Real.rpow_pos_of_pos hb0 _
  have h3 : (Real.pi * (3 * ρ) ^ 2) ^ (1 - 1 / q) ≤
      9 * Real.pi * b ^ (2 - γ / 4 - 2 / q) := by
    have e : Real.pi * (3 * ρ) ^ 2 = 9 * Real.pi * ρ ^ 2 := by ring
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    have h4 : (9 * Real.pi) ^ (1 - 1 / q) ≤ 9 * Real.pi := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi] : 1 ≤ 9 * Real.pi)
        (by linarith [(by positivity : 0 < 1 / q)] : 1 - 1 / q ≤ 1)
      rwa [Real.rpow_one] at this
    have h5 : (ρ ^ 2) ^ (1 - 1 / q) ≤ b ^ (2 - γ / 4 - 2 / q) := by
      rw [← Real.rpow_two, hρ, ← Real.rpow_mul hb0.le, ← Real.rpow_mul hb0.le]
      refine Real.rpow_le_rpow_of_exponent_ge hb0 hb.2 ?_
      have h6 : 0 ≤ γ * (1 / q) := mul_nonneg hγ.1.le (by positivity)
      have h7 : 2 / q = 2 * (1 / q) := by ring
      rw [h7]
      nlinarith
    exact mul_le_mul h4 h5 (by positivity) (by positivity)
  -- division by `b^{2-γ}`
  have h8 : ENNReal.ofReal (b ^ (2 - γ)) * P 0 {X | ‖X t - y‖ ≤ b ∧ recentre (X t) ψ ∉ F} ≤
      ENNReal.ofReal (b ^ (2 - γ)) *
        (ENNReal.ofReal (C * (9 * Real.pi) * b ^ (3 * γ / 4 - 2 / q)) * I) := by
    refine (h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal h3) _)) _)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hβ0.le]
    congr 2
    have e : b ^ (2 - γ / 4 - 2 / q) = b ^ (2 - γ) * b ^ (3 * γ / 4 - 2 / q) := by
      rw [← Real.rpow_add hb0]; congr 1; ring
    rw [e]
    ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hβ0).ne' ENNReal.ofReal_ne_top).1 h8

end PlanarASD.RandomTime
