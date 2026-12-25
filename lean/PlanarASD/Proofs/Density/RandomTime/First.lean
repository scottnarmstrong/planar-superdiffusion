module

public import PlanarASD.Defs.RandomTime
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.RandomTime.Times
import PlanarASD.Proofs.Density.RandomTime.Tools

/-! # The density at the shortest time

(12.23), proof of Lemma 12.8: the bound of Nash at an exponential time.
The inequality of Cauchy and Schwarz with the weight `t^{1/2}` replaces the one of Minkowski. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD.RandomTime

/-- The mean of `e^{-1/2}`. -/
theorem lintegral_inv_sqrt_expTime {r : ℝ} (hr : 0 < r) :
    ∫⁻ t : ℝ≥0, ENNReal.ofReal ((t : ℝ) ^ (-(1 / 2) : ℝ)) ∂(expTime r) =
      ENNReal.ofReal (√(Real.pi * r)) := by
  have hm : Measurable fun t : ℝ≥0 => ENNReal.ofReal ((t : ℝ) ^ (-(1 / 2) : ℝ)) :=
    (measurable_coe_nnreal_real.pow_const _).ennreal_ofReal
  rw [lintegral_expTime r hm]
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hr
  rw [Real.Gamma_one_half_eq, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at h1
  have hpos : 0 < (1 / r) ^ (1 / 2 : ℝ) * √Real.pi :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.2 Real.pi_pos)
  have hi : Integrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ) * Real.exp (-(r * t)))
      (volume.restrict (Ioi 0)) := by
    by_contra h
    rw [integral_undef h] at h1
    linarith
  calc _ = ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (r * (t ^ (-(1 / 2) : ℝ) * Real.exp (-(r * t)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht' : 0 < t := ht
        change ENNReal.ofReal _ * ENNReal.ofReal ((t.toNNReal : ℝ) ^ _) = _
        rw [Real.coe_toNNReal t ht'.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), r * (t ^ (-(1 / 2) : ℝ) * Real.exp (-(r * t)))) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hi.const_mul r)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        positivity
    _ = _ := by
        rw [integral_const_mul, h1, ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le]
        congr 1
        have h2 : r * √(1 / r) = √r := by
          rw [one_div, Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
        rw [← mul_assoc, h2, mul_comm]

/-- (12.23), proof of Lemma 12.8: the integral of the square of the density at an exponential
time. -/
theorem exists_first_density : ∃ C : ℝ, 0 < C ∧ ∀ (ν r : ℝ) (ψ : Plane → ℝ)
    (P : Kernel Plane Path) (p : ℝ → Plane → Plane → ℝ) (x : Plane), 0 < ν → IsSublinear ψ →
    IsDiffusion ν ψ P → IsTransitionDensity P p → 0 < r →
    ∫⁻ y, timeDensity p (expTime r) x y ^ 2 ≤ ENNReal.ofReal (C * (r / ν)) := by
  obtain ⟨C, hC, h⟩ := DiffusionDensity.proof
  refine ⟨C * Real.pi, by positivity, fun ν r ψ P p x hν hψ hP hp hr => ?_⟩
  obtain ⟨p', hp', hb⟩ := h ν ψ P hν hψ hP
  have := isProbabilityMeasure_expTime hr
  set θ := expTime r with hθ
  have hθ0 : θ {0} = 0 := expTime_zero
  set D : ℝ≥0 → Plane → ℝ≥0∞ := fun t y => if 0 < t then ENNReal.ofReal (p t x y) else 0 with hD
  have hDm : Measurable fun q : ℝ≥0 × Plane => D q.1 q.2 :=
    (measurable_density hp).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  set w : ℝ≥0 → ℝ≥0∞ := fun t => ENNReal.ofReal ((t : ℝ) ^ (-(1 / 2) : ℝ)) with hw
  have hwm : Measurable w := (measurable_coe_nnreal_real.pow_const _).ennreal_ofReal
  set v : ℝ≥0 → ℝ≥0∞ := fun t => ENNReal.ofReal ((t : ℝ) ^ (1 / 2 : ℝ)) with hv
  have hvm : Measurable v := (measurable_coe_nnreal_real.pow_const _).ennreal_ofReal
  set s : ℝ≥0 → ℝ≥0∞ := fun t => ENNReal.ofReal ((t : ℝ) ^ (1 / 4 : ℝ)) with hs
  have hsm : Measurable s := (measurable_coe_nnreal_real.pow_const _).ennreal_ofReal
  set s' : ℝ≥0 → ℝ≥0∞ := fun t => ENNReal.ofReal ((t : ℝ) ^ (-(1 / 4) : ℝ)) with hs'
  have hsm' : Measurable s' := (measurable_coe_nnreal_real.pow_const _).ennreal_ofReal
  have hW : ∫⁻ t, w t ∂θ = ENNReal.ofReal (√(Real.pi * r)) := lintegral_inv_sqrt_expTime hr
  -- the inequality at one point
  have hpt : ∀ y, timeDensity p θ x y ^ 2 ≤
      (∫⁻ t, D t y ^ 2 * v t ∂θ) * ENNReal.ofReal (√(Real.pi * r)) := by
    intro y
    have hDy : Measurable fun t => D t y := hDm.comp (measurable_id.prodMk measurable_const)
    have h1 := lintegral_mul_sq_le (μ := θ) (hDy.mul hsm).aemeasurable hsm'.aemeasurable
    have e1 : ∫⁻ t, D t y * s t * s' t ∂θ = timeDensity p θ x y := by
      rw [timeDensity_eq hθ0]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_pos hθ0] with t ht
      have ht' : (0 : ℝ) < t := ht
      have : s t * s' t = 1 := by
        rw [hs, hs', ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht']
        norm_num
      rw [mul_assoc, this, mul_one]
    have e2 : ∫⁻ t, (D t y * s t) ^ 2 ∂θ = ∫⁻ t, D t y ^ 2 * v t ∂θ := by
      refine lintegral_congr fun t => ?_
      rw [mul_pow, hs, hv, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul t.coe_nonneg]
      norm_num
    have e3 : ∫⁻ t, s' t ^ 2 ∂θ = ENNReal.ofReal (√(Real.pi * r)) := by
      rw [← hW]
      refine lintegral_congr fun t => ?_
      rw [hs', hw, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul t.coe_nonneg]
      norm_num
    simp only [Pi.mul_apply] at h1
    rwa [e1, e2, e3] at h1
  have hm2 : Measurable fun q : Plane × ℝ≥0 => D q.2 q.1 ^ 2 * v q.2 :=
    ((hDm.comp measurable_swap).pow_const 2).mul (hvm.comp measurable_snd)
  -- the integral over the plane
  have hint : ∀ᵐ t ∂θ, ∫⁻ y, D t y ^ 2 * v t ≤ ENNReal.ofReal (C / ν) * w t := by
    filter_upwards [ae_pos hθ0] with t ht
    have ht' : (0 : ℝ) < t := ht
    have hDt : ∀ y, D t y = ENNReal.ofReal (p' t x y) := fun y => by
      rw [hD]
      simp only [ite_eq_left ht]
      rw [density_unique hp hp' ht']
    have hDty : Measurable fun y => D t y := hDm.comp (measurable_const.prodMk measurable_id)
    calc ∫⁻ y, D t y ^ 2 * v t ≤ ∫⁻ y, D t y * (ENNReal.ofReal (C / (ν * t)) * v t) := by
          refine lintegral_mono fun y => ?_
          rw [sq, mul_assoc]
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          rw [hDt]
          exact ENNReal.ofReal_le_ofReal ((hb t ht').1 x y)
      _ = ENNReal.ofReal (C / (ν * t)) * v t := by
          rw [lintegral_mul_const _ hDty]
          simp only [hDt]
          rw [(hb t ht').2.1 x, one_mul]
      _ = _ := by
          rw [hv, hw, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub_one ht'.ne']
          field_simp
  calc ∫⁻ y, timeDensity p θ x y ^ 2
      ≤ ∫⁻ y, (∫⁻ t, D t y ^ 2 * v t ∂θ) * ENNReal.ofReal (√(Real.pi * r)) := lintegral_mono hpt
    _ = (∫⁻ y, ∫⁻ t, D t y ^ 2 * v t ∂θ) * ENNReal.ofReal (√(Real.pi * r)) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = (∫⁻ t, ∫⁻ y, D t y ^ 2 * v t ∂volume ∂θ) * ENNReal.ofReal (√(Real.pi * r)) := by
        rw [lintegral_lintegral_swap hm2.aemeasurable]
    _ ≤ (∫⁻ t, ENNReal.ofReal (C / ν) * w t ∂θ) * ENNReal.ofReal (√(Real.pi * r)) :=
        mul_le_mul_left (lintegral_mono_ae hint) _
    _ = _ := by
        rw [lintegral_const_mul _ hwm, hW, mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          Real.mul_self_sqrt (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end PlanarASD.RandomTime
