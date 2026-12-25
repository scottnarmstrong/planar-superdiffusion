module

public import PlanarASD.Statements.Counting.OneSquare
public import PlanarASD.Proofs.Closing.Close3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Proof of `RoughnessTail` (step `u.omegatail`, (7.3), §7.1), from `StreamHolder`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- (7.3), §7.1: the roughness of a mesh square has a Gaussian tail. -/
theorem RoughnessTail.proof : RoughnessTail.Stmt := by
  intro φ μ _ hφ hμ γ hγ
  have hb₀ : 0 < min (γ / 2) (1 - γ) := lt_min (by linarith [hγ.1]) (by linarith [hγ.2])
  obtain ⟨c, C, hc, hH⟩ := StreamHolder.proof φ μ hφ hμ _ hb₀
  refine ⟨c / 64, max C 0 + Real.exp c, by positivity, by positivity,
    fun Ω _ P _ ψ hψ r k b hr hb => ?_⟩
  have h1 := min_le_left (γ / 2) (1 - γ)
  have h2 := min_le_right (γ / 2) (1 - γ)
  set z := meshCentre r k with hz
  obtain ⟨N, hN, hH1, hH2⟩ := hH (γ / 2) γ h1 (by linarith) (by linarith) Ω P ψ hψ z (2 * r)
    (by positivity)
  rcases lt_or_ge b 2 with hb2 | hb2
  · refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    have h3 : c / 64 * b ^ 2 ≤ c := by
      have : b ^ 2 ≤ 4 := by nlinarith
      nlinarith
    have h4 : 1 ≤ Real.exp c * Real.exp (-(c / 64 * b ^ 2)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith [le_max_right C 0]
  have hsub : ∀ᵐ ω ∂P, b ≤ roughness γ (ψ ω) r k → b / 8 ≤ N ω := by
    filter_upwards [hH1] with ω hω hbω
    have hrγ : 0 < r ^ γ := Real.rpow_pos_of_pos hr _
    have hosc : osc (ψ ω) (Metric.closedBall z (2 * r)) ≤ 4 * max (N ω) 0 * r ^ γ := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [Real.dist_eq]
      refine (hω x hx y hy).trans ?_
      have hxy : ‖x - y‖ ≤ 2 * (2 * r) := by
        rw [← dist_eq_norm]
        have h5 := dist_triangle_right x y z
        have h6 := Metric.mem_closedBall.1 hx
        have h7 := Metric.mem_closedBall.1 hy
        linarith
      have hR : 0 < (2 * r) ^ (γ - γ / 2) := Real.rpow_pos_of_pos (by positivity) _
      calc N ω * (2 * r) ^ (γ - γ / 2) * ‖x - y‖ ^ (γ / 2)
          ≤ max (N ω) 0 * (2 * r) ^ (γ - γ / 2) * (2 * (2 * r)) ^ (γ / 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le)
              (Real.rpow_le_rpow (norm_nonneg _) hxy (by linarith [hγ.1]))
              (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (le_max_right _ _) hR.le)
        _ = max (N ω) 0 * (2 : ℝ) ^ (γ / 2) * (2 : ℝ) ^ γ * r ^ γ := by
            have e : (2 * r) ^ (γ - γ / 2) * (2 * r) ^ (γ / 2) = (2 : ℝ) ^ γ * r ^ γ := by
              rw [← Real.rpow_add (by positivity), sub_add_cancel,
                Real.mul_rpow (by norm_num) hr.le]
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 2 * r),
              mul_assoc, mul_left_comm ((2 * r) ^ (γ - γ / 2)), e]
            ring
        _ ≤ max (N ω) 0 * 2 * 2 * r ^ γ := by
            have h5 : (2 : ℝ) ^ (γ / 2) ≤ 2 := by
              conv_rhs => rw [← Real.rpow_one 2]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ.2])
            have h6 : (2 : ℝ) ^ γ ≤ 2 := by
              conv_rhs => rw [← Real.rpow_one 2]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ.2.le
            gcongr
        _ = 4 * max (N ω) 0 * r ^ γ := by ring
    have h8 : roughness γ (ψ ω) r k ≤ 1 + 4 * max (N ω) 0 := by
      have h9 : r ^ (-γ) * osc (ψ ω) (Metric.closedBall z (2 * r)) ≤ 4 * max (N ω) 0 := by
        rw [Real.rpow_neg hr.le, inv_mul_le_iff₀ hrγ, mul_comm (r ^ γ)]
        exact hosc
      rw [roughness, ← hz]
      linarith
    have h10 : b / 8 ≤ max (N ω) 0 := by linarith
    rcases le_max_iff.1 h10 with h | h
    · exact h
    · linarith
  have hsub' : {ω | b ≤ roughness γ (ψ ω) r k} ≤ᵐ[P]
      {ω | ENNReal.ofReal (Real.exp (c / 64 * b ^ 2)) ≤
        ENNReal.ofReal (Real.exp (c * N ω ^ 2))} := by
    filter_upwards [hsub] with ω hω (hbω : b ≤ _)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h3 := hω hbω
    have h4 : (b / 8) ^ 2 ≤ N ω ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    have h5 := mul_le_mul_of_nonneg_left h4 hc.le
    nlinarith
  refine (measure_mono_ae hsub').trans ?_
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (c * N ω ^ 2)) := by fun_prop
  refine (meas_ge_le_lintegral_div hm.aemeasurable (by simp [Real.exp_pos])
    ENNReal.ofReal_ne_top).trans ?_
  refine ENNReal.div_le_of_le_mul (hH2.trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith [le_max_left C 0, Real.exp_pos c]

end PlanarASD
