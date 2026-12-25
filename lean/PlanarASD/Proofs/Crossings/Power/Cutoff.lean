module

public import PlanarASD.Defs.SobolevNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PlanarASD.Proofs.Gauss.Decay.Sobolev
import PlanarASD.Proofs.Gauss.Shift.Duality

/-! # The cutoff function of an annulus

For the proof of Proposition 6.1: `χ ∈ C_c^∞` with `0 ≤ χ`, `χ = 1` on `K(1,3)` and support in
`K(1/2,4)`, and a multiple of `χ` with a norm of at most one, uniformly for `γ ∈ [0,1]`. -/

public section

open MeasureTheory Set
open scoped ENNReal FourierTransform

namespace PlanarASD.Power

private theorem sobolevSq_const_mul (s a : ℝ) (F : Plane → ℝ) :
    sobolevSq s (fun x => a * F x) = ENNReal.ofReal (a ^ 2) * sobolevSq s F := by
  have h : ∀ ξ, 𝓕 (fun x => ((a * F x : ℝ) : ℂ)) ξ = (a : ℂ) * 𝓕 (fun x => (F x : ℂ)) ξ := by
    intro ξ
    simp only [Real.fourier_eq]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    push_cast
    ring
  unfold sobolevSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [h, enorm_mul, mul_pow]
  have : ‖(a : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [this]
  ring

theorem exists_cutoff : ∃ (χ : C(Plane, ℝ)) (a : ℝ), 0 < a ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
    HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ 3 → χ x = 1) ∧
    (∀ x, ‖x‖ ≤ 1 / 2 → χ x = 0) ∧ (∀ x, 4 ≤ ‖x‖ → χ x = 0) ∧
    ∀ γ ∈ Icc (0 : ℝ) 1, homSobolevSq (1 + γ) (fun x => a * χ x) ≤ 1 := by
  let ζ₁ : ContDiffBump (0 : Plane) := ⟨3, 4, by norm_num, by norm_num⟩
  let ζ₀ : ContDiffBump (0 : Plane) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let χ : C(Plane, ℝ) := ⟨fun x => ζ₁ x - ζ₀ x, ζ₁.continuous.sub ζ₀.continuous⟩
  have hs : ContDiff ℝ (⊤ : ℕ∞) χ := ζ₁.contDiff.sub ζ₀.contDiff
  have hc : HasCompactSupport χ := ζ₁.hasCompactSupport.sub ζ₀.hasCompactSupport
  have h0 : ∀ x, 1 ≤ ‖x‖ → ζ₀ x = 0 := fun x hx => ζ₀.zero_of_le_dist (by simpa [ζ₀] using hx)
  have h1 : ∀ x, ‖x‖ ≤ 3 → ζ₁ x = 1 := fun x hx =>
    ζ₁.one_of_mem_closedBall (by simpa [ζ₁] using hx)
  set S := (sobolevSq 2 χ).toReal with hS
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  refine ⟨χ, (1 + S)⁻¹, by positivity, hs, hc, fun x => ?_, fun x hx hx' => ?_, fun x hx => ?_,
    fun x hx => ?_, fun γ hγ => ?_⟩
  · change 0 ≤ ζ₁ x - ζ₀ x
    rcases le_total ‖x‖ 1 with h | h
    · rw [h1 x (by linarith)]
      linarith [ζ₀.le_one (x := x)]
    · rw [h0 x h, sub_zero]
      exact ζ₁.nonneg
  · change ζ₁ x - ζ₀ x = 1
    rw [h0 x hx, h1 x hx', sub_zero]
  · change ζ₁ x - ζ₀ x = 0
    rw [h1 x (by linarith), ζ₀.one_of_mem_closedBall (by simpa [ζ₀] using hx), sub_self]
  · change ζ₁ x - ζ₀ x = 0
    rw [h0 x (by linarith), ζ₁.zero_of_le_dist (by simpa [ζ₁] using hx), sub_zero]
  · refine (Decay.homSobolevSq_le_sobolevSq_two hγ.1 hγ.2 _).trans ?_
    rw [sobolevSq_const_mul, ← ENNReal.ofReal_toReal (Shift.sobolevSq_ne_top le_rfl hs hc), ← hS,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
    calc (1 + S)⁻¹ ^ 2 * S = S / (1 + S) ^ 2 := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)

end PlanarASD.Power
