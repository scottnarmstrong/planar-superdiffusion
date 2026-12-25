module

public import PlanarASD.Proofs.Gauss.Kernels.Shell
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import PlanarASD.Proofs.Gauss.Kernels.Increment

/-! # The kernels of the long shells and of their derivatives

Tool for Lemma 4.1. `longKernel ρ θ n x` is
`λ ^ ρ θ (x / λ - y)` on the shells `λ > 3 ^ n`. For `ρ < 0` it is square integrable with integral
of the order `3 ^ (2 ρ n)`; for `ρ < 1` its increments and its first-order remainder are bounded
with the powers `ρ - 1` and `ρ - 2`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Kernels

/-- The kernel `λ ^ ρ θ (x / λ - y)` on the shells `λ > 3 ^ n`. -/
@[expose] noncomputable def longKernel (ρ : ℝ) (θ : Plane → ℝ) (n : ℤ) (x : Plane) :
    NoisePoint → ℝ := (shells (Ioi n)).indicator (bumpKernel ρ θ x)

variable {ρ : ℝ} {θ : Plane → ℝ}

theorem measurable_longKernel (hθ : Continuous θ) (n : ℤ) (x : Plane) :
    Measurable (longKernel ρ θ n x) :=
  (measurable_bumpKernel ρ hθ x).indicator (measurable_fst (MeasurableSet.of_discrete (s := Ioi n)))

theorem longKernel_of_lt {n j : ℤ} (h : n < j) (x : Plane) (u : ℝ) (w : Plane) :
    longKernel ρ θ n x (j, u, w) = bumpKernel ρ θ x (j, u, w) :=
  indicator_of_mem (s := shells (Ioi n)) h _

theorem longKernel_of_le {n j : ℤ} (h : j ≤ n) (x : Plane) (u : ℝ) (w : Plane) :
    longKernel ρ θ n x (j, u, w) = 0 :=
  indicator_of_notMem (s := shells (Ioi n)) (not_lt.2 h) _

/-- The sum over the shells above `n` of a decreasing power. -/
private theorem rpow_long_le {b σ : ℝ} (hσ : σ ≤ -b) {n j : ℤ} (h : n < j) :
    (3 : ℝ) ^ (2 * σ * j) ≤ (3 : ℝ) ^ (2 * σ * n) * (3 : ℝ) ^ (-(2 * b * |(j : ℝ) - n|)) := by
  have h' : (n : ℝ) < j := by exact_mod_cast h
  rw [← Real.rpow_add (by norm_num), abs_of_pos (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  nlinarith [mul_nonneg (show 0 ≤ -b - σ by linarith) (sub_nonneg.2 h'.le)]

/-- The bounds on the kernel of the long shells: size, increments, first-order remainder. -/
theorem exists_long_bound {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : IsScaleMeasure μ) {b : ℝ}
    (hb : 0 < b) (h1 : ContDiff ℝ (⊤ : ℕ∞) θ) (h2 : HasCompactSupport θ) (M : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ρ : ℝ, |ρ| ≤ M → ∀ (n : ℤ) (x y : Plane),
      (ρ ≤ -b → ∫⁻ p, ENNReal.ofReal (longKernel ρ θ n x p ^ 2) ∂noiseMeasure μ ≤
        ENNReal.ofReal (A * (3 : ℝ) ^ (2 * ρ * n))) ∧
      (ρ ≤ 1 - b → ∫⁻ p, ENNReal.ofReal ((longKernel ρ θ n x p - longKernel ρ θ n y p) ^ 2)
        ∂noiseMeasure μ ≤ ENNReal.ofReal (A * (3 : ℝ) ^ (2 * (ρ - 1) * n) * ‖x - y‖ ^ 2)) ∧
      (ρ ≤ 1 - b → ∫⁻ p, ENNReal.ofReal ((longKernel ρ θ n (x + y) p - longKernel ρ θ n x p -
          longKernel (ρ - 1) (fun z => fderiv ℝ θ z y) n x p) ^ 2) ∂noiseMeasure μ ≤
        ENNReal.ofReal (A * (3 : ℝ) ^ (2 * (ρ - 2) * n) * ‖y‖ ^ 4)) := by
  obtain ⟨Q, hQ, hsum⟩ := exists_noise_bound hμ hb
  obtain ⟨A, hA, hshell⟩ := exists_shell_bound h1 h2 M
  have hm : ∀ (ρ : ℝ) n x, Measurable (longKernel ρ θ n x) := fun ρ n x =>
    measurable_longKernel h1.continuous n x
  refine ⟨Q * A, by positivity, fun ρ hρ n x y => ⟨fun hb1 => ?_, fun hb1 => ?_, fun hb1 => ?_⟩⟩
  · rw [mul_assoc]
    refine hsum _ ((hm ρ n x).pow_const 2).ennreal_ofReal n _ (by positivity) fun j u hu => ?_
    rcases le_or_gt j n with h | h
    · simp [longKernel_of_le h]
    · simp only [longKernel_of_lt h]
      refine (hshell ρ hρ j u hu x x).1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc A]
      exact mul_le_mul_of_nonneg_left (rpow_long_le hb1 h) hA
  · rw [mul_assoc Q, mul_assoc Q]
    refine hsum _ (((hm ρ n x).sub (hm ρ n y)).pow_const 2).ennreal_ofReal n _ (by positivity)
      fun j u hu => ?_
    rcases le_or_gt j n with h | h
    · simp [longKernel_of_le h]
    · simp only [Pi.sub_apply, longKernel_of_lt h]
      refine (hshell ρ hρ j u hu x y).2.1.trans (ENNReal.ofReal_le_ofReal ?_)
      have e : (3 : ℝ) ^ (2 * ρ * j) * (3 : ℝ) ^ (-(2 * j)) = (3 : ℝ) ^ (2 * (ρ - 1) * j) := by
        rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      calc _ ≤ A * (3 : ℝ) ^ (2 * ρ * j) * ((3 : ℝ) ^ (-(2 * j)) * ‖x - y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = A * (3 : ℝ) ^ (2 * (ρ - 1) * j) * ‖x - y‖ ^ 2 := by rw [← e]; ring
        _ ≤ A * ((3 : ℝ) ^ (2 * (ρ - 1) * n) * (3 : ℝ) ^ (-(2 * b * |(j : ℝ) - n|))) *
              ‖x - y‖ ^ 2 := by
            gcongr
            exact rpow_long_le (by linarith) h
        _ = _ := by ring
  · rw [mul_assoc Q, mul_assoc Q]
    have hd : Continuous fun z => fderiv ℝ θ z y :=
      (h1.continuous_fderiv (by simp)).clm_apply continuous_const
    refine hsum _ ((((hm ρ n (x + y)).sub (hm ρ n x)).sub
      (measurable_longKernel hd n x)).pow_const 2).ennreal_ofReal n _ (by positivity)
      fun j u hu => ?_
    rcases le_or_gt j n with h | h
    · simp [longKernel_of_le h]
    · simp only [Pi.sub_apply, longKernel_of_lt h]
      refine (hshell ρ hρ j u hu x y).2.2.trans (ENNReal.ofReal_le_ofReal ?_)
      have e : (3 : ℝ) ^ (2 * ρ * j) * (3 : ℝ) ^ (-(4 * j)) = (3 : ℝ) ^ (2 * (ρ - 2) * j) := by
        rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      calc _ = A * (3 : ℝ) ^ (2 * (ρ - 2) * j) * ‖y‖ ^ 4 := by rw [← e]; ring
        _ ≤ A * ((3 : ℝ) ^ (2 * (ρ - 2) * n) * (3 : ℝ) ^ (-(2 * b * |(j : ℝ) - n|))) *
              ‖y‖ ^ 4 := by
            gcongr
            exact rpow_long_le (by linarith) h
        _ = _ := by ring

/-- The iterated partial derivative of `φ` in the directions of the list `l`. -/
@[expose] noncomputable def partialDeriv (φ : Plane → ℝ) : List (Fin 2) → Plane → ℝ
  | [] => φ
  | i :: l => fun x => fderiv ℝ (partialDeriv φ l) x (EuclideanSpace.single i 1)

theorem partialDeriv_smooth {φ : Plane → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h2 : HasCompactSupport φ) (l : List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv φ l) ∧ HasCompactSupport (partialDeriv φ l) := by
  induction l with
  | nil => exact ⟨h1, h2⟩
  | cons i l ih =>
    exact ⟨(ih.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const,
      ih.2.fderiv_apply (𝕜 := ℝ) _⟩

/-- The derivative of `partialDeriv φ l` in the direction `v`. -/
theorem fderiv_partialDeriv (φ : Plane → ℝ) (l : List (Fin 2)) (z v : Plane) :
    fderiv ℝ (partialDeriv φ l) z v = ∑ i, v i * partialDeriv φ (i :: l) z := by
  have hv : v = ∑ i, v i • (EuclideanSpace.single i 1 : Plane) := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl

/-- The kernel of the derivative in the direction `v`. -/
theorem longKernel_fderiv (φ : Plane → ℝ) (l : List (Fin 2)) (ρ : ℝ) (n : ℤ) (x v : Plane)
    (p : NoisePoint) :
    longKernel ρ (fun z => fderiv ℝ (partialDeriv φ l) z v) n x p =
      ∑ i, v i * longKernel ρ (partialDeriv φ (i :: l)) n x p := by
  by_cases hp : p ∈ shells (Ioi n)
  · simp only [longKernel, indicator_of_mem hp, bumpKernel, fderiv_partialDeriv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [longKernel, indicator_of_notMem hp, mul_zero, Finset.sum_const_zero]

end PlanarASD.Kernels
