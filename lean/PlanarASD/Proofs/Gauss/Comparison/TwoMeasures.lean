module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The two inequalities of the conclusion of Lemma 6.6

Tool for `Comparison`, the step "Conclusion" of the proof of Lemma 6.6, for a law `m₁ + m₂`,
where `m₁` is the part on the event `𝓔` and `m₂` the part on its complement. -/

public section

open MeasureTheory
open scoped ENNReal

namespace PlanarASD.Comparison

variable {X : Type*} [MeasurableSpace X] {m m₁ m₂ : Measure X} {f : X → ℝ}

private theorem cauchySchwarz {a b : X → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ x, a x * b x ∂m ≤ ((∫⁻ x, a x ^ 2 ∂m) * ∫⁻ x, b x ^ 2 ∂m) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two
    ha.aemeasurable hb.aemeasurable
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using h

theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private theorem ofReal_exp_sq (t : ℝ) :
    ENNReal.ofReal (Real.exp t) ^ 2 = ENNReal.ofReal (Real.exp (2 * t)) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  norm_num

/-- The lower bound for the law with the density `exp f`. -/
theorem sq_le_withDensity (hf : Measurable f) {M : ℝ≥0∞}
    (hM : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * |f x|)) ∂m₁ ≤ M) {U : Set X}
    (hU : MeasurableSet U) :
    m₁ U ^ 2 ≤ M * (m₁ + m₂).withDensity (fun x => ENNReal.ofReal (Real.exp (f x))) U := by
  let a : X → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (f x / 2))
  let b : X → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-f x / 2))
  have hab : ∀ x, a x * b x = 1 := fun x => by
    simp only [a, b]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show f x / 2 + -f x / 2 = 0 by ring]
    simp
  have h := cauchySchwarz (m := m₁.restrict U) (a := a) (b := b) (by fun_prop) (by fun_prop)
  simp only [hab, lintegral_one, Measure.restrict_apply_univ] at h
  have h1 : ∫⁻ x in U, a x ^ 2 ∂m₁ ≤
      (m₁ + m₂).withDensity (fun x => ENNReal.ofReal (Real.exp (f x))) U := by
    rw [withDensity_apply _ hU, Measure.restrict_add, lintegral_add_measure]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) le_self_add
    simp only [a]
    rw [ofReal_exp_sq]; congr 2; ring
  have h2 : ∫⁻ x in U, b x ^ 2 ∂m₁ ≤ M := by
    refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono fun x => ?_).trans hM)
    simp only [b]
    rw [ofReal_exp_sq]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := neg_abs_le (f x)
    have := abs_nonneg (f x)
    linarith
  calc m₁ U ^ 2 ≤ (((∫⁻ x in U, a x ^ 2 ∂m₁) * ∫⁻ x in U, b x ^ 2 ∂m₁) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ x in U, a x ^ 2 ∂m₁) * ∫⁻ x in U, b x ^ 2 ∂m₁ := rpow_half_sq _
    _ ≤ _ := (mul_le_mul' h1 h2).trans (mul_comm _ _).le

private theorem setLIntegral_exp_le (hf : Measurable f) {M : ℝ≥0∞}
    (hM : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * |f x|)) ∂m ≤ M) {U : Set X} :
    ∫⁻ x in U, ENNReal.ofReal (Real.exp (f x)) ∂m ≤ (M * m U) ^ (1 / 2 : ℝ) := by
  have h := cauchySchwarz (m := m.restrict U)
    (a := fun x => ENNReal.ofReal (Real.exp (f x))) (b := fun _ => 1) (by fun_prop) (by fun_prop)
  simp only [mul_one, one_pow, lintegral_one, Measure.restrict_apply_univ] at h
  refine h.trans (ENNReal.rpow_le_rpow (mul_le_mul_left ?_ _) (by norm_num))
  refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono fun x => ?_).trans hM)
  dsimp only
  rw [ofReal_exp_sq]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [le_abs_self (f x)]))

/-- The upper bound for the law with the density `exp f`. -/
theorem withDensity_le (hf : Measurable f) {M₁ M₂ : ℝ≥0∞}
    (hM₁ : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * |f x|)) ∂m₁ ≤ M₁)
    (hM₂ : ∫⁻ x, ENNReal.ofReal (Real.exp (2 * |f x|)) ∂m₂ ≤ M₂) {U : Set X}
    (hU : MeasurableSet U) :
    (m₁ + m₂).withDensity (fun x => ENNReal.ofReal (Real.exp (f x))) U ≤
      (M₁ * m₁ U) ^ (1 / 2 : ℝ) + (M₂ * m₂ U) ^ (1 / 2 : ℝ) := by
  rw [withDensity_apply _ hU, Measure.restrict_add, lintegral_add_measure]
  exact add_le_add (setLIntegral_exp_le hf hM₁) (setLIntegral_exp_le hf hM₂)

end PlanarASD.Comparison
