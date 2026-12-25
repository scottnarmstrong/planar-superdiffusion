module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Inequalities for integrals with values in `[0, ∞]`

The inequalities of Cauchy–Schwarz and Jensen in the form of the proofs of Lemma 12.8,
Lemma 12.9 and Proposition 12.10. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD.RandomTime

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem lintegral_mul_le_sqrt {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ a, f a * g a ∂μ ≤ (∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using h

/-- The square of an integral of a product. -/
theorem lintegral_mul_sq_le {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := pow_le_pow_left₀ zero_le (lintegral_mul_le_sqrt hf hg) 2
  have e : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  rwa [mul_pow, e, e] at h

/-- Jensen's inequality for a probability measure. -/
theorem rpow_lintegral_le [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {q : ℝ}
    (hq : 1 ≤ q) : (∫⁻ a, f a ∂μ) ^ q ≤ ∫⁻ a, f a ^ q ∂μ := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  have hc := Real.HolderConjugate.conjExponent hq1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have hq0 : 0 < q := by linarith
  calc (∫⁻ a, f a ∂μ) ^ q ≤ ((∫⁻ a, f a ^ q ∂μ) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow h hq0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

/-- A small power is at most one plus a larger power. -/
theorem rpow_le_one_add (a : ℝ≥0∞) {q r : ℝ} (hq : 0 ≤ q) (h : q ≤ r) :
    a ^ q ≤ 1 + a ^ r := by
  rcases le_total a 1 with h1 | h1
  · exact (ENNReal.rpow_le_one h1 hq).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h1 h).trans le_add_self

theorem mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · exact (mul_le_mul_left h b).trans ((sq b).ge.trans le_add_self)
  · exact (mul_le_mul_right h a).trans ((sq a).ge.trans le_self_add)

end PlanarASD.RandomTime
