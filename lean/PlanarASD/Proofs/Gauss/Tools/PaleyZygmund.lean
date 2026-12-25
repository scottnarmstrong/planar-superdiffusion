module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The Paley–Zygmund inequality

Used in the proof of Proposition 3.2. The statement is for `ℝ≥0∞`-valued
functions and has no division. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Tools

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem paleyZygmund_of_measurable {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (hfin : ∫⁻ ω, X ω ∂μ ≠ ∞) (θ : ℝ≥0∞) :
    ((1 - θ) * ∫⁻ ω, X ω ∂μ) ^ 2 ≤
      (∫⁻ ω, X ω ^ 2 ∂μ) * μ {ω | θ * ∫⁻ ω', X ω' ∂μ < X ω} := by
  set m := ∫⁻ ω, X ω ∂μ with hm
  set A := {ω | θ * m < X ω} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hX
  have hsplit : m ≤ (∫⁻ ω, (X * A.indicator (1 : Ω → ℝ≥0∞)) ω ∂μ) + θ * m := by
    have hpt : ∀ ω, X ω ≤ (X * A.indicator (1 : Ω → ℝ≥0∞)) ω + θ * m := fun ω => by
      by_cases h : ω ∈ A
      · simp [h]
      · exact le_add_left (not_lt.1 h)
    calc m ≤ ∫⁻ ω, ((X * A.indicator (1 : Ω → ℝ≥0∞)) ω + θ * m) ∂μ := lintegral_mono hpt
      _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hsub : (1 - θ) * m ≤ ∫⁻ ω, (X * A.indicator (1 : Ω → ℝ≥0∞)) ω ∂μ := by
    rw [ENNReal.sub_mul fun _ _ => hfin, one_mul]
    exact tsub_le_iff_right.2 hsplit
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hX.aemeasurable ((measurable_one.indicator hAm).aemeasurable (μ := μ))
  have hind : ∫⁻ ω, A.indicator (1 : Ω → ℝ≥0∞) ω ^ (2 : ℝ) ∂μ = μ A := by
    rw [← lintegral_indicator_one hAm]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ A <;> simp [h]
  rw [hind] at cs
  have sq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc ((1 - θ) * m) ^ 2
      ≤ ((∫⁻ ω, X ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ A ^ (1 / 2 : ℝ)) ^ 2 := by
        exact pow_le_pow_left' (hsub.trans cs) 2
    _ = (∫⁻ ω, X ω ^ 2 ∂μ) * μ A := by
        rw [mul_pow, sq, sq]; simp only [ENNReal.rpow_two]

/-- **Paley–Zygmund.** `((1 - θ) E X)² ≤ E[X²] · P[θ E X < X]`. -/
theorem paleyZygmund {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) (hfin : ∫⁻ ω, X ω ∂μ ≠ ∞)
    (θ : ℝ≥0∞) :
    ((1 - θ) * ∫⁻ ω, X ω ∂μ) ^ 2 ≤
      (∫⁻ ω, X ω ^ 2 ∂μ) * μ {ω | θ * ∫⁻ ω', X ω' ∂μ < X ω} := by
  have h1 : ∫⁻ ω, X ω ∂μ = ∫⁻ ω, hX.mk X ω ∂μ := lintegral_congr_ae hX.ae_eq_mk
  have h2 : ∫⁻ ω, X ω ^ 2 ∂μ = ∫⁻ ω, hX.mk X ω ^ 2 ∂μ :=
    lintegral_congr_ae (hX.ae_eq_mk.mono fun _ h => congrArg (· ^ 2) h)
  have h3 : μ {ω | θ * ∫⁻ ω', hX.mk X ω' ∂μ < X ω} =
      μ {ω | θ * ∫⁻ ω', hX.mk X ω' ∂μ < hX.mk X ω} :=
    measure_congr <| hX.ae_eq_mk.mono fun ω h =>
      show (_ < X ω) = (_ < hX.mk X ω) by rw [h]
  rw [h1, h2, h3]
  exact paleyZygmund_of_measurable hX.measurable_mk (h1 ▸ hfin) θ

/-- Paley–Zygmund from a lower bound of the mean and an upper bound of the second moment, the form
of the proof of Proposition 3.2: `(c/2)² ≤ C · P[c/2 < X]`. -/
theorem paleyZygmund_of_bounds {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ)
    (hfin : ∫⁻ ω, X ω ∂μ ≠ ∞) {c C : ℝ≥0∞} (hc : c ≤ ∫⁻ ω, X ω ∂μ)
    (hC : ∫⁻ ω, X ω ^ 2 ∂μ ≤ C) :
    (c / 2) ^ 2 ≤ C * μ {ω | c / 2 < X ω} := by
  have h := paleyZygmund hX hfin 2⁻¹
  rw [ENNReal.one_sub_inv_two] at h
  have hhalf : c / 2 = 2⁻¹ * c := by rw [ENNReal.div_eq_inv_mul]
  have hsub : {ω | 2⁻¹ * ∫⁻ ω', X ω' ∂μ < X ω} ⊆ {ω | c / 2 < X ω} := fun ω hω =>
    lt_of_le_of_lt (show c / 2 ≤ 2⁻¹ * ∫⁻ ω', X ω' ∂μ by rw [hhalf]; gcongr) hω
  have hle : (c / 2) ^ 2 ≤ (2⁻¹ * ∫⁻ ω, X ω ∂μ) ^ 2 :=
    pow_le_pow_left' (show c / 2 ≤ 2⁻¹ * ∫⁻ ω, X ω ∂μ by rw [hhalf]; gcongr) 2
  exact hle.trans (h.trans (mul_le_mul' hC (measure_mono hsub)))

end PlanarASD.Tools
