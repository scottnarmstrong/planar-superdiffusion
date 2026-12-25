module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # An independent standard normal height

Tools for the arguments with Fubini's theorem: the height `H` of the proof of Proposition 3.2,
"for some `h`" from "with positive probability in `(ψ, H)`" (proof of Corollary 1.1), and the
bounded density of `H` given the noises (proof of Lemma 10.6). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarASD.Tools

/-- The density of a standard normal variable is at most one. -/
theorem gaussianReal_le_volume : gaussianReal 0 1 ≤ volume := by
  refine Measure.le_iff.2 fun s _ => ?_
  rw [gaussianReal_apply 0 one_ne_zero, ← setLIntegral_one]
  refine lintegral_mono fun x => ?_
  rw [gaussianPDF, ENNReal.ofReal_le_one, gaussianPDFReal_def]
  refine (mul_le_mul (b := 1) (d := 1) (inv_le_one_of_one_le₀ ?_) (Real.exp_le_one_iff.2 ?_)
    (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  · rw [Real.one_le_sqrt, NNReal.coe_one, mul_one]
    linarith [Real.two_le_pi]
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- On a bounded interval the density of a standard normal variable is bounded from below. -/
theorem exists_mul_volume_le_gaussianReal (L : ℝ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c • volume.restrict (Icc (-L) L) ≤ gaussianReal 0 1 := by
  refine ⟨gaussianPDF 0 1 L, gaussianPDF_pos 0 one_ne_zero L,
    Measure.le_iff.2 fun s hs => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    gaussianReal_apply 0 one_ne_zero, ← setLIntegral_const]
  refine (setLIntegral_mono (measurable_gaussianPDF 0 1) fun x hx => ?_).trans
    (lintegral_mono_set inter_subset_left)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h : x ^ 2 ≤ L ^ 2 := sq_le_sq' hx.2.1 hx.2.2
  simp only [sub_zero]
  exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem measurable_abs_height : Measurable fun p : Ω × ℝ => |p.2| :=
  continuous_abs.measurable.comp measurable_snd

/-- The tail in the height (proof of Proposition 3.2): if `M ω h ≠ 0` only for `|h| ≤ Ψ ω`, then by
Cauchy–Schwarz `(E ∫_{|h| > L} M)² ≤ (E ∫ M²) · E[2 Ψ 1_{Ψ > L}]`. -/
theorem sq_lintegral_tail_le [SFinite P] {M : Ω × ℝ → ℝ≥0∞} (hM : Measurable M) {Ψ : Ω → ℝ}
    (hΨ : Measurable Ψ) (hsupp : ∀ ω h, M (ω, h) ≠ 0 → |h| ≤ Ψ ω) (L : ℝ) :
    (∫⁻ p in {p : Ω × ℝ | L < |p.2|}, M p ∂P.prod volume) ^ 2 ≤
      (∫⁻ p, M p ^ 2 ∂P.prod volume) *
        ∫⁻ ω, {ω | L < Ψ ω}.indicator (fun ω => ENNReal.ofReal (2 * Ψ ω)) ω ∂P := by
  set B : Set (Ω × ℝ) := {p | L < |p.2| ∧ |p.2| ≤ Ψ p.1} with hB
  have hBm : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_abs_height).inter
      (measurableSet_le measurable_abs_height (hΨ.comp measurable_fst))
  have h1 : ∫⁻ p in {p : Ω × ℝ | L < |p.2|}, M p ∂P.prod volume ≤
      ∫⁻ p, (M * B.indicator (1 : Ω × ℝ → ℝ≥0∞)) p ∂P.prod volume := by
    rw [← lintegral_indicator (measurableSet_lt measurable_const measurable_abs_height)]
    refine lintegral_mono fun p => ?_
    by_cases hp : L < |p.2|
    · rw [indicator_of_mem (show p ∈ {p : Ω × ℝ | L < |p.2|} from hp)]
      by_cases h0 : M p = 0
      · simp [h0]
      · have : p ∈ B := ⟨hp, hsupp p.1 p.2 h0⟩
        simp [this]
    · rw [indicator_of_notMem (show p ∉ {p : Ω × ℝ | L < |p.2|} from hp)]
      exact zero_le
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.prod volume) Real.HolderConjugate.two_two
    hM.aemeasurable ((measurable_one.indicator hBm).aemeasurable (μ := P.prod volume))
  have hind : ∫⁻ p, B.indicator (1 : Ω × ℝ → ℝ≥0∞) p ^ (2 : ℝ) ∂P.prod volume =
      (P.prod volume) B := by
    rw [← lintegral_indicator_one hBm]
    refine lintegral_congr fun p => ?_
    by_cases h : p ∈ B <;> simp [h]
  rw [hind] at cs
  have h2 : (P.prod volume) B ≤
      ∫⁻ ω, {ω | L < Ψ ω}.indicator (fun ω => ENNReal.ofReal (2 * Ψ ω)) ω ∂P := by
    rw [Measure.prod_apply hBm]
    refine lintegral_mono fun ω => ?_
    by_cases hω : L < Ψ ω
    · rw [indicator_of_mem (show ω ∈ {ω | L < Ψ ω} from hω)]
      refine (measure_mono (t := Icc (-Ψ ω) (Ψ ω)) fun x hx => abs_le.1 hx.2).trans_eq ?_
      rw [Real.volume_Icc]; congr 1; ring
    · have : Prod.mk ω ⁻¹' B = ∅ :=
        eq_empty_of_forall_notMem fun x hx => hω (lt_of_lt_of_le hx.1 hx.2)
      rw [this, measure_empty]
      exact zero_le
  have sq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ p in {p : Ω × ℝ | L < |p.2|}, M p ∂P.prod volume) ^ 2
      ≤ ((∫⁻ p, M p ^ (2 : ℝ) ∂P.prod volume) ^ (1 / 2 : ℝ) *
          (P.prod volume) B ^ (1 / 2 : ℝ)) ^ 2 := by gcongr; exact h1.trans cs
    _ = (∫⁻ p, M p ^ 2 ∂P.prod volume) * (P.prod volume) B := by
        rw [mul_pow, sq, sq]; simp only [ENNReal.rpow_two]
    _ ≤ _ := by gcongr

end PlanarASD.Tools
