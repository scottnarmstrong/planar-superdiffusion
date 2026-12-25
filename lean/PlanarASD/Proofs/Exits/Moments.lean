module

public import PlanarASD.Defs.Motion
public import PlanarASD.Proofs.Density.StreamTools
public import PlanarASD.Proofs.Main.MotionMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Layercake

/-! Moments from tails (proof of Proposition 3.7), and the law of the path averaged over the
stream. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- If `μ {f ≥ a} ≤ C (B/a)^{q+1}` for all `a > 0`, then `E f^q ≤ (1 + q C) B^q`. -/
theorem lintegral_rpow_le_of_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {q B C : ℝ}
    (hq : 0 < q) (hB : 0 < B) (hC : 0 ≤ C)
    (h : ∀ a : ℝ, 0 < a → μ {x | a ≤ f x} ≤ ENNReal.ofReal (C * (B / a) ^ (q + 1))) :
    ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ ≤ ENNReal.ofReal ((1 + q * C) * B ^ q) := by
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (Filter.Eventually.of_forall h0) hf.aemeasurable hq,
    ← Ioc_union_Ioi_eq_Ioi hB.le, lintegral_union measurableSet_Ioi
      (Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ a in Ioc 0 B, μ {x | a ≤ f x} * ENNReal.ofReal (a ^ (q - 1)) ≤
      ENNReal.ofReal (B ^ q / q) := by
    calc _ ≤ ∫⁻ a in Ioc 0 B, ENNReal.ofReal (a ^ (q - 1)) := by
          refine lintegral_mono fun a => ?_
          exact mul_le_of_le_one_left' prob_le_one
      _ = ENNReal.ofReal (∫ a in Ioc 0 B, a ^ (q - 1)) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).1
              (intervalIntegral.intervalIntegrable_rpow' (by linarith))
          · refine (ae_restrict_iff' measurableSet_Ioc).2
              (Filter.Eventually.of_forall fun a ha => ?_)
            exact Real.rpow_nonneg ha.1.le _
      _ ≤ _ := by
          rw [← intervalIntegral.integral_of_le hB.le, integral_rpow (Or.inl (by linarith))]
          simp [Real.zero_rpow hq.ne']
  have h2 : ∫⁻ a in Ioi B, μ {x | a ≤ f x} * ENNReal.ofReal (a ^ (q - 1)) ≤
      ENNReal.ofReal (C * B ^ q) := by
    have hi : IntegrableOn (fun a : ℝ => C * B ^ (q + 1) * a ^ (-2 : ℝ)) (Ioi B) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
    calc _ ≤ ∫⁻ a in Ioi B, ENNReal.ofReal (C * B ^ (q + 1) * a ^ (-2 : ℝ)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
          have ha0 : 0 < a := hB.trans ha
          refine (mul_le_mul_left (h a ha0) _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [Real.div_rpow hB.le ha0.le, mul_assoc, mul_assoc, div_mul_eq_mul_div, mul_div_assoc,
            ← Real.rpow_sub ha0]
          congr 3
          ring
      _ = ENNReal.ofReal (∫ a in Ioi B, C * B ^ (q + 1) * a ^ (-2 : ℝ)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi]
          refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun a ha => ?_)
          have ha0 : 0 < a := hB.trans ha
          change (0 : ℝ) ≤ C * B ^ (q + 1) * a ^ (-2 : ℝ)
          positivity
      _ = _ := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hB, Real.rpow_add hB,
            show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_one]
          congr 1
          field_simp
  refine (mul_le_mul_right (add_le_add h1 h2) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- The running maximum of the path. -/
noncomputable def runMax (t : ℝ≥0) (X : Path) : ℝ := ⨆ s : Iic t, ‖X s‖

theorem measurable_runMax (t : ℝ≥0) : Measurable (runMax t) := measurable_runningMax t

theorem runMax_nonneg (t : ℝ≥0) (X : Path) : 0 ≤ runMax t X :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem le_runMax {s t : ℝ≥0} (h : s ≤ t) (X : Path) : ‖X s‖ ≤ runMax t X :=
  le_ciSup (bddAbove_path X t) (⟨s, h⟩ : Iic t)

theorem runMax_mono {s t : ℝ≥0} (h : s ≤ t) (X : Path) : runMax s X ≤ runMax t X :=
  ciSup_le fun u => le_runMax (u.2.trans h) X

/-- The supremum is attained: the two forms of the exit event agree. -/
theorem reaches_zero_eq (ρ : ℝ) (t : ℝ≥0) : reaches 0 ρ t = {X | ρ ≤ runMax t X} := by
  ext X
  simp only [reaches, sub_zero, mem_ofPred_eq]
  refine ⟨fun ⟨s, hs, h⟩ => h.trans (le_runMax hs X), fun h => ?_⟩
  have hc : IsCompact (Iic t) := by rw [← Icc_bot]; exact isCompact_Icc
  obtain ⟨s, hs, hm⟩ := hc.exists_isMaxOn ⟨0, mem_Iic.2 (zero_le (a := t))⟩
    (f := fun s : ℝ≥0 => ‖X s‖) (by fun_prop)
  exact ⟨s, hs, h.trans (ciSup_le fun u => hm u.2)⟩

theorem maximal_eq (L : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) :
    maximal L p t = eLpNorm (runMax t) (ENNReal.ofReal p) (L 0) := by
  rw [maximal]; rfl

theorem maximal_mono_exponent (L : Kernel Plane Path) [IsMarkovKernel L] {p p' : ℝ} (h : p ≤ p')
    (t : ℝ≥0) : maximal L p t ≤ maximal L p' t := by
  rw [maximal_eq, maximal_eq]
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal h)

theorem lintegral_enorm_rpow_runMax (μ : Measure Path) {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    ∫⁻ X, ‖runMax t X‖ₑ ^ q ∂μ = ∫⁻ X, ENNReal.ofReal (runMax t X ^ q) ∂μ := by
  refine lintegral_congr fun X => ?_
  rw [Real.enorm_of_nonneg (runMax_nonneg t X),
    ENNReal.ofReal_rpow_of_nonneg (runMax_nonneg t X) hq.le]

/-- Moments of the running maximum, averaged over the stream, from the averaged tail. -/
theorem lintegral_runMax_le {Ω : Type} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {ν : ℝ} {ψ : Ω → C(Plane, ℝ)} {K : Kernel (C(Plane, ℝ) × Plane) Path}
    (hK : IsStreamKernel ν K) (hψ : Measurable ψ) (hs : ∀ᵐ ω ∂Pr, IsSublinear (ψ ω)) {T : ℝ≥0}
    {q B C : ℝ} (hq : 0 < q) (hB : 0 < B) (hC : 0 ≤ C)
    (h : ∀ a : ℝ, 0 < a → MeanProbLE Pr ν ψ 0 (fun _ => reaches 0 a T)
      (ENNReal.ofReal (C * (B / a) ^ (q + 1)))) :
    ∫⁻ ω, (∫⁻ X, ENNReal.ofReal (runMax T X ^ q) ∂(K (ψ ω, 0))) ∂Pr ≤
      ENNReal.ofReal ((1 + q * C) * B ^ q) := by
  have := hK.isMarkovKernel
  have hc : Measurable fun ω => (ψ ω, (0 : Plane)) := hψ.prodMk measurable_const
  have hm : Measurable fun X => ENNReal.ofReal (runMax T X ^ q) :=
    ((measurable_runMax T).pow_const q).ennreal_ofReal
  have e := Measure.lintegral_bind (m := Pr) (μ := K.comap _ hc) (Kernel.aemeasurable _)
    hm.aemeasurable
  simp only [Kernel.comap_apply] at e
  rw [← e]
  have : IsProbabilityMeasure (Pr.bind (K.comap _ hc)) :=
    inferInstanceAs (IsProbabilityMeasure (K.comap _ hc ∘ₘ Pr))
  refine lintegral_rpow_le_of_tail (measurable_runMax T) (runMax_nonneg T) hq hB hC fun a ha => ?_
  rw [← reaches_zero_eq, Measure.bind_apply (measurableSet_reaches 0 a T) (Kernel.aemeasurable _)]
  refine (h a ha (fun ω => streamLaw K (ψ ω)) ?_).2
  filter_upwards [hs] with ω hω using hK.isDiffusion _ hω

end PlanarASD
