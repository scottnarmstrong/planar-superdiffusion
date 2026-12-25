module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Standard normal vectors

Tools for Lemma 6.6: the law of a Gaussian vector
with a diagonal covariance matrix, densities of product measures, and Hölder's inequality with
weights whose sum is at most one. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD.Comparison

/-- The standard normal law on `ℝ^ι`. -/
@[expose] noncomputable def stdNormal (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdNormal ι) := by
  unfold stdNormal; infer_instance

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- A centred Gaussian vector with a diagonal covariance matrix has a product law. -/
theorem map_eq_pi_of_diagonal [DecidableEq ι] {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P)
    (h0 : ∀ i, ∫ ω, X ω i ∂P = 0) (v : ι → ℝ≥0)
    (hv : ∀ i j, ∫ ω, X ω i * X ω j ∂P = if i = j then (v i : ℝ) else 0) :
    P.map X = Measure.pi fun i => gaussianReal 0 (v i) := by
  have := hX.isProbabilityMeasure
  have hi : ∀ i, HasGaussianLaw (fun ω => X ω i) P := fun i => hX.eval i
  have hind : iIndepFun (fun i ω => X ω i) P := by
    refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero hX fun i j hij => ?_
    rw [covariance_eq_sub (hi i).memLp_two (hi j).memLp_two]
    have := hv i j
    simp only [hij, ite_false] at this
    simp [h0, this]
  have h := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hi i).aemeasurable).1 hind
  refine h.trans (congrArg _ (funext fun i => ?_))
  rw [(hi i).map_eq_gaussianReal, h0]
  congr 1
  rw [variance_of_integral_eq_zero (hi i).aemeasurable (h0 i)]
  have := hv i i
  simp only [ite_true] at this
  simp only [pow_two, this, Real.toNNReal_coe]

/-- The coordinates of a standard normal vector. -/
theorem stdNormal_hasGaussianLaw : HasGaussianLaw (fun y : ι → ℝ => y) (stdNormal ι) := by
  have h : iIndepFun (fun i (y : ι → ℝ) => y i) (stdNormal ι) :=
    iIndepFun_pi (X := fun _ : ι => id) fun _ => aemeasurable_id
  refine h.hasGaussianLaw fun i => ?_
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw.hasGaussianLaw

theorem stdNormal_integral_eval (i : ι) : ∫ y, y i ∂stdNormal ι = 0 := by
  have := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw
  exact this.integral_eq.trans integral_id_gaussianReal

theorem stdNormal_integral_mul [DecidableEq ι] (i j : ι) :
    ∫ y, y i * y j ∂stdNormal ι = if i = j then 1 else 0 := by
  have hl : ∀ i, HasLaw (fun y : ι → ℝ => y i) (gaussianReal 0 1) (stdNormal ι) :=
    fun i => (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw
  by_cases hij : i = j
  · subst hij
    have h := (hl i).variance_eq.trans (variance_id_gaussianReal (μ := 0) (v := 1))
    rw [variance_of_integral_eq_zero (hl i).aemeasurable (stdNormal_integral_eval i)] at h
    simpa [pow_two] using h
  · have h : iIndepFun (fun i (y : ι → ℝ) => y i) (stdNormal ι) :=
      iIndepFun_pi (X := fun _ : ι => id) fun _ => aemeasurable_id
    rw [(h.indepFun hij).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      stdNormal_integral_eval, zero_mul, ite_eq_right hij]

/-- The density of a product measure is the product of the densities. -/
theorem pi_withDensity (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity fun y => ∏ i, f i (y i) := by
  refine Measure.pi_eq fun s hs => ?_
  have h : iIndepFun (fun i (y : ι → ℝ) => (s i).indicator (f i) (y i)) (Measure.pi μ) :=
    iIndepFun_pi (X := fun i => (s i).indicator (f i))
      fun i => ((hf i).indicator (hs i)).aemeasurable
  have hm : ∀ i, Measurable fun y : ι → ℝ => (s i).indicator (f i) (y i) :=
    fun i => ((hf i).indicator (hs i)).comp (measurable_pi_apply i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : (Set.univ.pi s).indicator (fun y : ι → ℝ => ∏ i, f i (y i)) =
      fun y => ∏ i, (s i).indicator (f i) (y i) := by
    classical
    funext y
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hy i trivial) _).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [e, lintegral_prod_eq_prod_lintegral_of_indepFun _ _ h hm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval μ i).lintegral_comp ((hf i).indicator (hs i))

/-- Hölder's inequality on a probability space, with weights whose sum is at most one. -/
theorem lintegral_prod_rpow_le [IsProbabilityMeasure P] {κ : Type*} (s : Finset κ)
    {f : κ → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) P) {p : κ → ℝ}
    (hp : ∑ i ∈ s, p i ≤ 1) (hp0 : ∀ i ∈ s, 0 ≤ p i) :
    ∫⁻ ω, ∏ i ∈ s, f i ω ^ p i ∂P ≤ ∏ i ∈ s, (∫⁻ ω, f i ω ∂P) ^ p i := by
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := P) (Finset.insertNone s)
    (f := fun o => o.elim (fun _ => 1) f) (p := fun o => o.elim (1 - ∑ i ∈ s, p i) p) ?_ ?_ ?_
  · simpa [Finset.prod_insertNone] using h
  · intro o ho
    cases o with
    | none => exact aemeasurable_const
    | some i => exact hf i (by simpa using ho)
  · simp [Finset.sum_insertNone]
  · intro o ho
    cases o with
    | none => simpa using hp
    | some i => exact hp0 i (by simpa using ho)

end PlanarASD.Comparison
