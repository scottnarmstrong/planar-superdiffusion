module

public import PlanarASD.Defs.Particle
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import MarkovProcess.Kernel.KernelSemigroup
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Transition kernels with local fourth moments

Tool for the proof of Proposition 12.4. A family `T t` of Markov kernels of the plane with
`T 0 = id`, the Chapman-Kolmogorov identity and fourth moments of the increments which are bounded
locally in time and in the starting point is jointly measurable in time and starting point, so it
is a kernel semigroup in the sense of MarkovProcess.
-/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace PlanarASD.Process

/-- Fourth moments of the increments, locally in time and depending on the starting point. -/
@[expose] def LocalMoments (T : ℝ≥0 → Kernel Plane Plane) : Prop :=
  ∀ (x : Plane) (N : ℕ), ∃ M : ℝ≥0, ∀ s h : ℝ≥0, s + h ≤ N →
    ∫⁻ y, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(T h y) ∂(T s x) ≤ M * (h : ℝ≥0∞) ^ (2 : ℝ)

variable {T : ℝ≥0 → Kernel Plane Plane} [∀ t, IsMarkovKernel (T t)]

/-- The first moment of the distance under the two-time law. -/
theorem lintegral_edist_pair_le (x : Plane) (s h M : ℝ≥0)
    (hM : ∫⁻ y, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(T h y) ∂(T s x) ≤ M * (h : ℝ≥0∞) ^ (2 : ℝ)) :
    ∫⁻ p, edist p.1 p.2 ∂(T s x ⊗ₘ T h) ≤ (M * (h : ℝ≥0∞) ^ (2 : ℝ)) ^ (4 : ℝ)⁻¹ := by
  have hm : Measurable fun p : Plane × Plane => edist p.1 p.2 := by fun_prop
  have h4 : ∫⁻ p, edist p.1 p.2 ^ (4 : ℝ) ∂(T s x ⊗ₘ T h) ≤ M * (h : ℝ≥0∞) ^ (2 : ℝ) := by
    rw [Measure.lintegral_compProd (by fun_prop)]
    exact hM
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (T s x ⊗ₘ T h) hpq hm.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
    one_div] at hH
  exact hH.trans (ENNReal.rpow_le_rpow h4 (by norm_num))

/-- The bound of `lintegral_edist_pair_le` in real numbers. -/
theorem integral_dist_pair_le (x : Plane) (s h M : ℝ≥0)
    (hM : ∫⁻ y, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(T h y) ∂(T s x) ≤ M * (h : ℝ≥0∞) ^ (2 : ℝ)) :
    Integrable (fun p : Plane × Plane => dist p.1 p.2) (T s x ⊗ₘ T h) ∧
      ∫ p, dist p.1 p.2 ∂(T s x ⊗ₘ T h) ≤ ((M : ℝ) * (h : ℝ) ^ (2 : ℝ)) ^ (4 : ℝ)⁻¹ := by
  have hm : Measurable fun p : Plane × Plane => dist p.1 p.2 := by fun_prop
  have h1 := lintegral_edist_pair_le x s h M hM
  have htop : (M * (h : ℝ≥0∞) ^ (2 : ℝ)) ^ (4 : ℝ)⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top))
  have h2 : ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂(T s x ⊗ₘ T h) ≤
      (M * (h : ℝ≥0∞) ^ (2 : ℝ)) ^ (4 : ℝ)⁻¹ := by
    simpa only [edist_dist] using h1
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => dist_nonneg)]
    exact h2.trans_lt htop.lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => dist_nonneg)
      hm.aestronglyMeasurable]
    refine (ENNReal.toReal_mono htop h2).trans (le_of_eq ?_)
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
    simp only [ENNReal.coe_toReal]

/-- The expectation of a bounded Lipschitz function is Hölder continuous in time, locally. -/
private theorem dist_integral_le (hadd : ∀ s t, T (s + t) = T t ∘ₖ T s) (x : Plane)
    {N : ℕ} {M : ℝ≥0}
    (hM : ∀ s h : ℝ≥0, s + h ≤ N →
      ∫⁻ y, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(T h y) ∂(T s x) ≤ M * (h : ℝ≥0∞) ^ (2 : ℝ))
    {f : Plane → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ N) :
    dist (∫ y, f y ∂(T t x)) (∫ y, f y ∂(T s x)) ≤
      L * ((M : ℝ) * ((t - s : ℝ≥0) : ℝ) ^ (2 : ℝ)) ^ (4 : ℝ)⁻¹ := by
  set h := t - s with hh
  have hsh : s + h = t := add_tsub_cancel_of_le hst
  have hfm : Measurable f := hf.continuous.measurable
  have hbound := hM s h (hsh.le.trans ht)
  obtain ⟨hint, hle⟩ := integral_dist_pair_le x s h M hbound
  set ρ := T s x ⊗ₘ T h with hρ
  have h1 : ρ.map Prod.fst = T s x := by
    rw [← Measure.fst]
    exact Measure.fst_compProd _ _
  have h2 : ρ.map Prod.snd = T t x := by
    rw [← Measure.snd, hρ, Measure.snd_compProd, ← hsh, hadd, Kernel.comp_apply]
  have hf1 : Integrable (fun p : Plane × Plane => f p.1) ρ :=
    Integrable.of_bound (hfm.comp measurable_fst).aestronglyMeasurable C
      (Eventually.of_forall fun p => hC _)
  have hf2 : Integrable (fun p : Plane × Plane => f p.2) ρ :=
    Integrable.of_bound (hfm.comp measurable_snd).aestronglyMeasurable C
      (Eventually.of_forall fun p => hC _)
  rw [← h1, ← h2, integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable, dist_eq_norm,
    ← integral_sub hf2 hf1]
  refine (norm_integral_le_of_norm_le (hint.const_mul L) (Eventually.of_forall fun p => ?_)).trans
    ?_
  · rw [← dist_eq_norm, dist_comm p.1]
    exact hf.dist_le_mul _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle L.2

private theorem continuous_integral_time (hadd : ∀ s t, T (s + t) = T t ∘ₖ T s)
    (hmom : LocalMoments T) (x : Plane) {f : Plane → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) : Continuous fun t => ∫ y, f y ∂(T t x) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt t₀
  obtain ⟨M, hM⟩ := hmom x N
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  set g : ℝ≥0 → ℝ := fun t =>
    L * ((M : ℝ) * (dist t t₀) ^ (2 : ℝ)) ^ (4 : ℝ)⁻¹ with hg
  have hgc : Continuous g := by
    refine continuous_const.mul (Continuous.rpow_const ?_ fun _ => Or.inr (by norm_num))
    exact continuous_const.mul
      ((continuous_id.dist continuous_const).rpow_const fun _ => Or.inr (by norm_num))
  have hg0 : Tendsto g (𝓝 t₀) (𝓝 0) := by
    have h0 : g t₀ = 0 := by
      simp [hg, Real.zero_rpow]
    exact h0 ▸ hgc.tendsto t₀
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hg0
  filter_upwards [Iio_mem_nhds hN] with t ht
  rcases le_total t₀ t with h | h
  · refine (dist_integral_le hadd x hM hf hC h ht.le).trans (le_of_eq ?_)
    simp only [hg, NNReal.dist_eq, NNReal.coe_sub h,
      abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
  · rw [dist_comm]
    refine (dist_integral_le hadd x hM hf hC h hN.le).trans (le_of_eq ?_)
    simp only [hg]
    rw [dist_comm t]
    simp only [NNReal.dist_eq, NNReal.coe_sub h,
      abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]

/-- The transition probabilities are jointly measurable in time and starting point. -/
theorem measurable_kernel_uncurry (hadd : ∀ s t, T (s + t) = T t ∘ₖ T s)
    (hmom : LocalMoments T) : Measurable fun p : ℝ≥0 × Plane => T p.1 p.2 := by
  have : ∀ p : ℝ≥0 × Plane, IsProbabilityMeasure (T p.1 p.2) := fun p => inferInstance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {F : Set Plane | IsClosed F})
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_isClosed (α := Plane)))
    isPiSystem_isClosed
    fun F hF => ?_
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  set g : ℕ → Plane → ℝ≥0 := fun n => thickenedIndicator (hδ n) F with hg
  have hgm : ∀ n, Measurable fun y => (g n y : ℝ≥0∞) := fun n =>
    measurable_coe_nnreal_ennreal.comp (thickenedIndicator (hδ n) F).continuous.measurable
  have hstep : ∀ n, Measurable fun p : ℝ≥0 × Plane => ∫⁻ y, (g n y : ℝ≥0∞) ∂(T p.1 p.2) := by
    intro n
    set f : Plane → ℝ := fun y => (g n y : ℝ) with hfdef
    have hf : LipschitzWith (1 * (1 / (n + 1) : ℝ).toNNReal⁻¹) f :=
      (LipschitzWith.subtype_val _).comp (lipschitzWith_thickenedIndicator (hδ n) F)
    have hC : ∀ y, ‖f y‖ ≤ 1 := fun y => by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_coe.2 (thickenedIndicator_le_one (hδ n) F y)
    have hu : Measurable (Function.uncurry fun t x => ∫ y, f y ∂(T t x)) :=
      (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (u := fun (t : ℝ≥0) (x : Plane) => ∫ y, f y ∂(T t x))
        (fun x => continuous_integral_time hadd hmom x hf hC)
        (fun _ => hf.continuous.stronglyMeasurable.integral_kernel)).measurable
    have heq : (fun p : ℝ≥0 × Plane => ∫⁻ y, (g n y : ℝ≥0∞) ∂(T p.1 p.2)) =
        fun p => ENNReal.ofReal (∫ y, f y ∂(T p.1 p.2)) := by
      funext p
      have hi : Integrable f (T p.1 p.2) :=
        Integrable.of_bound hf.continuous.aestronglyMeasurable 1 (Eventually.of_forall hC)
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun _ => NNReal.coe_nonneg _)]
      simp only [hfdef, ENNReal.ofReal_coe_nnreal]
    rw [heq]
    exact ENNReal.measurable_ofReal.comp hu
  refine measurable_of_tendsto_metrizable hstep (tendsto_pi_nhds.2 fun p => ?_)
  exact tendsto_lintegral_thickenedIndicator_of_isClosed (T p.1 p.2) hF hδ
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- The kernel semigroup of MarkovProcess made of the kernels `T t`. -/
@[expose] def semigroup (h0 : T 0 = Kernel.id) (hadd : ∀ s t, T (s + t) = T t ∘ₖ T s)
    (hmom : LocalMoments T) : MarkovProcess.SubMarkovKernelSemigroup Plane where
  kernel := T
  measurable_kernel := measurable_kernel_uncurry hadd hmom
  kernel_zero := h0
  kernel_add := hadd
  isSubMarkovKernel _ _ := le_of_eq measure_univ

theorem isConservative_semigroup (h0 : T 0 = Kernel.id) (hadd : ∀ s t, T (s + t) = T t ∘ₖ T s)
    (hmom : LocalMoments T) : (semigroup h0 hadd hmom).IsConservative :=
  fun t x => show T t x univ = 1 from measure_univ

end PlanarASD.Process
