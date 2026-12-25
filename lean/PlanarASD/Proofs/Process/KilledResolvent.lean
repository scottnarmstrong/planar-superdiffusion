module

public import PlanarASD.Defs.Exit
import PlanarASD.Proofs.PDE.Spaces.Test
import PlanarASD.Proofs.Process.ExitTimes
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Killed expectations and resolvents

Tools for `DiffusionUnique.Stmt`, `GeneratorTimeForm.Stmt` and `ExitLaplace.Stmt` (§12.1):
measurability and bounds in time of `killedExpect`, the resolvent of the particle that is not
killed (`freeResolvent`) as the limit of the resolvents in large squares, and continuity in
time of `𝐄^x[f(X_t)]`.
-/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace PlanarASD.Process

variable {P : Kernel Plane Path} {U : Set Plane} {f : Plane → ℝ} {C lam : ℝ} {x : Plane}

/-- `∫₀^∞ e^{-λt} 𝐄^x[f(X_t)] dt`. -/
@[expose] noncomputable def freeResolvent (P : Kernel Plane Path) (lam : ℝ) (f : Plane → ℝ)
    (x : Plane) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ ω, f (ω t.toNNReal) ∂(P x)

theorem integrableOn_exp_neg_mul (hlam : 0 < lam) :
    IntegrableOn (fun t => Real.exp (-lam * t)) (Ioi 0) :=
  exp_neg_integrableOn_Ioi 0 hlam

theorem measurable_eval_time : Measurable fun q : ℝ × Path => q.2 q.1.toNNReal := by
  have h : Continuous fun q : ℝ × Path => q.2 q.1.toNNReal :=
    continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))
  exact h.measurable

theorem measurableSet_stays_time (hU : IsOpen U) :
    MeasurableSet {q : ℝ × Path | q.2 ∈ stays U q.1.toNNReal} := by
  have h : {q : ℝ × Path | q.2 ∈ stays U q.1.toNNReal} =
      {q : ℝ × Path | (q.1.toNNReal : ℝ≥0∞) < exitTime U q.2} := by
    ext q
    exact (lt_exitTime_iff hU).symm
  rw [h]
  exact measurableSet_lt (measurable_coe_nnreal_ennreal.comp
    (measurable_real_toNNReal.comp measurable_fst)) ((measurable_exitTime hU).comp measurable_snd)

theorem killedExpect_eq_integral_indicator (hU : IsOpen U) (t : ℝ≥0) :
    killedExpect P U t f x = ∫ ω, (stays U t).indicator (fun η => f (η t)) ω ∂(P x) :=
  (integral_indicator (measurableSet_stays hU t)).symm

theorem abs_killedExpect_le [IsMarkovKernel P] (hC : ∀ y, |f y| ≤ C) (t : ℝ≥0) :
    |killedExpect P U t f x| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine (norm_integral_le_of_norm_le_const (μ := (P x).restrict (stays U t)) (C := C)
    (f := fun ω => f (ω t)) (Eventually.of_forall fun ω => ?_)).trans ?_
  · exact hC _
  · have h1 : (((P x).restrict (stays U t)).real univ) ≤ 1 := by
      rw [measureReal_restrict_apply_univ]
      exact measureReal_le_one
    exact mul_le_of_le_one_right hC0 h1

theorem stronglyMeasurable_killedExpect [IsMarkovKernel P] (hU : IsOpen U) (hf : Measurable f) :
    StronglyMeasurable fun t : ℝ => killedExpect P U t.toNNReal f x := by
  have h : StronglyMeasurable fun q : ℝ × Path =>
      (stays U q.1.toNNReal).indicator (fun η => f (η q.1.toNNReal)) q.2 := by
    have h1 : (fun q : ℝ × Path =>
        (stays U q.1.toNNReal).indicator (fun η => f (η q.1.toNNReal)) q.2) =
        {q : ℝ × Path | q.2 ∈ stays U q.1.toNNReal}.indicator
          (fun q => f (q.2 q.1.toNNReal)) := rfl
    rw [h1]
    exact ((hf.comp measurable_eval_time).indicator
      (measurableSet_stays_time hU)).stronglyMeasurable
  simp only [killedExpect_eq_integral_indicator hU]
  exact h.integral_prod_right'

theorem integrableOn_killedResolvent [IsMarkovKernel P] (hU : IsOpen U) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) (hlam : 0 < lam) :
    IntegrableOn (fun t => Real.exp (-lam * t) * killedExpect P U t.toNNReal f x) (Ioi 0) :=
  (integrableOn_exp_neg_mul hlam).mul_bdd (c := C)
    (stronglyMeasurable_killedExpect hU hf).aestronglyMeasurable
    (Eventually.of_forall fun _ => abs_killedExpect_le hC _)

/-- A particle that starts outside `U` is killed at once. -/
theorem killedResolvent_eq_zero_of_notMem (hstart : ∀ᵐ ω ∂(P x), ω 0 = x) (hx : x ∉ U) :
    killedResolvent P U lam f x = 0 := by
  have h : ∀ t : ℝ≥0, killedExpect P U t f x = 0 := by
    intro t
    have h1 : (P x) (stays U t) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hstart] with ω hω h
      exact hx (hω ▸ h 0 bot_le)
    rw [killedExpect, Measure.restrict_eq_zero.2 h1, integral_zero_measure]
  simp only [killedResolvent, h, mul_zero, integral_zero]

theorem measurable_integral_time [IsMarkovKernel P] (hf : Measurable f) :
    StronglyMeasurable fun t : ℝ => ∫ ω, f (ω t.toNNReal) ∂(P x) := by
  have h : StronglyMeasurable fun q : ℝ × Path => f (q.2 q.1.toNNReal) :=
    (hf.comp measurable_eval_time).stronglyMeasurable
  exact h.integral_prod_right'

theorem abs_integral_eval_le [IsMarkovKernel P] (hC : ∀ y, |f y| ≤ C) (t : ℝ≥0) :
    |∫ ω, f (ω t) ∂(P x)| ≤ C := by
  refine (norm_integral_le_of_norm_le_const (μ := P x) (C := C) (f := fun ω => f (ω t))
    (Eventually.of_forall fun ω => hC (ω t))).trans ?_
  simp

/-- The resolvents in large squares converge to the free resolvent. -/
theorem tendsto_killedResolvent [IsMarkovKernel P] (hf : Measurable f) (hC : ∀ y, |f y| ≤ C)
    (hlam : 0 < lam) :
    Tendsto (fun n : ℕ => killedResolvent P (openSquare 0 n) lam f x) atTop
      (𝓝 (freeResolvent P lam f x)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hopen : ∀ n : ℕ, IsOpen (openSquare (0 : Plane) n) := fun n =>
    Spaces.isOpen_openSquare 0 n
  have hk : ∀ t : ℝ≥0, Tendsto (fun n : ℕ => killedExpect P (openSquare 0 n) t f x) atTop
      (𝓝 (∫ ω, f (ω t) ∂(P x))) := by
    intro t
    simp only [killedExpect_eq_integral_indicator (hopen _)]
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · exact ((hf.comp (ContinuousMap.measurable_eval t)).indicator
        (measurableSet_stays (hopen n) t)).aestronglyMeasurable
    · exact (norm_indicator_le_norm_self _ _).trans (hC _)
    · have h1 : ω ∈ ⋃ n : ℕ, stays (openSquare 0 n) t := by
        rw [iUnion_stays_openSquare]
        exact mem_univ ω
      obtain ⟨m, hm⟩ := mem_iUnion.1 h1
      refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn => ?_
      have hsub : openSquare (0 : Plane) m ⊆ openSquare 0 n := fun y hy i =>
        (hy i).trans_le (div_le_div_of_nonneg_right (Nat.cast_le.2 hn) zero_le_two)
      exact indicator_of_mem (stays_mono hsub t hm) _
  refine tendsto_integral_of_dominated_convergence (fun t => Real.exp (-lam * t) * C)
    (fun n => ?_) ((integrableOn_exp_neg_mul hlam).mul_const C)
    (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => (hk _).const_mul _)
  · exact (integrableOn_killedResolvent (hopen n) hf hC hlam).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (abs_killedExpect_le hC _) (Real.exp_pos _).le

theorem continuous_integral_eval [IsMarkovKernel P] (hf : Continuous f) (hC : ∀ y, |f y| ≤ C) :
    Continuous fun t : ℝ≥0 => ∫ ω, f (ω t) ∂(P x) := by
  refine continuous_of_dominated (bound := fun _ => C) (fun t => ?_)
    (fun t => Eventually.of_forall fun ω => hC _) (integrable_const _)
    (Eventually.of_forall fun ω => hf.comp ω.continuous)
  exact (hf.measurable.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable

end PlanarASD.Process
