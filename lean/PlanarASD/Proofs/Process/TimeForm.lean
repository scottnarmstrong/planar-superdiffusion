module

public import PlanarASD.Statements.Background.Process.KilledProcess
public import PlanarASD.Statements.Background.Process.SquareSemigroup
public import PlanarASD.Statements.Background.Process.Estimates
import PlanarASD.Proofs.PDE.Resolvent.Existence
import PlanarASD.Proofs.PDE.Spaces.Test
import PlanarASD.Proofs.Process.ExitTimes
import PlanarASD.Proofs.Process.KilledResolvent
import PlanarASD.Proofs.Process.Laplace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The Laplace form and the time form of the generator

Proof of `GeneratorTimeForm.Stmt` (Definition 12.1), from the continuous version of the semigroup in
a square, its Laplace transform and the bound of Nash.
-/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace Gradient BoundedContinuousFunction

namespace PlanarASD

namespace Process

variable {ν lam l : ℝ} {ψ f : Plane → ℝ} {z : Plane} {u : ℝ → Plane → ℝ}

private theorem memLp_of_bounded_square (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
    MemLp f 2 (volume.restrict (openSquare z l)) := by
  have := Spaces.isFiniteMeasure_openSquare z l
  obtain ⟨C, hC⟩ := hb
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

/-- The Laplace transform in time of a jointly continuous version of the semigroup is continuous in
the square, and it is the solution of the Dirichlet problem. -/
private theorem laplace_eq_solution (hR : EvolutionResolvent.Stmt) (hν : 0 < ν) (hlam : 0 < lam)
    (hψ : Continuous ψ) (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hu : IsDirichletEvolution ν ψ (openSquare z l) f u)
    (hc : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ openSquare z l)) {b : ℝ → ℝ}
    (hb : ∀ t, 0 < t → ∀ x ∈ openSquare z l, |u t x| ≤ b t)
    (hbi : IntegrableOn (fun t => Real.exp (-lam * t) * b t) (Ioi 0))
    {w : Plane → ℝ} (hw : IsDirichletSolution ν ψ (openSquare z l) lam f w) :
    ContinuousOn (fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * u t x) (openSquare z l) ∧
      w =ᵐ[volume.restrict (openSquare z l)]
        fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * u t x := by
  set U := openSquare z l with hU
  have hUo : IsOpen U := Spaces.isOpen_openSquare z l
  have hfin : IsFiniteMeasure (volume.restrict U) := Spaces.isFiniteMeasure_openSquare z l
  set v : Plane → ℝ := fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * u t x with hv
  have htime : ∀ x ∈ U, ContinuousOn (fun t => u t x) (Ioi 0) := fun x hx =>
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht, hx⟩
  have hspace : ∀ t, 0 < t → ContinuousOn (u t) U := fun t ht =>
    hc.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨ht, hx⟩
  have hbound : ∀ x ∈ U, ∀ t, 0 < t →
      ‖Real.exp (-lam * t) * u t x‖ ≤ Real.exp (-lam * t) * b t := by
    intro x hx t ht
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (hb t ht x hx) (Real.exp_pos _).le
  have hexp : Continuous fun t : ℝ => Real.exp (-lam * t) := by fun_prop
  have hvc : ContinuousOn v U := by
    refine continuousOn_of_dominated (bound := fun t => Real.exp (-lam * t) * b t)
      (fun x hx => ?_) (fun x hx => ?_) hbi ?_
    · exact (hexp.continuousOn.mul (htime x hx)).aestronglyMeasurable measurableSet_Ioi
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (hbound x hx))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      exact continuousOn_const.mul (hspace t ht)
  have hvb : ∀ x ∈ U, ‖v x‖ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * b t := fun x hx =>
    norm_integral_le_of_norm_le hbi
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (hbound x hx)))
  have hvL : MemLp v 2 (volume.restrict U) :=
    MemLp.of_bound (hvc.aestronglyMeasurable hUo.measurableSet) _
      (ae_restrict_of_forall_mem hUo.measurableSet hvb)
  have hwL : MemLp w 2 (volume.restrict U) := by
    obtain ⟨p, hp, -⟩ := hw
    exact hp.memLp
  set g : Plane → ℝ := fun x => w x - v x with hg
  have hgL : MemLp g 2 (volume.restrict U) := hwL.sub hvL
  have h1 := (hR ν lam l ψ f g w u z hν hlam hψ hf hgL hu hw).2
  -- Fubini for the transform of `u`
  set F : Plane → ℝ → ℝ := fun x t => g x * (Real.exp (-lam * t) * u t x) with hF
  have hFm : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict U).prod (volume.restrict (Ioi 0))) := by
    have h2 : AEStronglyMeasurable (fun q : Plane × ℝ => Real.exp (-lam * q.2) * u q.2 q.1)
        ((volume.restrict U).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (hUo.measurableSet.prod measurableSet_Ioi)
      exact (hexp.comp continuous_snd).continuousOn.mul
        (hc.comp continuous_swap.continuousOn fun q hq => ⟨hq.2, hq.1⟩)
    exact hgL.aestronglyMeasurable.comp_fst.mul h2
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict U).prod (volume.restrict (Ioi 0))) := by
    have hgi : Integrable g (volume.restrict U) := hgL.integrable one_le_two
    refine Integrable.mono' (hgi.norm.mul_prod hbi) hFm ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (hUo.measurableSet.prod measurableSet_Ioi) fun q hq => ?_
    change ‖g q.1 * (Real.exp (-lam * q.2) * u q.2 q.1)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound _ hq.1 _ hq.2) (norm_nonneg _)
  have h3 : ∫ x in U, g x * v x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ x in U, g x * u t x := by
    have h4 : ∫ x in U, g x * v x = ∫ x in U, ∫ t in Ioi (0 : ℝ), F x t :=
      integral_congr_ae (Eventually.of_forall fun x => (integral_const_mul _ _).symm)
    rw [h4, integral_integral_swap hFi]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change ∫ x in U, F x t = Real.exp (-lam * t) * ∫ x in U, g x * u t x
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)
  rw [← h3] at h1
  refine ⟨hvc, ?_⟩
  have hi1 : Integrable (fun x => g x * w x) (volume.restrict U) := hgL.integrable_mul hwL
  have hi2 : Integrable (fun x => g x * v x) (volume.restrict U) := hgL.integrable_mul hvL
  have h5 : ∫ x in U, g x ^ 2 = 0 := by
    have h6 : ∫ x in U, g x ^ 2 = (∫ x in U, g x * w x) - ∫ x in U, g x * v x := by
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hg]
      ring
    rw [h6, h1, sub_self]
  have h7 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (g x))
    hgL.integrable_sq).1 h5
  filter_upwards [h7] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

/-- A function that is bounded almost everywhere in an open set and continuous there is bounded
everywhere in it. -/
private theorem abs_le_of_essSup {U : Set Plane} (hU : IsOpen U) {g : Plane → ℝ}
    (hg : ContinuousOn g U) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm g ⊤ (volume.restrict U) ≤ ENNReal.ofReal M) {x : Plane} (hx : x ∈ U) :
    |g x| ≤ M := by
  have h1 : (fun y => min |g y| M) =ᵐ[volume.restrict U] fun y => |g y| := by
    have h2 : ∀ᵐ y ∂(volume.restrict U), ‖g y‖ₑ ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top (hg.aestronglyMeasurable hU.measurableSet)] at h
      filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume.restrict U)] with y hy
      exact hy.trans h
    filter_upwards [h2] with y hy
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM] at hy
    exact min_eq_left hy
  have h3 : min |g x| M = |g x| :=
    Measure.eqOn_open_of_ae_eq h1 hU (hg.abs.inf continuousOn_const) hg.abs hx
  rw [← h3]
  exact min_le_right _ _

private theorem bound_of_nash {C : ℝ} (hC : 0 < C)
    (hN : ∀ (ν l t : ℝ) (ψ f : Plane → ℝ) (u : ℝ → Plane → ℝ) (z : Plane), 0 < ν →
      0 < t → Continuous ψ → MemLp f 2 (volume.restrict (openSquare z l)) →
      IsDirichletEvolution ν ψ (openSquare z l) f u →
      eLpNorm (u t) ⊤ (volume.restrict (openSquare z l)) ≤
        ENNReal.ofReal (C * (ν * t) ^ (-(1 / 2) : ℝ)) *
          eLpNorm f 2 (volume.restrict (openSquare z l)))
    (hν : 0 < ν) (hψ : Continuous ψ) (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hu : IsDirichletEvolution ν ψ (openSquare z l) f u)
    (hc : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ openSquare z l)) {t : ℝ} (ht : 0 < t)
    {x : Plane} (hx : x ∈ openSquare z l) :
    |u t x| ≤ C * (ν * t) ^ (-(1 / 2) : ℝ) *
      (eLpNorm f 2 (volume.restrict (openSquare z l))).toReal := by
  have hUo : IsOpen (openSquare z l) := Spaces.isOpen_openSquare z l
  have h0 : 0 ≤ C * (ν * t) ^ (-(1 / 2) : ℝ) :=
    mul_nonneg hC.le (Real.rpow_nonneg (mul_nonneg hν.le ht.le) _)
  refine abs_le_of_essSup hUo
    (hc.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨ht, hy⟩)
    (mul_nonneg h0 ENNReal.toReal_nonneg) ?_ hx
  rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
  exact hN ν l t ψ f u z hν ht hψ hf hu

private theorem integrableOn_nash (hν : 0 < ν) (hlam : 0 < lam) (A B : ℝ) :
    IntegrableOn (fun t => Real.exp (-lam * t) * (A * (ν * t) ^ (-(1 / 2) : ℝ) * B)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (b := lam)
    (by norm_num) one_pos hlam
  have h1 := h.const_mul (A * ν ^ (-(1 / 2) : ℝ) * B)
  refine IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]
  rw [Real.mul_rpow hν.le (le_of_lt ht)]
  ring

/-- The right continuity in time of the killed expectation of a continuous function. -/
private theorem tendsto_killedExpect_right {P : Kernel Plane Path} [IsMarkovKernel P]
    {U : Set Plane} (hU : IsOpen U) (h : Plane →ᵇ ℝ) (x : Plane) (t : ℝ≥0)
    {s : ℕ → ℝ≥0} (hs : Tendsto s atTop (𝓝 t)) (hts : ∀ n, t ≤ s n) :
    Tendsto (fun n => killedExpect P U (s n) h x) atTop (𝓝 (killedExpect P U t h x)) := by
  simp only [killedExpect_eq_integral_indicator hU]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖h‖) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · exact ((h.continuous.measurable.comp (ContinuousMap.measurable_eval (s n))).indicator
      (measurableSet_stays hU (s n))).aestronglyMeasurable
  · exact (norm_indicator_le_norm_self _ _).trans (h.norm_coe_le_norm _)
  · by_cases hω : ω ∈ stays U t
    · have h1 : ∀ᶠ n in atTop, ω ∈ stays U (s n) := by
        have h2 : (t : ℝ≥0∞) < exitTime U ω := (lt_exitTime_iff hU).2 hω
        have h3 : Tendsto (fun n => (s n : ℝ≥0∞)) atTop (𝓝 (t : ℝ≥0∞)) :=
          ENNReal.tendsto_coe.2 hs
        filter_upwards [h3.eventually_lt_const h2] with n hn
        exact (lt_exitTime_iff hU).1 hn
      rw [indicator_of_mem hω]
      refine ((h.continuous.comp ω.continuous).continuousAt.tendsto.comp hs).congr' ?_
      filter_upwards [h1] with n hn
      exact (indicator_of_mem (f := fun η : Path => h (η (s n))) hn).symm
    · rw [indicator_of_notMem hω]
      refine tendsto_const_nhds.congr fun n => ?_
      exact (indicator_of_notMem (fun h' => hω (stays_anti_time U (hts n) h')) _).symm

/-- The time form of the generator from its Laplace form. -/
private theorem time_of_laplace (hV : EvolutionContinuousVersion.Stmt)
    (hR : EvolutionResolvent.Stmt) (hN : EvolutionNash.Stmt) {P : Kernel Plane Path}
    [IsMarkovKernel P] (hν : 0 < ν) (hψ : Continuous ψ) (hstart : ∀ x, ∀ᵐ ω ∂(P x), ω 0 = x)
    (hgen : HasGenerator ν ψ P) : HasGeneratorTime ν ψ P := by
  intro z l hl f hf hfb
  obtain ⟨C, hC, hN⟩ := hN
  set U := openSquare z l with hUdef
  have hUo : IsOpen U := Spaces.isOpen_openSquare z l
  have hfin : IsFiniteMeasure (volume.restrict U) := Spaces.isFiniteMeasure_openSquare z l
  -- the continuous version, and its pointwise bound
  have hver : ∀ g : Plane → ℝ, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
      ∃ u, IsDirichletEvolution ν ψ U g u ∧ ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ U) :=
    fun g hg hgb => hV ν l ψ g z hν hψ hl hg hgb
  have hnash : ∀ (g : Plane → ℝ) (u : ℝ → Plane → ℝ), MemLp g 2 (volume.restrict U) →
      IsDirichletEvolution ν ψ U g u → ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ U) →
      ∀ t, 0 < t → ∀ x ∈ U, |u t x| ≤ C * (ν * t) ^ (-(1 / 2) : ℝ) *
        (eLpNorm g 2 (volume.restrict U)).toReal :=
    fun g u hg hu hc t ht x hx => bound_of_nash hC hN hν hψ hg hu hc ht hx
  -- equality for almost every time, at every point
  have hae : ∀ g : Plane → ℝ, Measurable g → (∃ M, ∀ x, |g x| ≤ M) → ∀ u,
      IsDirichletEvolution ν ψ U g u → ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ U) →
      ∀ x ∈ U, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        killedExpect P U t.toNNReal g x = u t x := by
    intro g hg hgb u hu hc x hx
    have hgL : MemLp g 2 (volume.restrict U) := memLp_of_bounded_square hg hgb
    obtain ⟨M, hM⟩ := hgb
    set N : ℝ := (eLpNorm g 2 (volume.restrict U)).toReal with hNdef
    have hres : ∀ lam : ℝ, 0 < lam → killedResolvent P U lam g x =
        ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * u t x := by
      intro lam hlam
      obtain ⟨hcont, hsol⟩ := hgen z l hl lam hlam g hg ⟨M, hM⟩
      obtain ⟨hvc, heq⟩ := laplace_eq_solution hR hν hlam hψ hgL hu hc
        (hnash g u hgL hu hc) (integrableOn_nash hν hlam C N) hsol
      exact Measure.eqOn_open_of_ae_eq heq hUo hcont hvc hx
    have huint : ∀ lam : ℝ, 0 < lam →
        IntegrableOn (fun t => Real.exp (-lam * t) * u t x) (Ioi 0) := by
      intro lam hlam
      refine Integrable.mono' (integrableOn_nash hν hlam C N) ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        have hexp : Continuous fun t : ℝ => Real.exp (-lam * t) := by fun_prop
        exact hexp.continuousOn.mul (hc.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht => ⟨ht, hx⟩)
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
        exact mul_le_mul_of_nonneg_left (hnash g u hgL hu hc t ht x hx) (Real.exp_pos _).le
    have hEint := fun lam (hlam : 0 < lam) =>
      integrableOn_killedResolvent (P := P) (x := x) hUo hg hM hlam
    have h0 := ae_eq_zero_of_laplace (g := fun t => killedExpect P U t.toNNReal g x - u t x)
      (by
        have h := (hEint 1 one_pos).sub (huint 1 one_pos)
        refine h.congr (Eventually.of_forall fun t => ?_)
        simp only [Pi.sub_apply, neg_mul, one_mul, mul_sub])
      fun lam hlam => by
        have hlam0 : 0 < lam := one_pos.trans_le hlam
        simp only [mul_sub]
        rw [integral_sub (hEint lam hlam0) (huint lam hlam0)]
        exact sub_eq_zero.2 (hres lam hlam0)
    filter_upwards [h0] with t ht
    exact sub_eq_zero.1 ht
  -- equality at every positive time for continuous functions
  have hcontf : ∀ (h : Plane →ᵇ ℝ) (u : ℝ → Plane → ℝ), IsDirichletEvolution ν ψ U h u →
      ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ U) → ∀ t, 0 < t → ∀ x ∈ U,
      killedExpect P U t.toNNReal h x = u t x := by
    intro h u hu hc t ht x hx
    have h1 := hae h h.continuous.measurable ⟨‖h‖, h.norm_coe_le_norm⟩ u hu hc x hx
    have h2 : ∀ n : ℕ, ∃ s ∈ Ioo t (t + 1 / (n + 1)),
        killedExpect P U s.toNNReal h x = u s x := by
      intro n
      have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
      by_contra hne
      push Not at hne
      have h3 : volume.restrict (Ioi (0 : ℝ)) (Ioo t (t + 1 / (n + 1))) = 0 :=
        measure_mono_null (fun s hs => hne s hs) (ae_iff.1 h1)
      have h4 : Ioo t (t + 1 / (n + 1)) ∩ Ioi 0 = Ioo t (t + 1 / (n + 1)) :=
        inter_eq_left.2 fun s (hs : s ∈ Ioo t (t + 1 / (n + 1))) => mem_Ioi.2 (ht.trans hs.1)
      rw [Measure.restrict_apply measurableSet_Ioo, h4, Real.volume_Ioo,
        ENNReal.ofReal_eq_zero] at h3
      linarith
    choose s hs hsu using h2
    have hst : Tendsto s atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (g := fun _ => t) (h := fun n : ℕ => t + 1 / (n + 1)) ?_ (fun n => (hs n).1.le)
        fun n => (hs n).2.le
      simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have h4 := tendsto_killedExpect_right (P := P) hUo h x t.toNNReal
      ((continuous_real_toNNReal.tendsto t).comp hst)
      (fun n => Real.toNNReal_le_toNNReal (hs n).1.le)
    have h5 : Tendsto (fun n => u (s n) x) atTop (𝓝 (u t x)) := by
      have h6 : ContinuousAt (fun r => u r x) t :=
        (hc.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r (hr : r ∈ Ioi (0 : ℝ)) => ⟨hr, hx⟩).continuousAt (Ioi_mem_nhds ht)
      exact h6.tendsto.comp hst
    exact tendsto_nhds_unique (h4.congr fun n => hsu n) h5
  -- the pointwise bound by the `L²` norm for bounded measurable functions
  have hL2 : ∀ F : Plane → ℝ, Measurable F → (∃ M, ∀ x, |F x| ≤ M) → ∀ t, 0 < t → ∀ x ∈ U,
      |killedExpect P U t.toNNReal F x| ≤ C * (ν * t) ^ (-(1 / 2) : ℝ) *
        (eLpNorm F 2 (volume.restrict U)).toReal := by
    intro F hF hFb t ht x hx
    obtain ⟨M, hM⟩ := hFb
    set μ : Measure Plane :=
      ((P x).restrict (stays U t.toNNReal)).map (fun ω => ω t.toNNReal) with hμ
    have hev : Measurable fun ω : Path => ω t.toNNReal := ContinuousMap.measurable_eval _
    have hEμ : ∀ g : Plane → ℝ, Measurable g → killedExpect P U t.toNNReal g x = ∫ y, g y ∂μ :=
      fun g hg => (integral_map hev.aemeasurable hg.aestronglyMeasurable).symm
    set ρ := μ + volume.restrict U with hρ
    have hFρ : MemLp F 2 ρ := MemLp.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM)
    have happ : ∀ n : ℕ, ∃ h : Plane →ᵇ ℝ,
        eLpNorm (F - ⇑h) 2 ρ ≤ ENNReal.ofReal (1 / (n + 1)) ∧ MemLp h 2 ρ := fun n =>
      hFρ.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofNat_ne_top
        (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
    choose h hh hhL using happ
    have hlim : Tendsto (fun n => eLpNorm (F - ⇑(h n)) 2 ρ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n : ℕ => ENNReal.ofReal (1 / (n + 1))) ?_ (fun _ => bot_le) hh
      simpa using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hμρ : μ ≤ ρ := Measure.le_add_right le_rfl
    have hvρ : volume.restrict U ≤ ρ := Measure.le_add_left le_rfl
    have h1 : Tendsto (fun n => ∫ y, h n y ∂μ) atTop (𝓝 (∫ y, F y ∂μ)) := by
      refine tendsto_integral_of_L1' F (Eventually.of_forall fun n =>
        Integrable.of_bound (h n).continuous.aestronglyMeasurable ‖h n‖
          (Eventually.of_forall (h n).norm_coe_le_norm)) ?_
      have h3 : Tendsto (fun n => eLpNorm (F - ⇑(h n)) 2 ρ *
          μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
        have h4 := ENNReal.Tendsto.mul_const
          (b := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) hlim
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
        rwa [zero_mul] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
        (fun _ => bot_le) fun n => ?_
      have h5 : AEStronglyMeasurable (F - ⇑(h n)) μ :=
        hF.aestronglyMeasurable.sub (h n).continuous.aestronglyMeasurable
      rw [eLpNorm_sub_comm]
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two h5).trans ?_
      exact mul_le_mul_left (eLpNorm_mono_measure _ hμρ) _
    have h6 : Tendsto (fun n => (eLpNorm (h n) 2 (volume.restrict U)).toReal) atTop
        (𝓝 (eLpNorm F 2 (volume.restrict U)).toReal) := by
      have hFv : MemLp F 2 (volume.restrict U) := hFρ.mono_measure hvρ
      have h7 : ∀ n, MemLp (h n) 2 (volume.restrict U) := fun n => (hhL n).mono_measure hvρ
      have h8 : Tendsto (fun n => (h7 n).toLp (h n)) atTop (𝓝 (hFv.toLp F)) := by
        refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => ⇑(h n)) h7 F hFv).2 ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun _ => bot_le) fun n => ?_
        rw [eLpNorm_sub_comm]
        exact eLpNorm_mono_measure _ hvρ
      simpa only [Lp.norm_toLp] using h8.norm
    have h9 : ∀ n, |∫ y, h n y ∂μ| ≤ C * (ν * t) ^ (-(1 / 2) : ℝ) *
        (eLpNorm (h n) 2 (volume.restrict U)).toReal := by
      intro n
      obtain ⟨u, hu, hc⟩ := hver (h n) (h n).continuous.measurable
        ⟨‖h n‖, (h n).norm_coe_le_norm⟩
      rw [← hEμ _ (h n).continuous.measurable, hcontf (h n) u hu hc t ht x hx]
      exact hnash (h n) u ((hhL n).mono_measure hvρ) hu hc t ht x hx
    rw [hEμ F hF]
    exact le_of_tendsto_of_tendsto' h1.abs (h6.const_mul _) h9
  -- conclusion
  have hfL : MemLp f 2 (volume.restrict U) := memLp_of_bounded_square hf hfb
  obtain ⟨u, hu, hc⟩ := hver f hf hfb
  have hmain : ∀ t, 0 < t → ∀ x ∈ U, killedExpect P U t.toNNReal f x = u t x := by
    have hEc : ContinuousOn (fun q : ℝ × Plane => killedExpect P U q.1.toNNReal f q.2)
        (Ioi 0 ×ˢ U) := by
      obtain ⟨M, hM⟩ := hfb
      have happ : ∀ n : ℕ, ∃ h : Plane →ᵇ ℝ,
          eLpNorm (f - ⇑h) 2 (volume.restrict U) ≤ ENNReal.ofReal (1 / (n + 1)) ∧
          MemLp h 2 (volume.restrict U) := fun n =>
        hfL.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofNat_ne_top
          (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
      choose h hh hhL using happ
      choose v hv hvc using fun n => hver (h n) (h n).continuous.measurable
        ⟨‖h n‖, (h n).norm_coe_le_norm⟩
      have hdiff : ∀ n, ∀ t, 0 < t → ∀ x ∈ U,
          |killedExpect P U t.toNNReal f x - v n t x| ≤
            C * (ν * t) ^ (-(1 / 2) : ℝ) * (1 / (n + 1)) := by
        intro n t ht x hx
        have hhm : Measurable (h n) := (h n).continuous.measurable
        have hbd : ∀ y, |f y - h n y| ≤ M + ‖h n‖ := fun y =>
          (abs_sub _ _).trans (add_le_add (hM y) ((h n).norm_coe_le_norm y))
        have h1 := hL2 (fun y => f y - h n y) (hf.sub hhm) ⟨_, hbd⟩ t ht x hx
        have h2 : killedExpect P U t.toNNReal (fun y => f y - h n y) x =
            killedExpect P U t.toNNReal f x - killedExpect P U t.toNNReal (h n) x := by
          have hev : Measurable fun ω : Path => ω t.toNNReal := ContinuousMap.measurable_eval _
          refine integral_sub ?_ ?_
          · exact (Integrable.of_bound (hf.comp hev).aestronglyMeasurable M
              (Eventually.of_forall fun ω => hM _)).integrableOn
          · exact (Integrable.of_bound (hhm.comp hev).aestronglyMeasurable ‖h n‖
              (Eventually.of_forall fun ω => (h n).norm_coe_le_norm _)).integrableOn
        rw [h2, hcontf (h n) (v n) (hv n) (hvc n) t ht x hx] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg hC.le (Real.rpow_nonneg (mul_nonneg hν.le ht.le) _)))
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hh n)
      have hlu : TendstoLocallyUniformlyOn (fun n => Function.uncurry (v n))
          (fun q : ℝ × Plane => killedExpect P U q.1.toNNReal f q.2) atTop (Ioi 0 ×ˢ U) := by
        refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε q hq => ?_
        have hq1 : 0 < q.1 := hq.1
        set K : ℝ := C * (ν * (q.1 / 2)) ^ (-(1 / 2) : ℝ) with hK
        have hK0 : 0 ≤ K := mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
        refine ⟨(Ioi (q.1 / 2) ×ˢ univ) ∩ (Ioi 0 ×ˢ U), ?_, ?_⟩
        · refine inter_mem (mem_nhdsWithin_of_mem_nhds ?_) self_mem_nhdsWithin
          exact prod_mem_nhds (Ioi_mem_nhds (half_lt_self hq1)) univ_mem
        · have h3 : Tendsto (fun n : ℕ => K * (1 / (n + 1))) atTop (𝓝 0) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
          filter_upwards [h3.eventually_lt_const hε] with n hn r hr
          have hr1 : 0 < r.1 := hr.2.1
          rw [Real.dist_eq]
          refine (hdiff n r.1 hr1 r.2 hr.2.2).trans_lt (lt_of_le_of_lt ?_ hn)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (by positivity)
          exact Real.rpow_le_rpow_of_nonpos (by positivity)
            (mul_le_mul_of_nonneg_left (le_of_lt hr.1.1) hν.le) (by norm_num)
      exact hlu.continuousOn (Frequently.of_forall hvc)
    have hprod : ∀ᵐ q ∂((volume.restrict U).prod (volume.restrict (Ioi (0 : ℝ)))),
        killedExpect P U q.2.toNNReal f q.1 = u q.2 q.1 := by
      have hswap : ∀ (F : ℝ × Plane → ℝ), ContinuousOn F (Ioi 0 ×ˢ U) →
          AEStronglyMeasurable (fun q : Plane × ℝ => F (q.2, q.1))
            ((volume.restrict U).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        intro F hF
        rw [Measure.prod_restrict]
        exact ContinuousOn.aestronglyMeasurable
          (hF.comp continuous_swap.continuousOn fun q hq => ⟨hq.2, hq.1⟩)
          (hUo.measurableSet.prod measurableSet_Ioi)
      have h1 := hswap _ hEc
      have h2 := hswap _ hc
      have h3 : ∀ᵐ x ∂(volume.restrict U), ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          killedExpect P U t.toNNReal f x = u t x :=
        ae_restrict_of_forall_mem hUo.measurableSet fun x hx => hae f hf hfb u hu hc x hx
      have h4 : (fun q : Plane × ℝ => killedExpect P U q.2.toNNReal f q.1)
          =ᵐ[(volume.restrict U).prod (volume.restrict (Ioi (0 : ℝ)))] fun q => u q.2 q.1 := by
        have h5 := (h1.sub h2)
        have h6 : ∀ᵐ q ∂((volume.restrict U).prod (volume.restrict (Ioi (0 : ℝ)))),
            h5.mk _ q = 0 := by
          refine (Measure.ae_prod_iff_ae_ae
            (h5.stronglyMeasurable_mk.measurable (measurableSet_singleton 0))).2 ?_
          have h7 := Measure.ae_ae_of_ae_prod h5.ae_eq_mk
          filter_upwards [h3, h7] with x hx hx'
          filter_upwards [hx, hx'] with t ht ht'
          rw [← ht']
          exact sub_eq_zero.2 ht
        filter_upwards [h6, h5.ae_eq_mk] with q hq hq'
        exact sub_eq_zero.1 (hq'.trans hq)
      exact h4
    intro t ht x hx
    have h8 : EqOn (fun q : ℝ × Plane => killedExpect P U q.1.toNNReal f q.2)
        (Function.uncurry u) (Ioi 0 ×ˢ U) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_Ioi.prod hUo) hEc hc
      have h9 : ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict U)),
          killedExpect P U q.1.toNNReal f q.2 = u q.1 q.2 := by
        have h10 := (Measure.measurePreserving_swap (μ := volume.restrict (Ioi (0 : ℝ)))
          (ν := volume.restrict U)).quasiMeasurePreserving.ae hprod
        exact h10
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h9
    exact h8 (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ U from ⟨ht, hx⟩)
  refine ⟨hc.congr fun q hq => hmain q.1 hq.1 q.2 hq.2, ?_⟩
  obtain ⟨p, hp⟩ := hu
  have heq : ∀ t, 0 ≤ t → killedExpect P U t.toNNReal f =ᵐ[volume.restrict U] u t := by
    intro t ht
    rcases ht.lt_or_eq with ht | rfl
    · exact ae_restrict_of_forall_mem hUo.measurableSet fun x hx => hmain t ht x hx
    have h0 : killedExpect P U (0 : ℝ).toNNReal f =ᵐ[volume.restrict U] f := by
      refine ae_restrict_of_forall_mem hUo.measurableSet fun x hx => ?_
      have h1 : ∀ᵐ ω ∂(P x), ω ∈ stays U 0 := by
        filter_upwards [hstart x] with ω hω s hs
        rw [nonpos_iff_eq_zero.1 hs, hω]
        exact hx
      have h2 : ∀ᵐ ω ∂(P x), f (ω 0) = f x := by
        filter_upwards [hstart x] with ω hω
        rw [hω]
      change ∫ ω in stays U (0 : ℝ).toNNReal, f (ω (0 : ℝ).toNNReal) ∂(P x) = f x
      rw [Real.toNNReal_zero, Measure.restrict_eq_self_of_ae_mem h1, integral_congr_ae h2,
        integral_const, probReal_univ, one_smul]
    have h3 : u 0 =ᵐ[volume.restrict U] f := by
      have hu0 := hp.memLp 0 le_rfl
      have h4 : ∀ᵐ x ∂volume, x ∈ U → u 0 x - f x = 0 := by
        refine hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          (IntegrableOn.locallyIntegrableOn
            (show IntegrableOn (u 0 - f) U volume from (hu0.sub hfL).integrable one_le_two))
          fun g hg hgc hgs => ?_
        have hgt : IsTest U g := ⟨hg, hgc, hgs⟩
        have h5 := hp.eqn g hgt 0 le_rfl
        rw [Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero] at h5
        have hgL : MemLp g 2 (volume.restrict U) := hgt.memLp 2 _
        have h6 : ∫ x in U, g x • (u 0 x - f x) = 0 := by
          have h9 : ∀ x, g x • (u 0 x - f x) = u 0 x * g x - f x * g x := fun x => by
            rw [smul_eq_mul]
            ring
          simp only [h9]
          have h7 : Integrable (fun x => u 0 x * g x) (volume.restrict U) := hu0.integrable_mul hgL
          have h8 : Integrable (fun x => f x * g x) (volume.restrict U) := hfL.integrable_mul hgL
          rw [integral_sub h7 h8, h5, sub_self]
        rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_] at h6
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hgs h)), zero_smul]
      filter_upwards [(ae_restrict_iff' hUo.measurableSet).2 h4] with x hx
      exact sub_eq_zero.1 hx
    exact h0.trans h3.symm
  refine ⟨p, fun t ht => (hp.memLp t ht).ae_eq (heq t ht).symm, hp.gradMeasurable, ?_,
    hp.gradSq, fun φ hφ t ht => ?_⟩
  · filter_upwards [hp.isH10, ae_restrict_mem measurableSet_Ioi] with t h ht
    exact Resolvent.isH10_congr h (heq t (le_of_lt ht)).symm EventuallyEq.rfl
  · rw [← hp.eqn φ hφ t ht]
    refine integral_congr_ae ?_
    filter_upwards [heq t ht] with x hx
    rw [hx]

/-- The Laplace form of the generator from its time form. -/
private theorem laplace_of_time (hR : EvolutionResolvent.Stmt) {P : Kernel Plane Path}
    [IsMarkovKernel P] (hν : 0 < ν) (hψ : Continuous ψ) (hgen : HasGeneratorTime ν ψ P) :
    HasGenerator ν ψ P := by
  intro z l hl lam hlam f hf hfb
  set U := openSquare z l with hUdef
  have hUo : IsOpen U := Spaces.isOpen_openSquare z l
  have hfL : MemLp f 2 (volume.restrict U) := memLp_of_bounded_square hf hfb
  obtain ⟨M, hM⟩ := hfb
  obtain ⟨hc, hu⟩ := hgen z l hl f hf ⟨M, hM⟩
  set u : ℝ → Plane → ℝ := fun t => killedExpect P U t.toNNReal f with hudef
  obtain ⟨w, hw⟩ := ResolventExists.proof ν lam l ψ f z hν hψ hlam.le hl hfL
  obtain ⟨hvc, heq⟩ := laplace_eq_solution hR hν hlam hψ hfL hu hc (b := fun _ => M)
    (fun t _ x _ => abs_killedExpect_le hM _) ((integrableOn_exp_neg_mul hlam).mul_const M) hw
  have hfun : killedResolvent P U lam f =
      fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * u t x := rfl
  rw [hfun]
  refine ⟨hvc, ?_⟩
  obtain ⟨p, hp, hpe⟩ := hw
  refine ⟨p, Resolvent.isH10_congr hp heq EventuallyEq.rfl, fun φ hφ => ?_⟩
  rw [← hpe φ hφ]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [heq] with x hx
  rw [hx]

end Process

open Process

/-- The Laplace form and the time form of the generator agree (Definition 12.1). -/
theorem GeneratorTimeForm.proof_of (hV : EvolutionContinuousVersion.Stmt)
    (hR : EvolutionResolvent.Stmt) (hN : EvolutionNash.Stmt) : GeneratorTimeForm.Stmt := by
  intro ν ψ P hν hψ hP hstart
  have := hP
  exact ⟨fun h => time_of_laplace hV hR hN hν hψ hstart h,
    fun h => laplace_of_time hR hν hψ h⟩

end PlanarASD
