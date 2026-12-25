module

public import PlanarASD.Statements.Background.Process.DensityAndExit
public import PlanarASD.Statements.Background.Process.Uniqueness
public import PlanarASD.Statements.Background.Process.TransitionKernels
import PlanarASD.Proofs.PDE.Resolvent.Properties
import PlanarASD.Proofs.PDE.Spaces.Test
import PlanarASD.Proofs.Process.KilledResolvent
import PlanarASD.Proofs.Process.PathSpace
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The laws of the diffusion depend measurably on the stream and the starting point

Proofs of `SublinearMeasurable.Stmt` and `StreamKernelExists.Stmt` (Proposition 12.4). The
resolvents in the squares depend continuously on the stream, hence the resolvent in the
plane depends measurably on the stream and the point, hence the one-time laws (by Weierstrass'
theorem, from the Laplace transform), hence the laws of the paths (by the Markov property).
-/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace PlanarASD

/-- The class `𝒮` is a Borel set. -/
theorem SublinearMeasurable.proof : SublinearMeasurable.Stmt := by
  set S : ℕ → ℕ → Set C(Plane, ℝ) := fun M k =>
    {ψ | ∀ x, |ψ x| ≤ M * (1 + ‖x‖) ^ (1 - 1 / ((k : ℝ) + 1))} with hS
  have h : {ψ : C(Plane, ℝ) | IsSublinear ψ} = ⋃ M : ℕ, ⋃ k : ℕ, S M k := by
    ext ψ
    simp only [mem_ofPred_eq, mem_iUnion, hS]
    constructor
    · rintro ⟨M, β, _, hβ1, -, hb⟩
      obtain ⟨M', hM'⟩ := exists_nat_ge M
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hβ1)
      refine ⟨M', k, fun x => (hb x).trans ?_⟩
      have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
      refine mul_le_mul hM' (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
        (Real.rpow_nonneg (zero_le_one.trans h1) _) M'.cast_nonneg
    · rintro ⟨M, k, hb⟩
      have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_left k.cast_nonneg
      exact ⟨M, 1 - 1 / ((k : ℝ) + 1), by linarith, by linarith, ψ.continuous, hb⟩
  unfold SublinearMeasurable.Stmt
  rw [h]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun k => ?_
  refine IsClosed.measurableSet ?_
  have h1 : S M k = ⋂ x : Plane,
      {ψ : C(Plane, ℝ) | |ψ x| ≤ M * (1 + ‖x‖) ^ (1 - 1 / ((k : ℝ) + 1))} := by
    ext ψ
    simp only [hS, mem_ofPred_eq, mem_iInter]
  rw [h1]
  exact isClosed_iInter fun x =>
    isClosed_le (continuous_eval_const x).abs continuous_const

namespace Process

/-- The class `𝒮`, as a type. -/
@[expose] def SClass : Type := {χ : C(Plane, ℝ) // IsSublinear χ}

namespace SClass

instance : TopologicalSpace SClass :=
  inferInstanceAs (TopologicalSpace {χ : C(Plane, ℝ) // IsSublinear χ})

instance : MeasurableSpace SClass :=
  inferInstanceAs (MeasurableSpace {χ : C(Plane, ℝ) // IsSublinear χ})

end SClass

variable {ν : ℝ} {P : SClass → Kernel Plane Path}

/-- The resolvent in a square depends continuously on the stream, after integration over a set. -/
private theorem continuous_setIntegral_resolvent (hν : 0 < ν)
    (hP : ∀ χ : SClass, IsDiffusion ν χ.1 (P χ)) {z : Plane} {l lam : ℝ} (hl : 0 < l)
    (hlam : 0 < lam) {f : Plane → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C)
    {B : Set Plane} (hB : B ⊆ openSquare z l) :
    Continuous fun χ : SClass => ∫ y in B, killedResolvent (P χ) (openSquare z l) lam f y := by
  set U := openSquare z l with hU
  have hfin : IsFiniteMeasure (volume.restrict U) := Spaces.isFiniteMeasure_openSquare z l
  have hfL : MemLp f 2 (volume.restrict U) := by
    obtain ⟨C, hC⟩ := hb
    exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have hsol : ∀ χ : SClass, IsDirichletSolution ν χ.1 U lam f (killedResolvent (P χ) U lam f) :=
    fun χ => ((hP χ).generator z l hl lam hlam f hf hb).2
  have hmem : ∀ χ : SClass, MemLp (killedResolvent (P χ) U lam f) 2 (volume.restrict U) := by
    intro χ
    obtain ⟨p, hp, -⟩ := hsol χ
    exact hp.memLp
  rw [continuous_iff_continuousAt]
  intro χ
  have hBfin : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_of_le _ (Measure.restrict_mono hB le_rfl)
  set A : ℝ := (eLpNorm f 2 (volume.restrict U)).toReal / (4 * ν * lam) *
    (volume.restrict B univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal with hA
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ : ℝ := ε / (A + 1) with hδ
  have hA0 : 0 ≤ A := by positivity
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  have hK : IsCompact (closure U) :=
    (Spaces.isBounded_openSquare z l).isCompact_closure
  have hclose : ∀ᶠ χ' : SClass in 𝓝 χ, ∀ y ∈ closure U, |χ'.1 y - χ.1 y| < δ := by
    have h1 : Tendsto (fun χ' : SClass => χ'.1) (𝓝 χ) (𝓝 χ.1) :=
      continuous_subtype_val.continuousAt
    have h2 := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 h1) _ hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h2 δ hδ0] with χ' h y hy
    rw [abs_sub_comm, ← Real.dist_eq]
    exact h y hy
  filter_upwards [hclose] with χ' h
  have h1 := ResolventStability.proof ν lam l δ χ.1 χ'.1 f _ _ z hν χ.1.continuous
    χ'.1.continuous hlam (fun y hy => (h y (subset_closure hy)).le) hfL (hsol χ) (hsol χ')
  set d : Plane → ℝ := fun y =>
    killedResolvent (P χ') U lam f y - killedResolvent (P χ) U lam f y with hd
  have hdm : MemLp d 2 (volume.restrict U) := (hmem χ').sub (hmem χ)
  have hi : ∀ χ'' : SClass, Integrable (killedResolvent (P χ'') U lam f) (volume.restrict B) :=
    fun χ'' => ((hmem χ'').mono_measure (Measure.restrict_mono hB le_rfl)).integrable one_le_two
  have h2 : ‖∫ y in B, d y‖ ≤ A * δ := by
    have h3 : eLpNorm d 1 (volume.restrict B) ≤ ENNReal.ofReal (δ / (4 * ν * lam)) *
        eLpNorm f 2 (volume.restrict U) *
        volume.restrict B univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := by
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        (hdm.mono_measure (Measure.restrict_mono hB le_rfl)).aestronglyMeasurable).trans ?_
      exact mul_le_mul_left ((eLpNorm_mono_measure _ (Measure.restrict_mono hB le_rfl)).trans h1) _
    have h4 : ENNReal.ofReal (δ / (4 * ν * lam)) * eLpNorm f 2 (volume.restrict U) *
        volume.restrict B univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfL.eLpNorm_lt_top.ne)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
    refine (norm_integral_le_lintegral_norm d).trans ?_
    have h5 : ∫⁻ y in B, ENNReal.ofReal ‖d y‖ = eLpNorm d 1 (volume.restrict B) := by
      rw [eLpNorm_one_eq_lintegral_enorm
        (hdm.mono_measure (Measure.restrict_mono hB le_rfl)).aestronglyMeasurable]
      simp only [ofReal_norm]
    rw [h5]
    refine (ENNReal.toReal_mono h4 h3).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hA]
    ring
  rw [Real.dist_eq, ← integral_sub (hi χ') (hi χ), ← Real.norm_eq_abs]
  refine h2.trans_lt ?_
  rw [hδ, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The resolvent in a square is jointly measurable in the stream and the point. -/
private theorem measurable_killedResolvent (hν : 0 < ν)
    (hP : ∀ χ : SClass, IsDiffusion ν χ.1 (P χ)) {z : Plane} {l lam : ℝ} (hl : 0 < l)
    (hlam : 0 < lam) {f : Plane → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
    Measurable fun q : SClass × Plane => killedResolvent (P q.1) (openSquare z l) lam f q.2 := by
  set U := openSquare z l with hU
  have hUo : IsOpen U := Spaces.isOpen_openSquare z l
  have hc : ∀ χ : SClass, ContinuousOn (killedResolvent (P χ) U lam f) U :=
    fun χ => ((hP χ).generator z l hl lam hlam f hf hb).1
  have : BorelSpace SClass := inferInstanceAs (BorelSpace {χ : C(Plane, ℝ) // IsSublinear χ})
  -- measurability in the stream at a point of the square
  have hpt : ∀ x ∈ U, Measurable fun χ : SClass => killedResolvent (P χ) U lam f x := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo x hx
    set ρ : ℕ → ℝ := fun n => r / (n + 1) with hρ
    have hρ0 : ∀ n, 0 < ρ n := fun n => by positivity
    have hsub : ∀ n, Metric.ball x (ρ n) ⊆ U := fun n =>
      (Metric.ball_subset_ball (div_le_self hr.le
        (le_add_of_nonneg_left n.cast_nonneg))).trans hball
    have hm : ∀ n, Measurable fun χ : SClass => (volume.real (Metric.ball x (ρ n)))⁻¹ *
        ∫ y in Metric.ball x (ρ n), killedResolvent (P χ) U lam f y := fun n =>
      (continuous_const.mul
        (continuous_setIntegral_resolvent hν hP hl hlam hf hb (hsub n))).measurable
    refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun χ => ?_)
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have hcx : ContinuousAt (killedResolvent (P χ) U lam f) x :=
      (hc χ).continuousAt (hUo.mem_nhds hx)
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hcx (ε / 2) (half_pos hε)
    have h0 : Tendsto ρ atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
      rw [mul_zero] at h1
      exact h1.congr fun n => by rw [hρ, mul_one_div]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually_lt_const hη)
    refine ⟨N, fun n hn => ?_⟩
    set B := Metric.ball x (ρ n) with hB
    have hvol : 0 < volume.real B :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (hρ0 n)).ne' measure_ball_lt_top.ne
    have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
    have hint : IntegrableOn (killedResolvent (P χ) U lam f) B := by
      obtain ⟨p, hp, -⟩ := ((hP χ).generator z l hl lam hlam f hf hb).2
      exact (hp.memLp.mono_measure (Measure.restrict_mono (hsub n) le_rfl)).integrable one_le_two
    set c := killedResolvent (P χ) U lam f x with hc'
    have h2 : ‖∫ y in B, (killedResolvent (P χ) U lam f y - c)‖ ≤ ε / 2 * volume.real B := by
      refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun y hy => ?_
      have h3 := h (show dist y x < η from (Metric.mem_ball.1 hy).trans (hN n hn))
      rw [dist_eq_norm] at h3
      exact h3.le
    rw [integral_sub hint (integrable_const c), setIntegral_const, smul_eq_mul] at h2
    have h4 : (volume.real B)⁻¹ * (∫ y in B, killedResolvent (P χ) U lam f y) - c =
        (volume.real B)⁻¹ * ((∫ y in B, killedResolvent (P χ) U lam f y) - volume.real B * c) := by
      rw [mul_sub, inv_mul_cancel_left₀ hvol.ne']
    rw [Real.dist_eq, h4, abs_mul, abs_inv, abs_of_pos hvol, inv_mul_lt_iff₀ hvol]
    rw [Real.norm_eq_abs] at h2
    refine h2.trans_lt ?_
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (half_lt_self hε) hvol
  have hjoint : Measurable (Function.uncurry fun (x : U) (χ : SClass) =>
      killedResolvent (P χ) U lam f x) := by
    refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun χ => ?_) fun x => ?_).measurable
    · exact (continuousOn_iff_continuous_domRestrict.1 (hc χ) :)
    · exact (hpt x x.2).stronglyMeasurable
  classical
  have hsm : MeasurableSet {q : SClass × Plane | q.2 ∈ U} := measurable_snd hUo.measurableSet
  set F : {q : SClass × Plane | q.2 ∈ U} → ℝ := fun p =>
    Function.uncurry (fun (x : U) (χ : SClass) => killedResolvent (P χ) U lam f x)
      (⟨p.1.2, p.2⟩, p.1.1) with hF
  have hFm : Measurable F := hjoint.comp
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk.prodMk
      (measurable_fst.comp measurable_subtype_coe))
  have h : (fun q : SClass × Plane => killedResolvent (P q.1) U lam f q.2) =
      fun q => if h : q ∈ {q : SClass × Plane | q.2 ∈ U} then F ⟨q, h⟩ else 0 := by
    funext q
    by_cases hq : q ∈ {q : SClass × Plane | q.2 ∈ U}
    · rw [dite_eq_left hq]
      rfl
    · rw [dite_eq_right hq]
      exact killedResolvent_eq_zero_of_notMem ((hP q.1).start q.2) hq
  rw [h]
  exact Measurable.dite (s := {q : SClass × Plane | q.2 ∈ U}) hFm
    (measurable_const (a := (0 : ℝ))) hsm

/-- A function on `(0, ∞)` can be tested against a continuous function with compact support by
means of its Laplace transform at the positive integers. -/
private theorem measurable_integral_of_laplace {α : Type*} [MeasurableSpace α]
    {g : α → ℝ → ℝ} {C : ℝ} (hg : ∀ a, Continuous (g a)) (hb : ∀ a t, |g a t| ≤ C)
    (hm : ∀ k : ℕ, Measurable fun a => ∫ t in Ioi (0 : ℝ), Real.exp (-(k + 1) * t) * g a t)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {a₀ b₀ : ℝ}
    (hsupp : ∀ t, t ∉ Icc a₀ b₀ → φ t = 0) :
    Measurable fun a => ∫ t in Ioi (0 : ℝ), φ t * g a t := by
  -- the function `u ↦ φ(-log u) / u` on `[0, 1]`
  set η : ℝ → ℝ := fun u => φ (-Real.log (max u (Real.exp (-b₀ - 1)))) /
    max u (Real.exp (-b₀ - 1)) with hη
  have hpos : ∀ u : ℝ, 0 < max u (Real.exp (-b₀ - 1)) := fun u =>
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hηc : Continuous η := by
    have h1 : Continuous fun u : ℝ => max u (Real.exp (-b₀ - 1)) :=
      continuous_id.max continuous_const
    exact (hφ.comp (h1.log fun u => (hpos u).ne').neg).div h1 fun u => (hpos u).ne'
  have hφη : ∀ t : ℝ, φ t = Real.exp (-t) * η (Real.exp (-t)) := by
    intro t
    by_cases ht : t ≤ b₀ + 1
    · have h1 : max (Real.exp (-t)) (Real.exp (-b₀ - 1)) = Real.exp (-t) :=
        max_eq_left (Real.exp_le_exp.2 (by linarith))
      rw [hη]
      simp only [h1, Real.log_exp, neg_neg]
      rw [mul_div_cancel₀ _ (Real.exp_ne_zero _)]
    · have h1 : max (Real.exp (-t)) (Real.exp (-b₀ - 1)) = Real.exp (-b₀ - 1) :=
        max_eq_right (Real.exp_le_exp.2 (by linarith))
      have h2 : φ t = 0 := hsupp t fun h => ht (by linarith [h.2])
      have h3 : φ (b₀ + 1) = 0 := hsupp _ fun h => by linarith [h.2]
      have h4 : -(-b₀ - 1) = b₀ + 1 := by ring
      rw [hη]
      simp only [h1, Real.log_exp, h4, h3, h2, zero_div, mul_zero]
  have happ : ∀ n : ℕ, ∃ p : Polynomial ℝ, ∀ u ∈ Icc (0 : ℝ) 1,
      |p.eval u - η u| < 1 / (n + 1) := fun n =>
    exists_polynomial_near_of_continuousOn 0 1 η hηc.continuousOn _ (by positivity)
  choose p hp using happ
  have hexp : ∀ k : ℕ, IntegrableOn (fun t : ℝ => Real.exp (-(k + 1) * t)) (Ioi 0) := fun k =>
    integrableOn_exp_neg_mul (by positivity)
  have hint : ∀ (a : α) (k : ℕ),
      IntegrableOn (fun t : ℝ => Real.exp (-(k + 1) * t) * g a t) (Ioi 0) := fun a k =>
    (hexp k).mul_bdd (c := C) (hg a).aestronglyMeasurable (Eventually.of_forall fun t => hb a t)
  set F : ℕ → α → ℝ := fun n a => ∑ k ∈ Finset.range ((p n).natDegree + 1),
    (p n).coeff k * ∫ t in Ioi (0 : ℝ), Real.exp (-(k + 1) * t) * g a t with hF
  have hFm : ∀ n, Measurable (F n) := fun n =>
    Finset.measurable_sum _ fun k _ => (hm k).const_mul _
  have hFeq : ∀ n a, F n a = ∫ t in Ioi (0 : ℝ),
      Real.exp (-t) * (p n).eval (Real.exp (-t)) * g a t := by
    intro n a
    have h1 : ∀ t : ℝ, Real.exp (-t) * (p n).eval (Real.exp (-t)) * g a t =
        ∑ k ∈ Finset.range ((p n).natDegree + 1),
          (p n).coeff k * (Real.exp (-(k + 1) * t) * g a t) := by
      intro t
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : Real.exp (-(k + 1) * t) = Real.exp (-t) ^ k * Real.exp (-t) := by
        rw [← pow_succ, ← Real.exp_nat_mul]
        push_cast
        ring_nf
      rw [h2]
      ring
    simp only [h1, hF]
    rw [integral_finsetSum _ fun k _ => (hint a k).const_mul _]
    simp only [integral_const_mul]
  refine measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.2 fun a => ?_)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hb a 0)
  simp only [hFeq]
  refine tendsto_integral_of_dominated_convergence
    (fun t => Real.exp (-t) * (|η (Real.exp (-t))| + 1) * C) (fun n => ?_) ?_
    (fun n => ?_) ?_
  · have h1 : Continuous fun t : ℝ => Real.exp (-t) * (p n).eval (Real.exp (-t)) * g a t := by
      have h2 := hg a
      fun_prop
    exact h1.aestronglyMeasurable
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hηc.continuousOn
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
      simpa only [neg_mul, one_mul] using integrableOn_exp_neg_mul (lam := 1) one_pos
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * (|η (Real.exp (-t))| + 1)) (Ioi 0) := by
      refine h1.mul_bdd (c := M + 1) ?_ ?_
      · have h3 : Continuous fun t : ℝ => |η (Real.exp (-t))| + 1 :=
          ((hηc.comp (Real.continuous_exp.comp continuous_neg)).abs).add continuous_const
        exact h3.aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have h4 : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht))⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact add_le_add (hM _ h4) le_rfl
    exact h2.mul_const C
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have h4 : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht))⟩
    have h5 : |(p n).eval (Real.exp (-t))| ≤ |η (Real.exp (-t))| + 1 := by
      have h6 := hp n _ h4
      have h7 : (1 : ℝ) / (n + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_left n.cast_nonneg
      have h8 := abs_sub_abs_le_abs_sub ((p n).eval (Real.exp (-t))) (η (Real.exp (-t)))
      linarith
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le) (hb a t) (abs_nonneg _)
      (by positivity)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    rw [hφη t]
    refine Tendsto.mul_const _ (Tendsto.const_mul _ ?_)
    have h4 : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht))⟩
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hp n _ h4).trans_le (le_trans ?_ hN.le)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)

/-- The values of a bounded continuous function on `(0, ∞)` are measurable in a parameter if its
Laplace transform at the positive integers is. -/
private theorem measurable_of_laplace {α : Type*} [MeasurableSpace α]
    {g : α → ℝ → ℝ} {C : ℝ} (hg : ∀ a, Continuous (g a)) (hb : ∀ a t, |g a t| ≤ C)
    (hm : ∀ k : ℕ, Measurable fun a => ∫ t in Ioi (0 : ℝ), Real.exp (-(k + 1) * t) * g a t)
    {t : ℝ} (ht : 0 ≤ t) : Measurable fun a => g a t := by
  set r : ℕ → ℝ := fun n => 1 / (n + 1) with hr
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  set φ : ℕ → ℝ → ℝ := fun n s => max 0 (r n / 2 - |s - (t + r n)|) with hφ
  have hφc : ∀ n, Continuous (φ n) := fun n => by
    rw [hφ]
    fun_prop
  have hsupp : ∀ n s, s ∉ Icc (t + r n / 2) (t + 3 * r n / 2) → φ n s = 0 := by
    intro n s hs
    refine max_eq_left (sub_nonpos.2 ?_)
    by_contra h
    rw [not_le, abs_lt] at h
    exact hs ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsub : ∀ n, Icc (t + r n / 2) (t + 3 * r n / 2) ⊆ Ioi 0 := fun n s hs =>
    lt_of_lt_of_le (add_pos_of_nonneg_of_pos ht (half_pos (hr0 n))) hs.1
  have hφi : ∀ n, IntegrableOn (φ n) (Ioi 0) := by
    intro n
    refine (Continuous.integrable_of_hasCompactSupport (hφc n) ?_).integrableOn
    exact HasCompactSupport.intro isCompact_Icc (hsupp n)
  have hφ0 : ∀ n, 0 < ∫ s in Ioi (0 : ℝ), φ n s := by
    intro n
    refine (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun s => le_max_left _ _) (hφi n)).2 ?_
    have h1 : Ioo (t + r n / 2) (t + 3 * r n / 2) ⊆ Function.support (φ n) ∩ Ioi 0 := by
      intro s hs
      refine ⟨?_, hsub n (Ioo_subset_Icc_self hs)⟩
      have h2 : |s - (t + r n)| < r n / 2 := by
        rw [abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (lt_max_of_lt_right (sub_pos.2 h2)).ne'
    rw [Measure.restrict_apply' measurableSet_Ioi]
    refine lt_of_lt_of_le ?_ (measure_mono h1)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith [hr0 n]
  have hm' : ∀ n, Measurable fun a =>
      (∫ s in Ioi (0 : ℝ), φ n s)⁻¹ * ∫ s in Ioi (0 : ℝ), φ n s * g a s := fun n =>
    (measurable_integral_of_laplace hg hb hm (hφc n) (hsupp n)).const_mul _
  refine measurable_of_tendsto_metrizable hm' (tendsto_pi_nhds.2 fun a => ?_)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨η, hη, h⟩ :=
    Metric.continuousAt_iff.1 ((hg a).continuousAt (x := t)) (ε / 2) (half_pos hε)
  have h0 : Tendsto (fun n => 3 * r n / 2) atTop (𝓝 0) := by
    have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3).div_const 2
    rw [mul_zero, zero_div] at h1
    exact h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually_lt_const hη)
  refine ⟨N, fun n hn => ?_⟩
  set I := ∫ s in Ioi (0 : ℝ), φ n s with hI
  have hI0 : 0 < I := hφ0 n
  have hgi : IntegrableOn (fun s => φ n s * g a s) (Ioi 0) :=
    (hφi n).mul_bdd (c := C) (hg a).aestronglyMeasurable (Eventually.of_forall fun s => hb a s)
  have h2 : ‖∫ s in Ioi (0 : ℝ), φ n s * (g a s - g a t)‖ ≤ ε / 2 * I := by
    rw [hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hφi n).const_mul _) (Eventually.of_forall fun s => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ φ n s from le_max_left _ _),
      mul_comm (ε / 2)]
    by_cases hs : s ∈ Icc (t + r n / 2) (t + 3 * r n / 2)
    · refine mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)
      have h3 : dist s t < η := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1, hr0 n])]
        linarith [hs.2, hN n hn]
      have h4 := h h3
      rw [dist_eq_norm] at h4
      exact h4.le
    · rw [hsupp n s hs, zero_mul, zero_mul]
  have h5 : ∫ s in Ioi (0 : ℝ), φ n s * (g a s - g a t) =
      (∫ s in Ioi (0 : ℝ), φ n s * g a s) - I * g a t := by
    simp only [mul_sub]
    rw [integral_sub hgi ((hφi n).mul_const _), integral_mul_const]
  have h6 : I⁻¹ * (∫ s in Ioi (0 : ℝ), φ n s * g a s) - g a t =
      I⁻¹ * ∫ s in Ioi (0 : ℝ), φ n s * (g a s - g a t) := by
    rw [h5, mul_sub, inv_mul_cancel_left₀ hI0.ne']
  rw [Real.dist_eq, h6, abs_mul, abs_inv, abs_of_pos hI0, inv_mul_lt_iff₀ hI0]
  rw [Real.norm_eq_abs] at h2
  refine h2.trans_lt ?_
  rw [mul_comm]
  exact mul_lt_mul_of_pos_left (half_lt_self hε) hI0

/-- The one-time laws are measurable in the stream and the starting point. -/
private theorem measurable_law_eval (hν : 0 < ν) (hP : ∀ χ : SClass, IsDiffusion ν χ.1 (P χ))
    (t : ℝ≥0) : Measurable fun q : SClass × Plane => (P q.1 q.2).map (fun ω => ω t) := by
  have hM : ∀ χ : SClass, IsMarkovKernel (P χ) := fun χ => (hP χ).isMarkovKernel
  have hev : Measurable fun ω : Path => ω t := ContinuousMap.measurable_eval t
  have hprob : ∀ q : SClass × Plane, IsProbabilityMeasure ((P q.1 q.2).map fun ω => ω t) :=
    fun q => (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).2 inferInstance
  have hint : ∀ f : Plane →ᵇ ℝ,
      Measurable fun q : SClass × Plane => ∫ ω, f (ω t) ∂(P q.1 q.2) := by
    intro f
    have hC : ∀ y, |f y| ≤ ‖f‖ := f.norm_coe_le_norm
    set g : SClass × Plane → ℝ → ℝ := fun q s => ∫ ω, f (ω s.toNNReal) ∂(P q.1 q.2) with hg
    have h := measurable_of_laplace (g := g) (C := ‖f‖)
      (fun q => (continuous_integral_eval (P := P q.1) (x := q.2) f.continuous hC).comp
        continuous_real_toNNReal)
      (fun q s => abs_integral_eval_le (P := P q.1) hC _)
      (fun k => ?_) t.coe_nonneg
    · simpa only [hg, Real.toNNReal_coe] using h
    have hlam : (0 : ℝ) < k + 1 := by positivity
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) (q : SClass × Plane) =>
        killedResolvent (P q.1) (openSquare 0 (n + 1)) (k + 1) f q.2) (fun n => ?_)
      (tendsto_pi_nhds.2 fun q => ?_)
    · exact measurable_killedResolvent hν hP (by positivity) hlam f.continuous.measurable ⟨_, hC⟩
    · have h := tendsto_killedResolvent (P := P q.1) (x := q.2) f.continuous.measurable hC hlam
      have h1 := h.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, freeResolvent, hg] using h1
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {F : Set Plane | IsClosed F})
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_isClosed (α := Plane)))
    isPiSystem_isClosed fun F (hF : IsClosed F) => ?_
  set h : ℕ → Plane →ᵇ ℝ≥0 := fun n => hF.apprSeq n with hh
  set f : ℕ → Plane →ᵇ ℝ := fun n =>
    (h n).comp _ NNReal.isometry_coe.lipschitzWith with hf
  have hlim : ∀ q : SClass × Plane,
      Tendsto (fun n => ENNReal.ofReal (∫ ω, f n (ω t) ∂(P q.1 q.2))) atTop
        (𝓝 ((P q.1 q.2).map (fun ω => ω t) F)) := by
    intro q
    have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF
      ((P q.1 q.2).map fun ω => ω t)
    refine h1.congr fun n => ?_
    have h2 : ∫ ω, f n (ω t) ∂(P q.1 q.2) = ∫ y, (h n y : ℝ) ∂((P q.1 q.2).map fun ω => ω t) :=
      (integral_map hev.aemeasurable (f n).continuous.aestronglyMeasurable).symm
    have hi : Integrable (fun y => (h n y : ℝ)) ((P q.1 q.2).map fun ω => ω t) :=
      (f n).integrable _
    rw [h2, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => NNReal.coe_nonneg _)]
    simp only [ENNReal.ofReal_coe_nnreal, hh]
  exact measurable_of_tendsto_metrizable
    (fun n => ENNReal.measurable_ofReal.comp (hint (f n))) (tendsto_pi_nhds.2 hlim)

/-- The laws of the paths are measurable in the stream and the starting point. -/
theorem measurable_law (hν : 0 < ν) (hP : ∀ χ : SClass, IsDiffusion ν χ.1 (P χ)) :
    Measurable fun q : SClass × Plane => P q.1 q.2 := by
  have hM : ∀ χ : SClass, IsMarkovKernel (P χ) := fun χ => (hP χ).isMarkovKernel
  have hev : ∀ t : ℝ≥0, Measurable fun ω : Path => ω t := ContinuousMap.measurable_eval
  set cyl : Finset ℝ≥0 → (ℝ≥0 → Set Plane) → Set Path :=
    fun I A => {ω | ∀ t ∈ I, ω t ∈ A t} with hcyl
  have hcylm : ∀ I A, (∀ t, MeasurableSet (A t)) → MeasurableSet (cyl I A) := by
    intro I A hA
    have h : cyl I A = ⋂ t ∈ I, (fun ω : Path => ω t) ⁻¹' A t := by
      ext ω
      simp only [hcyl, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [h]
    exact I.measurableSet_biInter fun t _ => hev t (hA t)
  -- induction on the number of times
  have hind : ∀ (n : ℕ) (I : Finset ℝ≥0), I.card = n → ∀ A, (∀ t, MeasurableSet (A t)) →
      Measurable fun q : SClass × Plane => P q.1 q.2 (cyl I A) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro I hI A hA
      rcases I.eq_empty_or_nonempty with rfl | hne
      · have h : cyl ∅ A = univ := by
          ext ω
          simp [hcyl]
        simp only [h, measure_univ]
        exact measurable_const
      set s := I.min' hne with hs
      set J : Finset ℝ≥0 := (I.erase s).image (fun t => t - s) with hJ
      set A' : ℝ≥0 → Set Plane := fun u => A (u + s) with hA'
      have hcard : J.card < n := by
        refine lt_of_le_of_lt Finset.card_image_le ?_
        rw [← hI]
        exact Finset.card_erase_lt_of_mem (I.min'_mem hne)
      have hset : cyl I A = (fun ω : Path => ω s) ⁻¹' A s ∩ shift s ⁻¹' cyl J A' := by
        ext ω
        simp only [hcyl, mem_ofPred_eq, mem_inter_iff, mem_preimage, hJ, Finset.forall_mem_image,
          Finset.mem_erase, hA']
        have hsh : ∀ t ∈ I, shift s ω (t - s) = ω t := by
          intro t ht
          change ω (s + (t - s)) = ω t
          rw [add_tsub_cancel_of_le (I.min'_le t ht)]
        constructor
        · intro h
          refine ⟨h s (I.min'_mem hne), fun t ht => ?_⟩
          rw [hsh t ht.2, tsub_add_cancel_of_le (I.min'_le t ht.2)]
          exact h t ht.2
        · rintro ⟨h0, h⟩ t ht
          rcases eq_or_ne t s with rfl | hts
          · exact h0
          have h1 := h ⟨hts, ht⟩
          rwa [hsh t ht, tsub_add_cancel_of_le (I.min'_le t ht)] at h1
      have hBm : MeasurableSet (cyl J A') := hcylm J A' fun _ => hA _
      set F : SClass × Plane → ℝ≥0∞ := fun q => P q.1 q.2 (cyl J A') with hF
      have hFm : Measurable F := ih _ hcard J rfl A' fun _ => hA _
      set κ : Kernel (SClass × Plane) Plane :=
        ⟨fun q => (P q.1 q.2).map fun ω => ω s, measurable_law_eval hν hP s⟩ with hκ
      have : IsMarkovKernel κ :=
        ⟨fun q => (Measure.isProbabilityMeasure_map_iff (hev s).aemeasurable).2 inferInstance⟩
      have hmarkov : ∀ q : SClass × Plane, P q.1 q.2 (cyl I A) =
          ∫⁻ y, (A s).indicator (fun y => F (q.1, y)) y ∂(κ q) := by
        intro q
        have hA0 : MeasurableSet[pathFiltration s] ((fun ω : Path => ω s) ⁻¹' A s) :=
          measurable_eval_pathFiltration le_rfl (hA s)
        rw [hset, (hP q.1).markov q.2 s _ _ hA0 hBm, lintegral_indicator (hA s)]
        have hFq : Measurable fun y => F (q.1, y) := hFm.comp measurable_prodMk_left
        exact (setLIntegral_map (hA s) hFq (hev s)).symm
      simp only [hmarkov]
      have hG : Measurable fun r : (SClass × Plane) × Plane =>
          (A s).indicator (fun y => F (r.1.1, y)) r.2 := by
        have h1 : (fun r : (SClass × Plane) × Plane => (A s).indicator (fun y => F (r.1.1, y)) r.2)
            = (Prod.snd ⁻¹' A s).indicator (fun r => F (r.1.1, r.2)) := rfl
        rw [h1]
        exact (hFm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator
          (measurable_snd (hA s))
      exact Measurable.lintegral_kernel_prod_right (κ := κ) hG
  have hprob : ∀ q : SClass × Plane, IsProbabilityMeasure (P q.1 q.2) := fun q => inferInstance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {S : Set Path | ∃ I A, (∀ t, MeasurableSet (A t)) ∧ S = cyl I A}) ?_ ?_
    fun S ⟨I, A, hA, hS⟩ => hS ▸ hind _ I rfl A hA
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S ⟨I, A, hA, hS⟩ =>
      hS ▸ hcylm I A hA)
    change borel Path ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    rintro _ ⟨E, hE, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨{t}, fun _ => E, fun _ => ?_, ?_⟩
    · rw [BorelSpace.measurable_eq (α := Plane)]
      exact hE
    · ext ω
      simp [hcyl]
  · classical
    rintro _ ⟨I, A, hA, rfl⟩ _ ⟨J, B, hB, rfl⟩ -
    refine ⟨I ∪ J, fun t => (if t ∈ I then A t else univ) ∩ (if t ∈ J then B t else univ),
      fun t => ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_ <;> split
      exacts [hA t, MeasurableSet.univ, hB t, MeasurableSet.univ]
    ext ω
    simp only [hcyl, mem_inter_iff, mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ t -
      refine ⟨?_, ?_⟩ <;> split
      exacts [h1 t ‹_›, mem_univ _, h2 t ‹_›, mem_univ _]
    · intro h
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · simpa [ht] using (h t (Or.inl ht)).1
      · simpa [ht] using (h t (Or.inr ht)).2

end Process

open Process

/-- One kernel for all streams of the class `𝒮`, from the existence of the diffusion. -/
theorem StreamKernelExists.proof_of (hE : DiffusionExists.Stmt) : StreamKernelExists.Stmt := by
  intro ν hν
  classical
  have h0 : IsSublinear (0 : C(Plane, ℝ)) :=
    ⟨0, 0, le_rfl, one_pos, continuous_zero, fun x => by simp⟩
  have hex : ∀ χ : SClass, ∃ P, IsDiffusion ν χ.1 P := fun χ => by
    obtain ⟨P, hP, -⟩ := hE ν χ.1 hν χ.2
    exact ⟨P, hP⟩
  choose P hP using hex
  set e : C(Plane, ℝ) → SClass := fun ψ =>
    if h : IsSublinear ψ then ⟨ψ, h⟩ else ⟨0, h0⟩ with he
  have hem : Measurable e := by
    have h1 : Measurable fun ψ : C(Plane, ℝ) =>
        (if IsSublinear ψ then ψ else 0 : C(Plane, ℝ)) :=
      Measurable.ite SublinearMeasurable.proof measurable_id measurable_const
    have h2 : ∀ ψ : C(Plane, ℝ),
        IsSublinear (if IsSublinear ψ then ψ else 0 : C(Plane, ℝ)) := by
      intro ψ
      split
      exacts [‹_›, h0]
    have h3 : e = fun ψ => ⟨_, h2 ψ⟩ := by
      funext ψ
      refine Subtype.ext ?_
      change (e ψ).1 = if IsSublinear ψ then ψ else 0
      rw [he]
      by_cases h : IsSublinear ψ <;> simp [h]
    rw [h3]
    exact h1.subtype_mk
  have hQ : Measurable fun q : C(Plane, ℝ) × Plane => P (e q.1) q.2 :=
    (measurable_law hν hP).comp ((hem.comp measurable_fst).prodMk measurable_snd)
  have hM : ∀ χ : SClass, IsMarkovKernel (P χ) := fun χ => (hP χ).isMarkovKernel
  set Q : Kernel (C(Plane, ℝ) × Plane) Path := ⟨_, hQ⟩ with hQdef
  have hQM : IsMarkovKernel Q := ⟨fun q =>
    show IsProbabilityMeasure (P (e q.1) q.2) from inferInstance⟩
  refine ⟨Q, hQM, fun ψ hψ => ?_⟩
  have h : streamLaw Q ψ = P ⟨ψ, hψ⟩ := by
    refine Kernel.ext fun x => ?_
    change P (e ψ) x = P ⟨ψ, hψ⟩ x
    have he' : e ψ = ⟨ψ, hψ⟩ := by
      rw [he]
      exact dite_eq_left hψ
    rw [he']
  rw [h]
  exact hP ⟨ψ, hψ⟩

end PlanarASD
