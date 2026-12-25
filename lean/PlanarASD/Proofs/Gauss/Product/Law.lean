module

public import PlanarASD.Proofs.Gauss.Isonormal.Basic
public import PlanarASD.Proofs.Gauss.Product.Average
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import PlanarASD.Proofs.Gauss.Isonormal.Combine

/-! # The law of an isonormal family on the space of paths

Used for Lemma 4.7 and Lemma 4.8. The law of the path
`ω ↦ (W g ω)_g` is determined by `IsIsonormal`, and it has the property `StepLaw`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace PlanarASD.GaussProduct

variable {H Ω Ω' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {W : H → Ω → ℝ}

theorem memLp_sum_isonormal (hW : IsIsonormal W P) {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (g : ι → H) : MemLp (fun ω => ∑ i ∈ S, c i * W (g i) ω) 2 P :=
  memLp_finsetSum _ fun i _ => (hW.memLp (g i)).const_mul _

/-- The second moment of a finite linear combination. -/
theorem integral_sum_sq (hW : IsIsonormal W P) {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (g : ι → H) : ∫ ω, (∑ i ∈ S, c i * W (g i) ω) ^ 2 ∂P = ‖∑ i ∈ S, c i • g i‖ ^ 2 := by
  have hi : ∀ i j, Integrable (fun ω => c i * c j * (W (g i) ω * W (g j) ω)) P := fun i j =>
    ((hW.memLp (g i)).integrable_mul (hW.memLp (g j))).const_mul _
  have e : ∀ ω, (∑ i ∈ S, c i * W (g i) ω) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, c i * c j * (W (g i) ω * W (g j) ω) := fun ω => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j,
    ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, hW.integral_mul, inner_smul_left, inner_smul_right]
  simp; ring

/-- Linear relations hold almost surely. -/
theorem sum_ae_eq_zero (hW : IsIsonormal W P) {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (g : ι → H) (h : ∑ i ∈ S, c i • g i = 0) : ∀ᵐ ω ∂P, ∑ i ∈ S, c i * W (g i) ω = 0 := by
  have h1 := integral_sum_sq hW S c g
  rw [h, norm_zero, zero_pow two_ne_zero] at h1
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
    (memLp_sum_isonormal hW S c g).integrable_sq).1 h1
  filter_upwards [this] with ω hω
  simpa using hω

theorem sum_ae_eq (hW : IsIsonormal W P) {ι : Type*} [Fintype ι] (c : ι → ℝ) (g : ι → H) {h : H}
    (hh : ∑ i, c i • g i = h) : ∀ᵐ ω ∂P, W h ω = ∑ i, c i * W (g i) ω := by
  have := sum_ae_eq_zero hW (Finset.univ : Finset (Option ι)) (fun o => o.elim (-1) c)
    (fun o => o.elim h g) (by simp [Fintype.sum_option, hh])
  filter_upwards [this] with ω hω
  simp only [Fintype.sum_option, Option.elim] at hω
  linarith

theorem smul_ae (hW : IsIsonormal W P) (c : ℝ) (h : H) :
    W (c • h) =ᵐ[P] fun ω => c * W h ω := by
  have := sum_ae_eq_zero hW Finset.univ ![1, -c] ![c • h, h] (by simp)
  filter_upwards [this] with ω hω
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hω
  linarith

/-- A modification of an isonormal family is isonormal. -/
theorem isonormal_congr (hW : IsIsonormal W P) {V : H → Ω → ℝ} (hV : ∀ h, Measurable (V h))
    (h : ∀ g, W g =ᵐ[P] V g) : IsIsonormal V P where
  measurable := hV
  isGaussianProcess := hW.isGaussianProcess.congr h
  integral_eq_zero g := (integral_congr_ae (h g)).symm.trans (hW.integral_eq_zero g)
  integral_mul g g' := by
    rw [← hW.integral_mul g g']
    refine integral_congr_ae ?_
    filter_upwards [h g, h g'] with ω h1 h2
    rw [h1, h2]

/-- An isonormal family on another probability space. -/
theorem isonormal_comp (hW : IsIsonormal W P) {f : Ω' → Ω} (hf : MeasurePreserving f P' P) :
    IsIsonormal (fun g ω => W g (f ω)) P' where
  measurable g := (hW.measurable g).comp hf.measurable
  isGaussianProcess := ⟨fun I => by
    have h := hW.isGaussianProcess.hasGaussianLaw I
    have m : Measurable fun ω => I.restrict (W · ω) :=
      measurable_pi_iff.2 fun i => hW.measurable i
    refine ⟨(m.comp hf.measurable).aemeasurable, ?_⟩
    have e : P'.map (fun ω => I.restrict (W · (f ω))) = P.map fun ω => I.restrict (W · ω) := by
      rw [← hf.map_eq, Measure.map_map m hf.measurable]; rfl
    rw [e]
    exact h.isGaussian_map⟩
  integral_eq_zero g := by
    rw [← hW.integral_eq_zero g, ← hf.map_eq, integral_map hf.measurable.aemeasurable
      (hW.measurable g).aestronglyMeasurable]
  integral_mul g g' := by
    rw [← hW.integral_mul g g', ← hf.map_eq]
    exact (integral_map hf.measurable.aemeasurable (f := fun ω => W g ω * W g' ω)
      ((hW.measurable g).mul (hW.measurable g')).aestronglyMeasurable).symm

/-- The law of the path. -/
@[expose] noncomputable def pathLaw (W : H → Ω → ℝ) (P : Measure Ω) : Measure (H → ℝ) :=
  P.map fun ω g => W g ω

theorem isProbabilityMeasure_pathLaw (hW : IsIsonormal W P) :
    IsProbabilityMeasure (pathLaw W P) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  unfold pathLaw; infer_instance

private theorem moments_linear (hW : IsIsonormal W P) (I : Finset H) (L : (I → ℝ) → ℝ)
    {c : I → ℝ} (hL : ∀ x, L x = ∑ i, c i * x i) :
    ∫ ω, L (I.restrict (W · ω)) ∂P = 0 ∧
      Var[fun ω => L (I.restrict (W · ω)); P] = ‖∑ i : I, c i • (i : H)‖ ^ 2 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  simp only [hL, Finset.restrict]
  have z : ∫ ω, ∑ i : I, c i * W i ω ∂P = 0 := by
    have hi : ∀ i : I, Integrable (fun ω => c i * W i ω) P := fun i =>
      ((hW.memLp (i : H)).integrable (by norm_num)).const_mul _
    rw [integral_finsetSum _ fun i _ => hi i]
    simp [integral_const_mul, hW.integral_eq_zero]
  refine ⟨z, ?_⟩
  have m := memLp_sum_isonormal hW Finset.univ c fun i => (i : H)
  rw [variance_eq_sub m, z, zero_pow two_ne_zero, sub_zero]
  exact integral_sum_sq hW Finset.univ c fun i => (i : H)

/-- Two isonormal families on `H` have the same law. -/
theorem pathLaw_eq (hW : IsIsonormal W P) {V : H → Ω' → ℝ} (hV : IsIsonormal V P') :
    pathLaw W P = pathLaw V P' := by
  have p1 := isProbabilityMeasure_pathLaw hW
  have p2 := isProbabilityMeasure_pathLaw hV
  have p3 := hW.isGaussianProcess.isProbabilityMeasure
  have p4 := hV.isGaussianProcess.isProbabilityMeasure
  refine IsProjectiveLimit.unique (P := fun I => (pathLaw V P').map I.restrict) (fun I => ?_)
    fun I => rfl
  change (P.map _).map _ = (P'.map _).map _
  rw [Measure.map_map (Finset.measurable_restrict I) hW.path_measurable,
    Measure.map_map (Finset.measurable_restrict I) hV.path_measurable]
  have h1 := hW.isGaussianProcess.hasGaussianLaw I
  have h2 := hV.isGaussianProcess.hasGaussianLaw I
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  classical
  have eL : ∀ x : I → ℝ, L x = ∑ i, L (Pi.single i 1) * x i := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  refine (h1.charFunDual_map_eq_fun L).trans (Eq.trans ?_ (h2.charFunDual_map_eq_fun L).symm)
  rw [(moments_linear hW I L eL).1, (moments_linear hV I L eL).1, (moments_linear hW I L eL).2,
    (moments_linear hV I L eL).2]

/-- Integrals over the path law. -/
theorem integral_pathLaw (hW : IsIsonormal W P) {f : (H → ℝ) → ℝ} (hf : Measurable f) :
    ∫ v, f v ∂(pathLaw W P) = ∫ ω, f (fun g => W g ω) ∂P :=
  integral_map hW.path_measurable.aemeasurable hf.aestronglyMeasurable

/-- The path law of an isonormal family is a centred Gaussian step law. -/
theorem stepLaw (hW : IsIsonormal W P) : StepLaw (pathLaw W P) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hp := isProbabilityMeasure_pathLaw hW
  refine ⟨hp, fun k => ?_, fun k => ?_, fun t s ht hs => ?_⟩
  · rw [integral_pathLaw hW (measurable_pi_apply k)]; exact hW.integral_eq_zero k
  · rw [pathLaw, memLp_map_measure_iff (measurable_pi_apply k).aestronglyMeasurable
      hW.path_measurable.aemeasurable]
    exact (hW.isGaussianProcess.hasGaussianLaw_eval k).memLp (by norm_num)
  · set r := √(t ^ 2 + s ^ 2) with hr
    have ms : ∀ c : ℝ, Measurable fun v : H → ℝ => c • v := fun c => by
      simpa using measurable_step (0 : H → ℝ) c
    have m2 : Measurable fun p : (H → ℝ) × (H → ℝ) => t • p.1 + s • p.2 :=
      ((ms t).comp measurable_fst).add ((ms s).comp measurable_snd)
    rcases (Real.sqrt_nonneg (t ^ 2 + s ^ 2)).eq_or_lt with h0 | h0
    · have h1 : t ^ 2 + s ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 h0.symm
      have ht0 : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg s]
      have hs0 : s = 0 := by nlinarith [sq_nonneg t, sq_nonneg s]
      simp [hr, ht0, hs0, Measure.map_const]
    · have hr2 : r ^ 2 = t ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
      have w1 := isonormal_comp hW (measurePreserving_fst (μ := P) (ν := P))
      have w2 := isonormal_comp hW (measurePreserving_snd (μ := P) (ν := P))
      have ind : IndepFun (fun (ω : Ω × Ω) g => W g ω.1) (fun (ω : Ω × Ω) g => W g ω.2)
          (P.prod P) :=
        (indepFun_prod hW.path_measurable hW.path_measurable)
      have w3 := w1.combine w2 ind ((t / r) • ContinuousLinearMap.id ℝ H)
        ((s / r) • ContinuousLinearMap.id ℝ H) (fun g h => by
          simp only [smul_apply, ContinuousLinearMap.id_apply,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          have : t / r * (t / r) + s / r * (s / r) = 1 := by
            rw [← mul_div_mul_comm, ← mul_div_mul_comm, ← add_div, div_eq_one_iff_eq] <;>
              nlinarith [mul_pos h0 h0]
          linear_combination ⟪g, h⟫_ℝ * this)
      have w4 : IsIsonormal (fun g (ω : Ω × Ω) => t / r * W g ω.1 + s / r * W g ω.2)
          (P.prod P) := by
        refine isonormal_congr w3 (fun g => ?_) fun g => ?_
        · exact ((w1.measurable g).const_mul _).add ((w2.measurable g).const_mul _)
        · filter_upwards [smul_ae w1 (t / r) g, smul_ae w2 (s / r) g] with ω h1 h2
          simp only [smul_apply, ContinuousLinearMap.id_apply]
          rw [h1, h2]
      rw [pathLaw_eq hW w4, ← pathLaw_eq hW w4]
      nth_rw 3 [pathLaw_eq hW w4]
      rw [pathLaw, pathLaw, Measure.map_prod_map _ _ hW.path_measurable hW.path_measurable,
        Measure.map_map m2 (hW.path_measurable.prodMap hW.path_measurable),
        Measure.map_map (ms r) w4.path_measurable]
      congr 1
      funext ω
      funext g
      simp only [Function.comp, Prod.map, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : r ≠ 0 := h0.ne'
      field_simp

private theorem measurable_scale {I : Type*} (c : ℝ) : Measurable fun v : I → ℝ => c • v := by
  simpa using measurable_step (0 : I → ℝ) c

private theorem measurable_comb {I : Type*} (t s : ℝ) :
    Measurable fun p : (I → ℝ) × (I → ℝ) => t • p.1 + s • p.2 :=
  ((measurable_scale t).comp measurable_fst).add ((measurable_scale s).comp measurable_snd)

/-- The law of finitely many or infinitely many values of a path. -/
theorem StepLaw.map {κ J : Type*} {μ : Measure (κ → ℝ)} (hμ : StepLaw μ) (r : J → κ) :
    StepLaw (μ.map fun v j => v (r j)) := by
  have := hμ.prob
  have m : Measurable fun (v : κ → ℝ) (j : J) => v (r j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (r j)
  refine ⟨inferInstance, fun k => ?_, fun k => ?_, fun t s ht hs => ?_⟩
  · rw [integral_map m.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
    exact hμ.mean _
  · rw [memLp_map_measure_iff (measurable_pi_apply k).aestronglyMeasurable m.aemeasurable]
    exact hμ.mem _
  · rw [Measure.map_prod_map _ _ m m, Measure.map_map (measurable_comb t s) (m.prodMap m),
      Measure.map_map (measurable_scale _) m]
    have h := congrArg (Measure.map fun (v : κ → ℝ) (j : J) => v (r j)) (hμ.stable t s ht hs)
    rw [Measure.map_map m (measurable_comb t s), Measure.map_map m (measurable_scale _)] at h
    exact h

/-- Second moments of finite linear combinations under the path law. -/
theorem integral_pathLaw_sum_sq (hW : IsIsonormal W P) (S : Finset H) (c : H → ℝ) :
    ∫ v, (∑ k ∈ S, c k * v k) ^ 2 ∂(pathLaw W P) = ‖∑ k ∈ S, c k • k‖ ^ 2 := by
  rw [integral_pathLaw hW ((Finset.measurable_fun_sum _ fun k _ =>
    (measurable_pi_apply k).const_mul _).pow_const 2)]
  exact integral_sum_sq hW S c id

end PlanarASD.GaussProduct
