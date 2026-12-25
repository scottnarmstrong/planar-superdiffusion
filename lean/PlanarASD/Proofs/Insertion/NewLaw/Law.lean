module

public import PlanarASD.Statements.Insertion.Sites
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import PlanarASD.Proofs.Gauss.Isonormal.Targets
import PlanarASD.Proofs.Gauss.Kernels.FieldLaw
import PlanarASD.Proofs.Gauss.Kernels.NoiseInt

/-! # The law of the stream with new noise

Proof of `NewLaw.Stmt`, proof of Lemma 10.8. The restriction of the noise to the union of the sets
`S j` is a bounded operator, and so the two noises are combined to one noise by `NoiseCombine`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

open Kernels

/-- The restriction of a function of the noise space to a set. -/
private theorem exists_restrict (μ : Measure ℝ) {U : Set NoisePoint} (hU : MeasurableSet U) :
    ∃ B : NoiseSpace μ →L[ℝ] NoiseSpace μ, ∀ g, B g =ᵐ[noiseMeasure μ] U.indicator g := by
  have hm : ∀ g : NoiseSpace μ, MemLp (U.indicator g) 2 (noiseMeasure μ) := fun g =>
    (Lp.memLp g).indicator hU
  let T : NoiseSpace μ →ₗ[ℝ] NoiseSpace μ :=
    { toFun := fun g => (hm g).toLp _
      map_add' := fun g h => by
        refine Lp.ext ?_
        filter_upwards [(hm (g + h)).coeFn_toLp, (hm g).coeFn_toLp, (hm h).coeFn_toLp,
          Lp.coeFn_add g h, Lp.coeFn_add ((hm g).toLp _) ((hm h).toLp _)] with p e1 e2 e3 e4 e5
        rw [e1, e5, Pi.add_apply, e2, e3]
        by_cases hp : p ∈ U
        · simp only [indicator_of_mem hp]
          exact e4
        · simp only [indicator_of_notMem hp, add_zero]
      map_smul' := fun c g => by
        refine Lp.ext ?_
        filter_upwards [(hm (c • g)).coeFn_toLp, (hm g).coeFn_toLp, Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((hm g).toLp _)] with p e1 e2 e3 e4
        rw [e1, RingHom.id_apply, e4, Pi.smul_apply, e2]
        by_cases hp : p ∈ U
        · simp only [indicator_of_mem hp]
          exact e3
        · simp only [indicator_of_notMem hp, smul_zero] }
  refine ⟨T.mkContinuous 1 fun g => ?_, fun g => (hm g).coeFn_toLp⟩
  rw [one_mul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(hm g).coeFn_toLp] with p hp
  change ‖((hm g).toLp _ : NoiseSpace μ) p‖ ≤ _
  rw [hp]
  exact norm_indicator_le_norm_self _ _

private theorem restrict_inner {μ : Measure ℝ} {U : Set NoisePoint}
    {B : NoiseSpace μ →L[ℝ] NoiseSpace μ} (hB : ∀ g, B g =ᵐ[noiseMeasure μ] U.indicator g)
    (g h : NoiseSpace μ) : ⟪B g, h⟫ = ⟪B g, B h⟫ ∧ ⟪g, B h⟫ = ⟪B g, B h⟫ := by
  simp only [L2.inner_def]
  constructor <;>
  · refine integral_congr_ae ?_
    filter_upwards [hB g, hB h] with p h1 h2
    rw [h1, h2]
    by_cases hp : p ∈ U <;> simp [hp]

/-- The new stream is a field of the combined noise. -/
theorem NewLaw.proof : NewLaw.Stmt := by
  intro φ μ _ γ Ω _ P _ W ψ hW hψ k S Y hS hdis hY
  set U : Set NoisePoint := ⋃ j, S j with hU
  obtain ⟨B, hB⟩ := exists_restrict μ (MeasurableSet.iUnion fun j => (hS j).1 : MeasurableSet U)
  have q1 : Measure.QuasiMeasurePreserving (Prod.fst : Ω × Ω → Ω) (P.prod P) P :=
    Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving (Prod.snd : Ω × Ω → Ω) (P.prod P) P :=
    Measure.quasiMeasurePreserving_snd
  have hmap1 : (P.prod P).map Prod.fst = P := by simp
  have hmap2 : (P.prod P).map Prod.snd = P := by simp
  have hiso : ∀ f : Ω × Ω → Ω, Measurable f → (P.prod P).map f = P →
      IsIsonormal (fun h x => W h (f x)) (P.prod P) := fun f hf hfm => by
    refine ⟨fun h => (hW.measurable h).comp hf, ?_, fun h => ?_, fun g h => ?_⟩
    · refine ⟨fun I => ?_⟩
      have h1 := hW.isGaussianProcess.hasGaussianLaw I
      have hIm : Measurable fun ω => I.restrict fun t => W t ω :=
        measurable_pi_iff.2 fun i => hW.measurable _
      refine ⟨(hIm.comp hf).aemeasurable, ?_⟩
      have h2 : (P.prod P).map (fun x => I.restrict fun t => W t (f x)) =
          P.map fun ω => I.restrict fun t => W t ω := by
        conv_rhs => rw [← hfm]
        rw [Measure.map_map hIm hf]
        rfl
      exact h2 ▸ h1.isGaussian_map
    · rw [← hW.integral_eq_zero h]
      conv_rhs => rw [← hfm]
      rw [integral_map hf.aemeasurable (hW.measurable h).aestronglyMeasurable]
    · rw [← hW.integral_mul g h]
      conv_rhs => rw [← hfm]
      exact (integral_map (f := fun ω => W g ω * W h ω) hf.aemeasurable
        ((hW.measurable g).mul (hW.measurable h)).aestronglyMeasurable).symm
  have hW1 := hiso Prod.fst measurable_fst hmap1
  have hW2 := hiso Prod.snd measurable_snd hmap2
  have hind : IndepFun (fun (x : Ω × Ω) g => W g x.1) (fun (x : Ω × Ω) g => W g x.2)
      (P.prod P) :=
    indepFun_prod (X := fun ω g => W g ω) (Y := fun ω g => W g ω) hW.path_measurable
      hW.path_measurable
  have hWn := NoiseCombine.proof _ _ _ _ _ _ hW1 hW2 hind (.id ℝ _ - B) B fun g h => by
    simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right]
    rw [(restrict_inner hB g h).1, (restrict_inner hB g h).2]
    ring
  have hsm : ∀ f : Ω × Ω → Ω, Measurable f → ∀ x : Plane, Measurable fun y => ψ (f y) x :=
    fun f hf x => (ContinuousMap.measurable_iff_eval.1 hψ.measurable x).comp hf
  have hYm : ∀ f : Ω × Ω → Ω, Measurable f → ∀ (j : Fin k) (x : Plane),
      Measurable fun y => Y j (f y) x :=
    fun f hf j x => (ContinuousMap.measurable_iff_eval.1 (hY j).measurable x).comp hf
  have hN : IsFieldOf (tildeKernel γ φ) (fun h (x : Ω × Ω) =>
      W ((ContinuousLinearMap.id ℝ (NoiseSpace μ) - B) h) x.1 + W (B h) x.2) (P.prod P)
      fun x => ψ x.1 + ∑ j, (Y j x.2 - Y j x.1) := by
    refine ⟨ContinuousMap.measurable_iff_eval.2 fun x => ?_, fun x => ?_⟩
    · simp only [ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.sub_apply]
      exact (hsm _ measurable_fst x).add (Finset.measurable_fun_sum _ fun j _ =>
        (hYm _ measurable_snd j x).sub (hYm _ measurable_fst j x))
    obtain ⟨g, hg, hgψ⟩ := hψ.eval x
    refine ⟨g, hg, ?_⟩
    obtain ⟨G, hG, hGY⟩ := NoiseInt.sum hW (fun _ : Fin k => (1 : ℝ))
      fun j => NoiseInt.of_field (hY j) x
    have hGB : G = B g := by
      refine Lp.ext ?_
      filter_upwards [hG, hB g, hg] with p h1 h2 h3
      rw [h1, h2]
      simp only [one_mul, partKernel]
      by_cases hp : p ∈ U
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
        rw [indicator_of_mem hp, h3, Finset.sum_eq_single j, indicator_of_mem hj, tildeKernel,
          ite_eq_right (not_lt.2 ((hS j).2 hj)), sub_zero]
        · intro l _ hl
          exact indicator_of_notMem (fun h => disjoint_left.1 (hdis hl) h hj) _
        · simp
      · rw [indicator_of_notMem hp]
        exact Finset.sum_eq_zero fun j _ =>
          indicator_of_notMem (fun h => hp (mem_iUnion.2 ⟨j, h⟩)) _
    rw [hGB] at hGY
    filter_upwards [q1.ae_eq_comp hgψ, q1.ae_eq_comp hGY, q2.ae_eq_comp hGY,
      q1.ae_eq_comp (hW.sub_ae g (B g))] with y h1 h2 h3 h4
    simp only [Function.comp_apply, one_mul] at h1 h2 h3 h4
    simp only [ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.sub_apply,
      Finset.sum_sub_distrib, sub_apply, ContinuousLinearMap.id_apply]
    rw [h1, h2, h3, h4]
    ring
  exact FieldLaw.proof μ _ _ _ _ _ _ hWn hW _ _ _ _ hN hψ fun _ _ => rfl

end PlanarASD
