module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Background.Gauss.Shift
import PlanarASD.Proofs.Field.AssemblyFields
import PlanarASD.Proofs.Gauss.Comparison.Cylinder
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import PlanarASD.Proofs.Gauss.Isonormal.Targets
import PlanarASD.Proofs.Gauss.Shift.Smooth
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # The support of the stream

Proof of `StreamSupport.Stmt` (Lemma 4.3 (ii)), from `KernelIncrement.Stmt` and `FieldLaw.Stmt`. As
in the paper: an independent copy and the separability of `C(ℝ², ℝ)` give the small ball around
zero, and the shift of `SmoothShift` moves it, by Lemma 4.5 with `E` the whole space. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace PlanarASD.Support

variable {μ : Measure ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : NoiseSpace μ → Ω → ℝ}

/-- An isonormal family read through a measure preserving map is isonormal. -/
private theorem isIsonormal_comp {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'}
    (hW : IsIsonormal W P) {T : Ω' → Ω} (hT : MeasurePreserving T Q P) :
    IsIsonormal (fun h ω => W h (T ω)) Q := by
  have hint : ∀ f : Ω → ℝ, Measurable f → ∫ ω, f (T ω) ∂Q = ∫ ω, f ω ∂P := by
    intro f hf
    rw [← hT.map_eq, integral_map hT.aemeasurable hf.aestronglyMeasurable]
  refine ⟨fun h => (hW.measurable h).comp hT.measurable, ⟨fun I => ?_⟩, fun h => ?_,
    fun g h => ?_⟩
  · refine ⟨(measurable_pi_iff.2 fun i : I =>
      (hW.measurable _).comp hT.measurable).aemeasurable, ?_⟩
    have hm : Measurable fun ω => I.restrict (W · ω) :=
      measurable_pi_iff.2 fun i => hW.measurable _
    have e : Q.map (fun ω => I.restrict fun h => W h (T ω)) =
        P.map (fun ω => I.restrict (W · ω)) := by
      rw [← hT.map_eq, Measure.map_map hm hT.measurable]
      rfl
    rw [e]
    exact (hW.isGaussianProcess.hasGaussianLaw I).isGaussian_map
  · rw [hint _ (hW.measurable h), hW.integral_eq_zero]
  · rw [hint (fun ω => W g ω * W h ω) ((hW.measurable g).mul (hW.measurable h)),
      hW.integral_mul]

/-- The small ball around zero: the field has positive probability to be smaller than `δ` on a
compact set. -/
private theorem smallBall_pos (hFL : FieldLaw.Stmt) [IsFiniteMeasure μ] [IsProbabilityMeasure P]
    (hW : IsIsonormal W P) {k : Plane → NoisePoint → ℝ} {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsFieldOf k W P ψ) {K : Set Plane} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    0 < P {ω | ∀ x ∈ K, |ψ ω x| < δ} := by
  -- a ball of radius `δ / 2` with positive probability
  set U : C(Plane, ℝ) → Set C(Plane, ℝ) := fun f0 => {f | ∀ x ∈ K, |f x - f0 x| < δ / 2} with hU
  have hopen : ∀ (f0 : C(Plane, ℝ)) (r : ℝ),
      IsOpen {f : C(Plane, ℝ) | ∀ x ∈ K, |f x - f0 x| < r} := by
    intro f0 r
    have h1 : IsOpen {f : C(Plane, ℝ) | MapsTo f K (Metric.ball 0 r)} :=
      ContinuousMap.isOpen_setOfPred_mapsTo hK Metric.isOpen_ball
    have h2 := h1.preimage (continuous_sub_right f0)
    have e : {f : C(Plane, ℝ) | ∀ x ∈ K, |f x - f0 x| < r} =
        (fun f => f - f0) ⁻¹' {f : C(Plane, ℝ) | MapsTo f K (Metric.ball 0 r)} := by
      ext f
      simp [MapsTo]
    rw [e]
    exact h2
  set d := TopologicalSpace.denseSeq C(Plane, ℝ) with hd
  have hcover : ∀ ω, ∃ n, ψ ω ∈ U (d n) := by
    intro ω
    have h1 : ψ ω ∈ U (ψ ω) := fun x _ => by
      rw [sub_self, abs_zero]
      exact half_pos hδ
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq C(Plane, ℝ)).exists_mem_open
      (hopen (ψ ω) (δ / 2)) ⟨_, h1⟩
    exact ⟨n, fun x hx => by
      rw [abs_sub_comm]
      exact hn x hx⟩
  obtain ⟨n, hn⟩ : ∃ n, 0 < P {ω | ψ ω ∈ U (d n)} := by
    refine exists_measure_pos_of_not_measure_iUnion_null fun h => ?_
    have e : (⋃ n, {ω | ψ ω ∈ U (d n)}) = univ :=
      eq_univ_of_forall fun ω => mem_iUnion.2 (hcover ω)
    rw [e, measure_univ] at h
    exact one_ne_zero h
  -- the independent copy
  set Q : Measure (Ω × Ω) := P.prod P with hQ
  set c : ℝ := (Real.sqrt 2)⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (Real.sqrt_nonneg 2)
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [hc, inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have hc1 : c ≤ 1 := by nlinarith
  set A : NoiseSpace μ →L[ℝ] NoiseSpace μ := c • ContinuousLinearMap.id ℝ _ with hA
  set V : NoiseSpace μ → Ω × Ω → ℝ := fun h ω => W (A h) ω.1 + W ((-A) h) ω.2 with hVdef
  have hW1 : IsIsonormal (fun h (ω : Ω × Ω) => W h ω.1) Q :=
    isIsonormal_comp hW measurePreserving_fst
  have hW2 : IsIsonormal (fun h (ω : Ω × Ω) => W h ω.2) Q :=
    isIsonormal_comp hW measurePreserving_snd
  have hV : IsIsonormal V Q := by
    refine NoiseCombine.proof _ _ _ Q _ _ hW1 hW2
      (indepFun_prod hW.path_measurable hW.path_measurable) A (-A) fun g h => ?_
    simp only [hA, neg_apply, smul_apply, ContinuousLinearMap.id_apply, inner_neg_left,
      inner_neg_right, neg_neg, real_inner_smul_left, real_inner_smul_right]
    linear_combination (2 * ⟪g, h⟫_ℝ) * hc2
  have hsmul : ∀ (a : ℝ) (g : NoiseSpace μ), W (a • g) =ᵐ[P] fun ω => a * W g ω := by
    intro a g
    have h := Comparison.linear_ae hW (fun _ : Fin 1 => a) fun _ => g
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h
  set Φ : Ω × Ω → C(Plane, ℝ) := fun ω => c • (ψ ω.1 - ψ ω.2) with hΦdef
  have hΦ : IsFieldOf k V Q Φ := by
    refine ⟨?_, fun x => ?_⟩
    · exact ((hψ.measurable.comp measurable_fst).sub
        (hψ.measurable.comp measurable_snd)).const_smul c
    obtain ⟨g, hg, hgW⟩ := hψ.eval x
    refine ⟨g, hg, ?_⟩
    have h1 : ∀ᵐ ω ∂Q, ψ ω.1 x = W g ω.1 ∧ W (c • g) ω.1 = c * W g ω.1 :=
      Measure.quasiMeasurePreserving_fst.ae (hgW.and (hsmul c g))
    have h2 : ∀ᵐ ω ∂Q, ψ ω.2 x = W g ω.2 ∧ W ((-c) • g) ω.2 = -c * W g ω.2 :=
      Measure.quasiMeasurePreserving_snd.ae (hgW.and (hsmul (-c) g))
    filter_upwards [h1, h2] with ω a b
    have e1 : A g = c • g := rfl
    have e2 : (-A) g = (-c) • g := by rw [neg_smul]; rfl
    simp only [hΦdef, hVdef, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul, e1,
      e2, a.1, a.2, b.1, b.2]
    ring
  have hlaw : P.map ψ = Q.map Φ := hFL μ Ω (Ω × Ω) P Q W V hW hV k k ψ Φ hψ hΦ fun _ _ => rfl
  set B : Set C(Plane, ℝ) := {f | ∀ x ∈ K, |f x| < δ} with hB
  have hBm : MeasurableSet B := by
    have := (hopen 0 δ).measurableSet
    simpa only [ContinuousMap.zero_apply, sub_zero] using this
  have hPQ : P {ω | ψ ω ∈ B} = Q {ω | Φ ω ∈ B} := by
    have h := congrArg (fun ν : Measure C(Plane, ℝ) => ν B) hlaw
    simp only [Measure.map_apply hψ.measurable hBm, Measure.map_apply hΦ.measurable hBm] at h
    exact h
  change 0 < P {ω | ψ ω ∈ B}
  rw [hPQ]
  refine lt_of_lt_of_le (b := Q ({ω | ψ ω ∈ U (d n)} ×ˢ {ω | ψ ω ∈ U (d n)})) ?_
    (measure_mono fun ω hω x hx => ?_)
  · rw [hQ, Measure.prod_prod]
    exact ENNReal.mul_pos hn.ne' hn.ne'
  have h1 := hω.1 x hx
  have h2 := hω.2 x hx
  have h3 : |ψ ω.1 x - ψ ω.2 x| < δ := by
    have h4 := abs_sub_le (ψ ω.1 x) (d n x) (ψ ω.2 x)
    rw [abs_sub_comm (d n x)] at h4
    linarith
  simp only [hΦdef, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hc0]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hc1) h3

end PlanarASD.Support

namespace PlanarASD

/-- Lemma 4.3 (ii), from the variance bounds of the kernels and from the fact that
the law of a field depends only on its covariance. -/
theorem StreamSupport.proof_of (hKI : KernelIncrement.Stmt) (hFL : FieldLaw.Stmt) :
    StreamSupport.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ F hF hFc R δ hδ
  obtain ⟨W, hW, hf⟩ := hψ
  set b : ℝ := min γ (1 - γ) with hb
  have hb0 : 0 < b := lt_min hγ.1 (by linarith [hγ.2])
  have hγb : γ ∈ Icc b (1 - b) := ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨C, hC⟩ := SmoothShift.proof_of hKI φ μ hφ hμ b hb0
  obtain ⟨⟨h, -, hh⟩, -⟩ := hC γ hγb F hF hFc
  set G : C(Plane, ℝ) := ⟨fun x => F x - F 0, hF.continuous.sub continuous_const⟩ with hG
  set B : Set C(Plane, ℝ) := {f | ∀ x ∈ Metric.closedBall (0 : Plane) R, |f x| < δ} with hB
  have hBm : MeasurableSet B := by
    have h1 : IsOpen {f : C(Plane, ℝ) |
        MapsTo f (Metric.closedBall (0 : Plane) R) (Metric.ball 0 δ)} :=
      ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_closedBall _ _) Metric.isOpen_ball
    have e : B = {f : C(Plane, ℝ) |
        MapsTo f (Metric.closedBall (0 : Plane) R) (Metric.ball 0 δ)} := by
      ext f
      simp [hB, MapsTo]
    rw [e]
    exact h1.measurableSet
  set T : Set C(Plane, ℝ) := (fun f => f - G) ⁻¹' B with hT
  have hTm : MeasurableSet T := (continuous_sub_right G).measurable hBm
  have key := FieldRelativeShift.proof_of CameronMartin.proof μ Ω P W hW _ ψ hf h G hh B univ T
    hBm MeasurableSet.univ (fun _ => Iff.rfl) (subset_univ _) fun f hf' => by
      rw [hT, mem_preimage, add_sub_cancel_right]
      exact hf'
  have hpos : 0 < P {ω | ψ ω ∈ B} :=
    Support.smallBall_pos hFL hW hf (isCompact_closedBall _ _) hδ
  have hTpos : 0 < P {ω | ψ ω ∈ T} := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, mul_zero] at key
    exact (ENNReal.pow_pos hpos 2).ne' (nonpos_iff_eq_zero.1 key)
  have e : {ω | ψ ω ∈ T} =
      {ω | ∀ x ∈ Metric.closedBall (0 : Plane) R, |ψ ω x - F x + F 0| < δ} := by
    ext ω
    refine forall₂_congr fun x _ => ?_
    have h1 : (ψ ω - G) x = ψ ω x - F x + F 0 := by
      change ψ ω x - (F x - F 0) = ψ ω x - F x + F 0
      ring
    rw [h1]
  rwa [e] at hTpos

end PlanarASD
