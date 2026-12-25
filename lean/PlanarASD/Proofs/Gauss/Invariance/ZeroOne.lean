module

public import PlanarASD.Defs.Shells
import PlanarASD.Proofs.Gauss.Chaining.FieldExists
import PlanarASD.Proofs.Gauss.Comparison.Cylinder
import PlanarASD.Proofs.Gauss.Invariance.Symmetry
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # The zero-one law of the triadic scaling

Tool for the proof of Corollary 1.1: an event of the stream that is invariant
under `f ↦ 3^{-γ} f(3 ·)` has probability zero or one. The scaling shifts the shells of the noise.
So an event of finitely many shells and its shifts are independent after finitely many steps, and
every event of the stream is approximated by such events. No coordinates are used. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PlanarASD.Invariance

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : NoiseSpace μ → Ω → ℝ}

omit [IsFiniteMeasure μ] in
/-- An isometry of the noise space does not change the law of the noise paths. -/
private theorem map_path_isometry (hW : IsIsonormal W P) [IsProbabilityMeasure P]
    (A : NoiseSpace μ →ₗᵢ[ℝ] NoiseSpace μ) :
    P.map (fun ω g => W (A g) ω) = P.map (fun ω g => W g ω) := by
  have hm1 : Measurable fun ω g => W (A g) ω := measurable_pi_iff.2 fun g => hW.measurable _
  refine (map_eq_iff_forall_finset_map_restrict_eq (X := fun g => W (A g)) (Y := W)
    hm1.aemeasurable hW.path_measurable.aemeasurable).2 fun I => ?_
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : I → ℝ := fun i => L (Pi.single i 1) with hc
  have hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have key : ∀ (e : I → NoiseSpace μ), (P.map fun ω (i : I) => W (e i) ω).map L =
      (gaussianReal 0 1).map (‖∑ i, c i • e i‖ * ·) := by
    intro e
    have hm : Measurable fun ω (i : I) => W (e i) ω := measurable_pi_iff.2 fun i => hW.measurable _
    rw [Measure.map_map L.continuous.measurable hm, ← Chaining.isonormal_map_eq hW]
    refine Measure.map_congr ?_
    filter_upwards [Comparison.linear_ae hW c e] with ω hω
    rw [Function.comp_apply, hL, hω]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  have h1 := key fun i => A i
  have h2 := key fun i => (i : NoiseSpace μ)
  have hn : ‖∑ i : I, c i • A i‖ = ‖∑ i : I, c i • (i : NoiseSpace μ)‖ := by
    rw [← A.norm_map (∑ i : I, c i • (i : NoiseSpace μ)), map_sum]
    simp only [map_smul]
  rw [hn] at h1
  exact congrArg (fun ν : Measure ℝ => charFun ν 1) (h1.trans h2.symm)

private theorem measurableSet_shells (J : Set ℤ) : MeasurableSet (shells J) :=
  measurable_fst (MeasurableSet.of_discrete (s := J))

/-- The part of a vector of the noise space on the shells `-K ≤ k ≤ K`. -/
private noncomputable def trunc (K : ℕ) (g : NoiseSpace μ) : NoiseSpace μ :=
  ((Lp.memLp g).indicator (measurableSet_shells (Icc (-(K : ℤ)) K))).toLp
    ((shells (Icc (-(K : ℤ)) K)).indicator g)

omit [IsFiniteMeasure μ] in
private theorem coeFn_trunc (K : ℕ) (g : NoiseSpace μ) :
    trunc K g =ᵐ[noiseMeasure μ] (shells (Icc (-(K : ℤ)) K)).indicator g :=
  MemLp.coeFn_toLp _

omit [IsFiniteMeasure μ] in
private theorem tendsto_trunc (g : NoiseSpace μ) :
    Tendsto (fun K => ‖trunc K g - g‖) atTop (𝓝 0) := by
  set s : ℕ → Set NoisePoint := fun K => (shells (Icc (-(K : ℤ)) K))ᶜ with hs
  have hsm : ∀ K, MeasurableSet (s K) := fun K => (measurableSet_shells _).compl
  have hanti : Antitone s := by
    intro a b hab
    refine compl_subset_compl.2 fun p hp => ?_
    simp only [shells, mem_ofPred_eq, mem_Icc] at hp ⊢
    omega
  have hempty : ⋂ K, s K = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    refine mem_iInter.1 hp p.1.natAbs ?_
    simp only [shells, mem_ofPred_eq, mem_Icc]
    omega
  have h1 : Tendsto (fun K => ∫ p in s K, g p ^ 2 ∂noiseMeasure μ) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := noiseMeasure μ) (f := fun p => g p ^ 2) hsm
      hanti ⟨0, (Lp.memLp g).integrable_sq.integrableOn⟩
    rwa [hempty, setIntegral_empty] at h
  have h2 : ∀ K, ‖trunc K g - g‖ ^ 2 = ∫ p in s K, g p ^ 2 ∂noiseMeasure μ := by
    intro K
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator (hsm K)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (trunc K g) g, coeFn_trunc K g] with p a b
    simp only [RCLike.inner_apply, conj_trivial, a, Pi.sub_apply, b]
    by_cases hp : p ∈ shells (Icc (-(K : ℤ)) K)
    · rw [indicator_of_mem hp, indicator_of_notMem (show p ∉ s K from fun h => h hp), sub_self,
        mul_zero]
    · rw [indicator_of_notMem hp, indicator_of_mem (show p ∈ s K from hp)]
      ring
  have h3 := (h1.congr fun K => (h2 K).symm).sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h3

private theorem measurePreserving_lower (m : ℤ) :
    MeasurePreserving (fun p : NoisePoint => (p.1 - m, p.2))
      (noiseMeasure μ) (noiseMeasure μ) :=
  (measurePreserving_sub_right Measure.count m).prod (MeasurePreserving.id _)

/-- The shift of the shells by `m`. -/
private noncomputable def shellShift (m : ℤ) : NoiseSpace μ →ₗᵢ[ℝ] NoiseSpace μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun p : NoisePoint => (p.1 - m, p.2)) (measurePreserving_lower m)

private theorem coeFn_shellShift (m : ℤ) (g : NoiseSpace μ) :
    shellShift m g =ᵐ[noiseMeasure μ] fun p => g (p.1 - m, p.2) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_lower m)

/-- Far shifted shells are orthogonal to the shells near the origin. -/
private theorem inner_trunc_shift (K : ℕ) (m : ℤ) (hm : 2 * (K : ℤ) < m) (a b : NoiseSpace μ) :
    ⟪trunc K a, shellShift m (trunc K b)⟫_ℝ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_trunc K a, coeFn_shellShift m (trunc K b),
    (measurePreserving_lower (μ := μ) m).quasiMeasurePreserving.ae (coeFn_trunc K b)]
    with p h1 h2 h3
  simp only [RCLike.inner_apply, conj_trivial, h1, h2, h3, Pi.zero_apply]
  by_cases hp : p ∈ shells (Icc (-(K : ℤ)) K)
  · have : (p.1 - m, p.2) ∉ shells (Icc (-(K : ℤ)) K) := by
      simp only [shells, mem_ofPred_eq, mem_Icc] at hp ⊢
      omega
    rw [indicator_of_notMem this, zero_mul]
  · rw [indicator_of_notMem hp, mul_zero]

omit [IsFiniteMeasure μ] in
/-- The values on finitely many truncated vectors approximate the values, in `L¹` after a bounded
continuous function. -/
private theorem exists_trunc (hW : IsIsonormal W P) [IsProbabilityMeasure P] {ι : Type*}
    [Fintype ι] (e : ι → NoiseSpace μ) {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hf1 : ∀ v, f v ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∫ ω, |f (fun i => W (e i) ω) - f (fun i => W (trunc K (e i)) ω)| ∂P < ε := by
  classical
  set X : Ω → ι → ℝ := fun ω i => W (e i) ω with hX
  set Y : ℕ → Ω → ι → ℝ := fun K ω i => W (trunc K (e i)) ω with hY
  have hXm : Measurable X := measurable_pi_iff.2 fun i => hW.measurable _
  have hYm : ∀ K, Measurable (Y K) := fun K => measurable_pi_iff.2 fun i => hW.measurable _
  have hd : ∀ K i, eLpNorm (fun ω => W (trunc K (e i)) ω - W (e i) ω) 2 P =
      ENNReal.ofReal ‖trunc K (e i) - e i‖ := by
    intro K i
    have h1 : (fun ω => W (trunc K (e i)) ω - W (e i) ω) =ᵐ[P] W (trunc K (e i) - e i) :=
      (Chaining.isonormal_sub_ae hW _ _).symm
    rw [eLpNorm_congr_ae h1, ← Lp.enorm_toLp (hW.memLp (trunc K (e i) - e i)),
      ← ofReal_norm]
    congr 1
    have h2 : ‖(hW.memLp (trunc K (e i) - e i)).toLp _‖ ^ 2 = ‖trunc K (e i) - e i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def,
        ← hW.integral_mul]
      have h3 := (hW.memLp (trunc K (e i) - e i)).coeFn_toLp
      refine integral_congr_ae (h3.mono fun ω hω => ?_)
      simp only [RCLike.inner_apply, conj_trivial, hω]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have hL : Tendsto (fun K => eLpNorm (Y K - X) 2 P) atTop (𝓝 0) := by
    have hle : ∀ K, eLpNorm (Y K - X) 2 P ≤
        ∑ i, ENNReal.ofReal ‖trunc K (e i) - e i‖ := by
      intro K
      have h1 : Y K - X = ∑ i, fun ω => (Pi.single i (W (trunc K (e i)) ω - W (e i) ω) :
          ι → ℝ) := by
        funext ω
        rw [Finset.sum_apply]
        exact (Finset.univ_sum_single (fun i => Y K ω i - X ω i)).symm
      rw [h1]
      refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← hd K i]
      refine eLpNorm_mono_ae ?_ (Eventually.of_forall fun ω => (Pi.norm_single _).le)
      exact (Continuous.comp_aestronglyMeasurable
        (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i).continuous
        ((hW.measurable _).sub (hW.measurable _)).aestronglyMeasurable)
    have h0 : Tendsto (fun K => ∑ i, ENNReal.ofReal ‖trunc K (e i) - e i‖) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
        ENNReal.tendsto_ofReal (tendsto_trunc (e i))
      simpa only [ENNReal.ofReal_zero, Finset.sum_const_zero] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hle
  have hmeas : TendstoInMeasure P Y atTop X :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL
  obtain ⟨ns, -, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hlim : Tendsto (fun j => ∫ ω, |f (X ω) - f (Y (ns j) ω)| ∂P) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => ((hf.comp_aestronglyMeasurable hXm.aestronglyMeasurable).sub
        (hf.comp_aestronglyMeasurable (hYm _).aestronglyMeasurable)).norm)
      (integrable_const 1) (fun j => Eventually.of_forall fun ω => ?_) ?_
    · have h1 := hf1 (X ω)
      have h2 := hf1 (Y (ns j) ω)
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · refine hae.mono fun ω hω => ?_
      have := ((hf.tendsto (X ω)).comp hω).const_sub (f (X ω))
      simpa only [Function.comp_apply, sub_self, abs_zero] using this.abs
  rw [integral_zero] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨ns j, hj⟩

/-- A function of finitely many coordinates approximates a set of sequences. -/
private theorem exists_approx (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] {s : Set (ℕ → ℝ)}
    (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℕ) (f : (I → ℝ) → ℝ), Continuous f ∧ (∀ v, f v ∈ Icc (0 : ℝ) 1) ∧
      ∫ v, |s.indicator (fun _ => (1 : ℝ)) v - f (I.restrict v)| ∂ν < ε := by
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨t, ht, hts⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν)
    (C := measurableCylinders fun _ : ℕ => ℝ) isSetRing_measurableCylinders
    ⟨{univ}, countable_singleton _, by
      simpa using univ_mem_measurableCylinders (fun _ : ℕ => ℝ), by simp⟩
    generateFrom_measurableCylinders.symm hs hε2
  obtain ⟨I, C, hC, rfl⟩ := (mem_measurableCylinders t).1 ht
  have hIm : Measurable (I.restrict : (ℕ → ℝ) → (I → ℝ)) := Finset.measurable_restrict I
  set νI := ν.map I.restrict with hνI
  have : IsProbabilityMeasure νI :=
    (Measure.isProbabilityMeasure_map_iff hIm.aemeasurable).2 inferInstance
  have hi : Integrable (C.indicator fun _ => (1 : ℝ)) νI := (integrable_const 1).indicator hC
  obtain ⟨g, hg, hgi⟩ := hi.exists_boundedContinuous_lintegral_sub_le hε2.ne'
  set f : (I → ℝ) → ℝ := fun v => max 0 (min 1 (g v)) with hf
  have hfc : Continuous f := continuous_const.max (continuous_const.min g.continuous)
  have hf1 : ∀ v, f v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨I, f, hfc, hf1, ?_⟩
  set a : (ℕ → ℝ) → ℝ := s.indicator fun _ => 1 with ha
  set b : (ℕ → ℝ) → ℝ := (cylinder I C).indicator fun _ => 1 with hb
  have hcm : MeasurableSet (cylinder I C) := MeasurableSet.cylinder (α := fun _ : ℕ => ℝ) I hC
  have hai : Integrable a ν := (integrable_const 1).indicator hs
  have hbi : Integrable b ν := (integrable_const 1).indicator hcm
  have hfi : Integrable (fun v => f (I.restrict v)) ν := by
    refine Integrable.of_bound (hfc.measurable.comp hIm).aestronglyMeasurable 1
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (hf1 _).1]
    exact (hf1 _).2
  have h1 : ∫ v, |a v - b v| ∂ν < ε / 2 := by
    have e : ∀ v, |a v - b v| = (symmDiff (cylinder I C) s).indicator (fun _ => (1 : ℝ)) v := by
      intro v
      by_cases h1 : v ∈ s <;> by_cases h2 : v ∈ cylinder I C <;>
        simp [ha, hb, indicator, mem_symmDiff, h1, h2]
    simp_rw [e]
    rw [integral_indicator_const _ (hcm.symmDiff hs), smul_eq_mul, mul_one, measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal hts
  have h2 : ∫ v, |b v - f (I.restrict v)| ∂ν ≤ ε / 2 := by
    set c : (I → ℝ) → ℝ := C.indicator fun _ => 1 with hc
    have hcf : AEStronglyMeasurable (fun w => |c w - f w|) νI :=
      (hi.aestronglyMeasurable.sub hfc.aestronglyMeasurable).norm
    have e : ∫ v, |b v - f (I.restrict v)| ∂ν = ∫ w, |c w - f w| ∂νI :=
      (integral_map (f := fun w => |c w - f w|) hIm.aemeasurable hcf).symm
    have hle : ∫⁻ w, ‖c w - f w‖ₑ ∂νI ≤ ENNReal.ofReal (ε / 2) := by
      refine le_trans (lintegral_mono fun w => ?_) hg
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 : 0 ≤ c w ∧ c w ≤ 1 := by
        by_cases hw : w ∈ C <;> simp [hc, hw]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hf]
      simp only
      rcases le_total (g w) 0 with h3 | h3
      · rw [min_eq_right (h3.trans zero_le_one), max_eq_left h3, sub_zero, abs_of_nonneg h0.1,
          abs_of_nonneg (by linarith)]
        linarith
      rcases le_total (g w) 1 with h4 | h4
      · rw [min_eq_right h4, max_eq_right h3]
      · rw [min_eq_left h4, max_eq_right zero_le_one, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
    rw [e]
    have h5 := integral_norm_eq_lintegral_enorm
      (hi.aestronglyMeasurable.sub hfc.aestronglyMeasurable : AEStronglyMeasurable (c - f) νI)
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h5
    rw [h5]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have h3 : ∫ v, |a v - f (I.restrict v)| ∂ν ≤
      ∫ v, |a v - b v| ∂ν + ∫ v, |b v - f (I.restrict v)| ∂ν := by
    have i1 : Integrable (fun v => |a v - b v|) ν := (hai.sub hbi).abs
    have i2 : Integrable (fun v => |b v - f (I.restrict v)|) ν := (hbi.sub hfi).abs
    rw [← integral_add i1 i2]
    exact integral_mono (hai.sub hfi).abs (i1.add i2) fun v => abs_sub_le _ _ _
  linarith

/-- The zero-one law for a family of vectors of the noise whose values are moved by the shifts of
the shells without changing an event. -/
private theorem measure_zero_or_one (hW : IsIsonormal W P) [IsProbabilityMeasure P]
    (g : ℕ → NoiseSpace μ) {s : Set (ℕ → ℝ)} (hs : MeasurableSet s)
    (hinv : ∀ m : ℕ, ∀ᵐ ω ∂P,
      ((fun n => W (shellShift (m : ℤ) (g n)) ω) ∈ s ↔ (fun n => W (g n) ω) ∈ s)) :
    P {ω | (fun n => W (g n) ω) ∈ s} = 0 ∨ P {ω | (fun n => W (g n) ω) ∈ s} = 1 := by
  set X : Ω → ℕ → ℝ := fun ω n => W (g n) ω with hX
  have hXm : Measurable X := measurable_pi_iff.2 fun n => hW.measurable _
  set E : Set Ω := {ω | X ω ∈ s} with hE
  have hEm : MeasurableSet E := hXm hs
  set p : ℝ := P.real E with hp
  have hkey : ∀ ε : ℝ, 0 < ε → |p - p ^ 2| ≤ 8 * ε := by
    intro ε hε
    have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
    obtain ⟨I, f, hfc, hf1, hf⟩ := exists_approx (P.map X) hs hε
    obtain ⟨K, hK⟩ := exists_trunc hW (fun i : I => g i) hfc hf1 hε
    set m : ℕ := 2 * K + 1 with hm
    set U : Ω → ℝ := fun ω => f fun i : I => W (trunc K (g i)) ω with hU
    set V : Ω → ℝ := fun ω => f fun i : I => W (shellShift (m : ℤ) (trunc K (g i))) ω with hV
    set a : Ω → ℝ := E.indicator fun _ => 1 with ha
    have hUm : Measurable U := hfc.measurable.comp (measurable_pi_iff.2 fun i => hW.measurable _)
    have hVm : Measurable V := hfc.measurable.comp (measurable_pi_iff.2 fun i => hW.measurable _)
    have hbd : ∀ {Z : Ω → ℝ}, Measurable Z → (∀ ω, Z ω ∈ Icc (0 : ℝ) 1) → Integrable Z P :=
      fun {Z} hZ h => Integrable.of_bound hZ.aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (h ω).1]
          exact (h ω).2)
    have hUi : Integrable U P := hbd hUm fun ω => hf1 _
    have hVi : Integrable V P := hbd hVm fun ω => hf1 _
    have hai : Integrable a P := (integrable_const 1).indicator hEm
    have ha01 : ∀ ω, a ω ∈ Icc (0 : ℝ) 1 := fun ω => by
      by_cases h : ω ∈ E <;> simp [ha, h]
    have haf : ∫ ω, |a ω - f (fun i : I => W (g i) ω)| ∂P < ε := by
      have hmeas : AEStronglyMeasurable (fun v : ℕ → ℝ =>
          |s.indicator (fun _ => (1 : ℝ)) v - f (I.restrict v)|) (P.map X) :=
        (((measurable_const.indicator hs).sub
          (hfc.measurable.comp (Finset.measurable_restrict I))).norm).aestronglyMeasurable
      rw [integral_map hXm.aemeasurable hmeas] at hf
      exact hf
    have h1 : ∫ ω, |a ω - U ω| ∂P < 2 * ε := by
      have hfi : Integrable (fun ω => f fun i : I => W (g i) ω) P :=
        hbd (hfc.measurable.comp (measurable_pi_iff.2 fun i => hW.measurable _)) fun ω => hf1 _
      have i1 : Integrable (fun ω => |a ω - f (fun i : I => W (g i) ω)|) P := (hai.sub hfi).abs
      have i2 : Integrable (fun ω => |f (fun i : I => W (g i) ω) - U ω|) P := (hfi.sub hUi).abs
      have h3 : ∫ ω, |a ω - U ω| ∂P ≤ ∫ ω, |a ω - f (fun i : I => W (g i) ω)| ∂P +
          ∫ ω, |f (fun i : I => W (g i) ω) - U ω| ∂P := by
        rw [← integral_add i1 i2]
        exact integral_mono (hai.sub hUi).abs (i1.add i2) fun ω => abs_sub_le _ _ _
      have h4 : ∫ ω, |f (fun i : I => W (g i) ω) - U ω| ∂P < ε := hK
      linarith
    have hpath : ∀ F : (NoiseSpace μ → ℝ) → ℝ, Measurable F →
        ∫ ω, F (fun h => W (shellShift (m : ℤ) h) ω) ∂P = ∫ ω, F (fun h => W h ω) ∂P := by
      intro F hF
      have hm1 : Measurable fun ω h => W (shellShift (m : ℤ) h) ω :=
        measurable_pi_iff.2 fun h => hW.measurable _
      rw [← integral_map hm1.aemeasurable hF.aestronglyMeasurable,
        ← integral_map hW.path_measurable.aemeasurable hF.aestronglyMeasurable,
        map_path_isometry hW]
    have h2 : ∫ ω, |a ω - V ω| ∂P = ∫ ω, |a ω - U ω| ∂P := by
      set F : (NoiseSpace μ → ℝ) → ℝ := fun w =>
        |s.indicator (fun _ => (1 : ℝ)) (fun n => w (g n)) -
          f fun i : I => w (trunc K (g i))| with hF
      have hFm : Measurable F := by
        have h3 : Measurable fun (w : NoiseSpace μ → ℝ) n => w (g n) :=
          measurable_pi_iff.2 fun n => measurable_pi_apply _
        have h4 : Measurable fun (w : NoiseSpace μ → ℝ) (i : I) => w (trunc K (g i)) :=
          measurable_pi_iff.2 fun i => measurable_pi_apply _
        exact (((measurable_const.indicator hs).comp h3).sub (hfc.measurable.comp h4)).norm
      have h5 := hpath F hFm
      have h6 : ∫ ω, F (fun h => W (shellShift (m : ℤ) h) ω) ∂P = ∫ ω, |a ω - V ω| ∂P := by
        refine integral_congr_ae ((hinv m).mono fun ω hω => ?_)
        have h7 : s.indicator (fun _ => (1 : ℝ)) (fun n => W (shellShift (m : ℤ) (g n)) ω) =
            a ω := by
          have h8 : ω ∈ E ↔ (fun n => W (shellShift (m : ℤ) (g n)) ω) ∈ s := hω.symm
          by_cases h : ω ∈ E
          · rw [ha, indicator_of_mem h, indicator_of_mem (h8.1 h)]
          · rw [ha, indicator_of_notMem h, indicator_of_notMem (mt h8.2 h)]
        simp only [hF, hV, h7]
      have h9 : ∫ ω, F (fun h => W h ω) ∂P = ∫ ω, |a ω - U ω| ∂P := rfl
      rw [← h6, h5, h9]
    have h3 : ∫ ω, V ω ∂P = ∫ ω, U ω ∂P := by
      have hFm : Measurable fun w : NoiseSpace μ → ℝ => f fun i : I => w (trunc K (g i)) :=
        hfc.measurable.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
      exact hpath _ hFm
    have h4 : ∫ ω, U ω * V ω ∂P = (∫ ω, U ω ∂P) ^ 2 := by
      have hind : IndepFun U V P := by
        have h5 := hW.indepFun_of_orthogonal (S := range fun i : I => trunc K (g i))
          (T := range fun i : I => shellShift (m : ℤ) (trunc K (g i))) (by
            rintro - ⟨i, rfl⟩ - ⟨j, rfl⟩
            exact inner_trunc_shift K m (by omega) _ _)
        have h6 : Measurable fun v : range (fun i : I => trunc K (g i)) → ℝ =>
            f fun i => v ⟨_, mem_range_self i⟩ :=
          hfc.measurable.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
        have h7 : Measurable fun v :
              range (fun i : I => shellShift (m : ℤ) (trunc K (g i))) → ℝ =>
            f fun i => v ⟨_, mem_range_self i⟩ :=
          hfc.measurable.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
        exact h5.comp h6 h7
      rw [hind.integral_fun_mul_eq_mul_integral hUm.aestronglyMeasurable
        hVm.aestronglyMeasurable, h3, pow_two]
    have hpa : ∫ ω, a ω ∂P = p := by
      rw [ha, integral_indicator_const _ hEm, smul_eq_mul, mul_one]
    have h5 : |p - (∫ ω, U ω ∂P) ^ 2| ≤ 4 * ε := by
      have hUV : Integrable (fun ω => U ω * V ω) P := by
        refine hbd (hUm.mul hVm) fun ω => ?_
        have h6 := hf1 (fun i : I => W (trunc K (g i)) ω)
        have h7 := hf1 (fun i : I => W (shellShift (m : ℤ) (trunc K (g i))) ω)
        exact ⟨mul_nonneg h6.1 h7.1, (mul_le_of_le_one_left h7.1 h6.2).trans h7.2⟩
      rw [← h4, ← hpa, ← integral_sub hai hUV]
      refine (abs_integral_le_integral_abs).trans ?_
      have i1 : Integrable (fun ω => |a ω - U ω|) P := (hai.sub hUi).abs
      have i2 : Integrable (fun ω => |a ω - V ω|) P := (hai.sub hVi).abs
      have h6 : ∫ ω, |a ω - U ω * V ω| ∂P ≤ ∫ ω, |a ω - U ω| ∂P + ∫ ω, |a ω - V ω| ∂P := by
        rw [← integral_add i1 i2]
        refine integral_mono (hai.sub hUV).abs (i1.add i2) fun ω => ?_
        have haa : a ω = a ω * a ω := by
          by_cases h : ω ∈ E <;> simp [ha, h]
        have hu : U ω ∈ Icc (0 : ℝ) 1 := hf1 _
        have ha1 := ha01 ω
        calc |a ω - U ω * V ω| = |a ω * (a ω - V ω) + V ω * (a ω - U ω)| := by
              congr 1; linear_combination haa
          _ ≤ |a ω * (a ω - V ω)| + |V ω * (a ω - U ω)| := abs_add_le _ _
          _ ≤ |a ω - V ω| + |a ω - U ω| := by
              have hv : V ω ∈ Icc (0 : ℝ) 1 := hf1 _
              rw [abs_mul, abs_mul, abs_of_nonneg ha1.1, abs_of_nonneg hv.1]
              exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha1.2)
                (mul_le_of_le_one_left (abs_nonneg _) hv.2)
          _ = |a ω - U ω| + |a ω - V ω| := add_comm _ _
      linarith
    have h6 : |p - ∫ ω, U ω ∂P| ≤ 2 * ε := by
      rw [← hpa, ← integral_sub hai hUi]
      exact (abs_integral_le_integral_abs).trans h1.le
    have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hu01 : ∫ ω, U ω ∂P ∈ Icc (0 : ℝ) 1 := by
      refine ⟨integral_nonneg fun ω => (hf1 _).1, ?_⟩
      refine (integral_mono hUi (integrable_const 1) fun ω => (hf1 _).2).trans_eq ?_
      simp
    set q := ∫ ω, U ω ∂P with hq
    have h7 : |q ^ 2 - p ^ 2| ≤ 4 * ε := by
      rw [sq_sub_sq, abs_mul, abs_sub_comm q p]
      have h8 : |q + p| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg hu01.1 hp01.1)]
        linarith [hu01.2, hp01.2]
      calc |q + p| * |p - q| ≤ 2 * (2 * ε) :=
            mul_le_mul h8 h6 (abs_nonneg _) zero_le_two
        _ = 4 * ε := by ring
    calc |p - p ^ 2| ≤ |p - q ^ 2| + |q ^ 2 - p ^ 2| := abs_sub_le _ _ _
      _ ≤ 8 * ε := by linarith
  have h0 : p - p ^ 2 = 0 := by
    by_contra h
    have h1 := hkey (|p - p ^ 2| / 16) (div_pos (abs_pos.2 h) (by norm_num))
    linarith [abs_pos.2 h]
  have h1 : p * (1 - p) = 0 := by linear_combination h0
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h2)
  · refine Or.inr ?_
    have h3 : P.real E = 1 := by rw [← hp]; linarith
    rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h3

/-- An event of the stream that is invariant under the triadic scaling has probability zero or
one. -/
theorem measure_invariant_zero_or_one [IsProbabilityMeasure P] (hW : IsIsonormal W P)
    {φ : Plane → ℝ} (hμ : IsScaleMeasure μ) {γ : ℝ} {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsFieldOf (streamKernel γ φ) W P ψ) {S : Set C(Plane, ℝ)} (hS : MeasurableSet S)
    (hinv : ∀ f, rebase γ 0 3 f ∈ S ↔ f ∈ S) :
    P {ω | ψ ω ∈ S} = 0 ∨ P {ω | ψ ω ∈ S} = 1 := by
  set d : ℕ → Plane := TopologicalSpace.denseSeq Plane with hd
  set r : C(Plane, ℝ) → (ℕ → ℝ) := fun f n => f (d n) with hr
  have hrc : Continuous r := continuous_pi fun n => continuous_eval_const (d n)
  have hri : Function.Injective r := fun f g hfg =>
    ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq Plane).equalizer
      f.continuous g.continuous hfg)
  have hre : MeasurableEmbedding r := hrc.measurableEmbedding hri
  choose g hgk hgW using hψ.eval
  have hrs : MeasurableSet (r '' S) := hre.measurableSet_image.2 hS
  -- the invariance under all triadic scalings
  have hpow : ∀ (m : ℕ) (f : C(Plane, ℝ)), rebase γ 0 ((3 : ℝ) ^ m) f ∈ S ↔ f ∈ S := by
    intro m
    induction m with
    | zero =>
        intro f
        have h1 : rebase γ 0 ((3 : ℝ) ^ 0) f = f - .const _ (f 0) := by
          ext x
          simp [rebase]
        have h2 : rebase γ 0 3 (f - .const _ (f 0)) = rebase γ 0 3 f := by
          ext x
          simp [rebase]
        rw [h1, ← hinv, h2, hinv]
    | succ m ih =>
        intro f
        have h1 : rebase γ 0 ((3 : ℝ) ^ (m + 1)) f =
            rebase γ 0 3 (rebase γ 0 ((3 : ℝ) ^ m) f) := by
          ext x
          simp only [rebase, ContinuousMap.coe_mk, zero_add, smul_zero, sub_self, mul_zero,
            sub_zero, smul_smul]
          rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity), ← pow_succ']
          rw [← pow_succ]
        rw [h1, hinv, ih]
  have hE : ∀ᵐ ω ∂P, (ψ ω ∈ S ↔ (fun n => W (g (d n)) ω) ∈ r '' S) := by
    have h1 : ∀ᵐ ω ∂P, ∀ n, ψ ω (d n) = W (g (d n)) ω := ae_all_iff.2 fun n => hgW (d n)
    refine h1.mono fun ω hω => ?_
    have h2 : r (ψ ω) = fun n => W (g (d n)) ω := funext hω
    rw [← h2, hri.mem_set_image]
  have hshift : ∀ m : ℕ, ∀ᵐ ω ∂P,
      r (rebase γ 0 ((3 : ℝ) ^ m) (ψ ω)) = fun n => W (shellShift (m : ℤ) (g (d n))) ω := by
    intro m
    suffices h : ∀ n, ∀ᵐ ω ∂P, r (rebase γ 0 ((3 : ℝ) ^ m) (ψ ω)) n =
        W (shellShift (m : ℤ) (g (d n))) ω by
      exact (ae_all_iff.2 h).mono fun ω hω => funext hω
    intro n
    set c : ℝ := ((3 : ℝ) ^ m) ^ (-γ) with hc
    have h0 : shellShift (m : ℤ) (g (d n)) = c • (g (((3 : ℝ) ^ m) • d n) - g 0) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_shellShift (m : ℤ) (g (d n)),
        (measurePreserving_lower (μ := μ) (m : ℤ)).quasiMeasurePreserving.ae (hgk (d n)),
        Lp.coeFn_smul c (g (((3 : ℝ) ^ m) • d n) - g 0),
        Lp.coeFn_sub (g (((3 : ℝ) ^ m) • d n)) (g 0), hgk (((3 : ℝ) ^ m) • d n), hgk 0,
        ae_pos_scale hμ] with p a b c' d' e f' hp
      rw [a, b, c', Pi.smul_apply, d', Pi.sub_apply, e, f', smul_eq_mul]
      have h3m : (0 : ℝ) < 3 ^ m := by positivity
      have h0s : 0 ≤ scale p := mul_nonneg (zpow_nonneg (by norm_num) _) hp.le
      set q : NoisePoint := (p.1 - (m : ℤ), p.2) with hq
      have hsq : scale q = ((3 : ℝ) ^ m)⁻¹ * scale p := by
        simp only [hq, scale]
        rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
        ring
      have hsh : ∀ w : Plane, shellKernel γ φ w q =
          c * shellKernel γ φ (((3 : ℝ) ^ m) • w) p := by
        intro w
        have e1 : (scale q)⁻¹ • w = (scale p)⁻¹ • (((3 : ℝ) ^ m) • w) := by
          rw [smul_smul, hsq, mul_inv_rev, inv_inv]
        have e2 : q.2.2 = p.2.2 := rfl
        simp only [shellKernel]
        rw [e1, e2, hsq, Real.mul_rpow (inv_nonneg.2 h3m.le) h0s, Real.inv_rpow h3m.le, hc,
          Real.rpow_neg h3m.le, mul_assoc]
      simp only [streamKernel, hsh, smul_zero, sub_self, sub_zero, mul_sub]
    have h1 := isonormal_smul_sub hW c (g (((3 : ℝ) ^ m) • d n)) (g 0)
    rw [← h0] at h1
    filter_upwards [h1, hgW (((3 : ℝ) ^ m) • d n), hgW 0] with ω a b c'
    rw [a, ← b, ← c', hr]
    simp only [rebase, ContinuousMap.coe_mk, zero_add, hc]
  have hmain := measure_zero_or_one hW (fun n => g (d n)) hrs fun m => by
    filter_upwards [hshift m, hE] with ω a b
    rw [← a, hri.mem_set_image, hpow, b]
  have heq : P {ω | ψ ω ∈ S} = P {ω | (fun n => W (g (d n)) ω) ∈ r '' S} :=
    measure_congr (eventuallyEqSet_iff.2 hE)
  rwa [heq]

end PlanarASD.Invariance
