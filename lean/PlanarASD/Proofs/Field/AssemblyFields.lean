module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Background.Gauss.Noise
public import PlanarASD.Statements.Background.Gauss.Shift
public import PlanarASD.Statements.Field.Products
public import PlanarASD.Statements.Field.Shells
public import PlanarASD.Statements.Field.Stream
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.UniformSpace.CompactConvergence
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Gauss.Isonormal.Basic

/-! # Fields as functions of the noise

A field is almost surely a Borel function of countably many coordinates of its noise, and the shift
of the noise adds the function `x ↦ ∫ k x * h`. From this and the background statements for noise
paths: `IndependentParts` (Lemma 4.1), `FieldRelativeShift` and `StreamShift` (Lemma 4.5 and its
proof), `FieldConcentration` (Lemma 4.8 and its proof), and `StreamExists` (§1.1). -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD

/-- A continuous function is a Borel function of its values on a countable dense set. -/
theorem exists_continuousMap_of_values {A : Type*} {D : Set Plane} (hDc : D.Countable)
    (hD : Dense D) (c : D → A) :
    ∃ R : (A → ℝ) → C(Plane, ℝ), Measurable R ∧
      ∀ (w : A → ℝ) (f : C(Plane, ℝ)), (∀ x : D, w (c x) = f x) → R w = f := by
  have := hDc.to_subtype
  have hT : Measurable fun (f : C(Plane, ℝ)) (x : D) => f x :=
    measurable_pi_iff.2 fun x => ContinuousMap.measurable_iff_eval.1 measurable_id (x : Plane)
  obtain ⟨Q, hQ, hQi⟩ := exists_measurable_comp_of_determined hT measurable_id fun f g h => by
    refine ContinuousMap.ext fun x => ?_
    exact congrFun (Continuous.ext_on hD f.continuous g.continuous
      fun y hy => congrFun h ⟨y, hy⟩) x
  refine ⟨fun w => Q fun x => w (c x), hQ.comp (measurable_pi_iff.2 fun x =>
    measurable_pi_apply _), fun w f h => ?_⟩
  exact (congrArg Q (funext h)).trans (congrFun hQi f).symm

section

variable {μ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : NoiseSpace μ → Ω → ℝ} {k : Plane → NoisePoint → ℝ} {ψ : Ω → C(Plane, ℝ)}

/-- A field is a Borel function `R` of the noise path, and the shift by `h` adds `F`. -/
theorem IsFieldOf.exists_pathMap (hψ : IsFieldOf k W P ψ) :
    ∃ R : (NoiseSpace μ → ℝ) → C(Plane, ℝ), Measurable R ∧
      ∀ᵐ ω ∂P, R (fun g => W g ω) = ψ ω ∧ ∀ (h : NoiseSpace μ) (F : C(Plane, ℝ)),
        (∀ x, ∫ p, k x p * h p ∂noiseMeasure μ = F x) →
        R (noiseShift h fun g => W g ω) = ψ ω + F := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense Plane
  have := hDc.to_subtype
  choose g hg hgW using hψ.eval
  obtain ⟨R, hR, h⟩ := exists_continuousMap_of_values hDc hD fun x : D => g x
  refine ⟨R, hR, ?_⟩
  filter_upwards [ae_all_iff.2 fun x : D => hgW x] with ω hω
  refine ⟨h _ _ fun x => (hω x).symm, fun h' F hF => h _ _ fun x => ?_⟩
  have e : ⟪g x, h'⟫ = F x := by
    rw [L2.inner_def, ← hF x]
    refine integral_congr_ae ?_
    filter_upwards [hg x] with p hp
    rw [hp]
    simp [mul_comm]
  simp only [noiseShift, e, ← hω x, ContinuousMap.add_apply]

end

/-- Lemma 4.1. No background statement is needed. -/
theorem IndependentParts.proof : IndependentParts.Stmt := by
  intro μ _ Ω _ P _ W hW ι S k X hS hX
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense Plane
  have := hDc.to_subtype
  let N : ι → Set (NoiseSpace μ) := fun i => {g | ∀ᵐ p ∂noiseMeasure μ, p ∉ S i → g p = 0}
  have hN : Pairwise fun i j => ∀ g ∈ N i, ∀ h ∈ N j, ⟪g, h⟫ = 0 := by
    intro i j hij g hg h hh
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hg, hh] with p h1 h2
    by_cases hp : p ∈ S i
    · simp [h2 fun hj => disjoint_left.1 (hS hij) hp hj]
    · simp [h1 hp]
  choose g hg hgW using fun i => (hX i).eval
  have hgN : ∀ i x, g i x ∈ N i := fun i x => by
    filter_upwards [hg i x] with p hp hpS
    rw [hp, partKernel, indicator_of_notMem hpS]
  choose R hR h using fun i => exists_continuousMap_of_values hDc hD
    fun x : D => (⟨g i x, hgN i x⟩ : N i)
  refine ((hW.iIndepFun_of_orthogonal hN).comp R hR).congr fun i => ?_
  filter_upwards [ae_all_iff.2 fun x : D => hgW i x] with ω hω
  exact h i _ _ fun x => (hω x).symm

/-- Lemma 4.5 for fields, from the Cameron-Martin formula. -/
theorem FieldRelativeShift.proof_of (hCM : CameronMartin.Stmt) : FieldRelativeShift.Stmt := by
  intro μ _ Ω _ P _ W hW k ψ hψ h F hF B E T hB hE hEinv hBE hBT
  obtain ⟨R, hR, hRψ⟩ := hψ.exists_pathMap
  have hneg : ∀ x, ∫ p, k x p * (-h : NoiseSpace μ) p ∂noiseMeasure μ = (-F) x := fun x => by
    rw [ContinuousMap.neg_apply, ← hF x, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg h] with p hp
    rw [hp, Pi.neg_apply, mul_neg]
  -- the formula (4.3) for the field
  have cm : ∀ (h' : NoiseSpace μ) (F' : C(Plane, ℝ)),
      (∀ x, ∫ p, k x p * (-h' : NoiseSpace μ) p ∂noiseMeasure μ = F' x) →
      ∀ A : Set C(Plane, ℝ), MeasurableSet A → P {ω | ψ ω + F' ∈ A} =
        ∫⁻ ω in {ω | ψ ω ∈ A}, ENNReal.ofReal (Real.exp (-W h' ω - ‖h'‖ ^ 2 / 2)) ∂P := by
    intro h' F' hF' A hA
    have e1 : P {ω | ψ ω + F' ∈ A} = P {ω | noiseShift (-h') (fun g => W g ω) ∈ R ⁻¹' A} := by
      refine measure_setOf_congr ?_
      filter_upwards [hRψ] with ω hω
      rw [mem_preimage, hω.2 _ _ hF']
    have e2 : {ω | (fun g => W g ω) ∈ R ⁻¹' A} =ᵐ[P] {ω | ψ ω ∈ A} := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [hRψ] with ω hω
      rw [mem_preimage, hω.1]
    rw [e1, hCM _ _ P W hW h' _ (hR hA), Measure.restrict_congr_set e2]
  let f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp ((-W h ω - ‖h‖ ^ 2 / 2) / 2))
  let l : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp ((W h ω + ‖h‖ ^ 2 / 2) / 2))
  have hfm : Measurable f :=
    (Real.measurable_exp.comp ((((hW.measurable h).neg).sub_const _).div_const _)).ennreal_ofReal
  have hlm : Measurable l :=
    (Real.measurable_exp.comp (((hW.measurable h).add_const _).div_const _)).ennreal_ofReal
  have hfl : ∀ ω, f ω * l ω = 1 := fun ω => by
    simp only [f, l]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show (-W h ω - ‖h‖ ^ 2 / 2) / 2 + (W h ω + ‖h‖ ^ 2 / 2) / 2 = 0 by ring]
    simp
  have hf2 : ∀ ω, f ω ^ 2 = ENNReal.ofReal (Real.exp (-W h ω - ‖h‖ ^ 2 / 2)) := fun ω => by
    simp only [f]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hl2 : ∀ ω, l ω ^ 2 = ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) *
      ENNReal.ofReal (Real.exp (W h ω - ‖h‖ ^ 2 / 2)) := fun ω => by
    simp only [l]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; push_cast; ring
  set b := {ω | ψ ω ∈ B} with hb
  have hbm : MeasurableSet b := hψ.measurable hB
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.restrict b) Real.HolderConjugate.two_two
    hfm.aemeasurable hlm.aemeasurable
  have e1 : ∫⁻ ω in b, f ω ^ 2 ∂P ≤ P {ω | ψ ω ∈ T} := by
    simp_rw [hf2]
    rw [← cm h (-F) hneg B hB]
    refine measure_mono fun ω hω => ?_
    simpa using hBT _ hω
  have e2 : ∫⁻ ω in b, l ω ^ 2 ∂P ≤
      ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) * P {ω | ψ ω ∈ E} := by
    refine (lintegral_mono_set (fun ω hω => hBE hω : b ⊆ {ω | ψ ω ∈ E})).trans ?_
    simp_rw [hl2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have c := cm (-h) F (by simpa using hF) E hE
    simp only [norm_neg, hEinv] at c
    rw [c]
    refine (lintegral_congr_ae (ae_restrict_of_ae ?_)).le
    filter_upwards [hW.neg_ae h] with ω hω
    rw [hω, neg_neg]
  have hone : ∫⁻ ω in b, (f * l) ω ∂P = P b := by
    simp only [Pi.mul_apply, hfl, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  rw [hone] at cs
  have sq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc P b ^ 2 ≤ ((∫⁻ ω in b, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω in b, l ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∫⁻ ω in b, f ω ^ 2 ∂P) * ∫⁻ ω in b, l ω ^ 2 ∂P := by
        rw [mul_pow, sq, sq]; simp only [ENNReal.rpow_two]
    _ ≤ P {ω | ψ ω ∈ T} * (ENNReal.ofReal (Real.exp (‖h‖ ^ 2)) * P {ω | ψ ω ∈ E}) :=
        mul_le_mul' e1 e2
    _ = _ := by ring

/-- Lemmas 4.4(i) and 4.5 together, as they are used in the proofs of Propositions 3.2, 6.1 and
6.8. -/
theorem StreamShift.proof_of (hS : SmoothShift.Stmt) (hR : FieldRelativeShift.Stmt) :
    StreamShift.Stmt := by
  intro φ μ _ hφ hμ b hb
  obtain ⟨C, hC⟩ := hS φ μ hφ hμ b hb
  refine ⟨C, fun γ hγ Ω _ P _ ψ hψ F M hF hF' hM B E T hB hE hEi hBE hBT => ?_⟩
  obtain ⟨W, hW, hψ⟩ := hψ
  obtain ⟨⟨h, hh, hhF⟩, -⟩ := hC γ hγ F hF hF'
  refine (hR μ Ω P W hW _ ψ hψ h (F - .const _ (F 0)) (by simpa using hhF) B E T hB hE hEi
    hBE hBT).trans ?_
  have hn : ‖h‖ ^ 2 ≤ C * M := by
    have h1 : (‖h‖₊ ^ 2 : ℝ≥0) ≤ C * M := by
      have := hh.trans (mul_le_mul_right hM (C : ℝ≥0∞))
      rw [enorm_eq_nnnorm] at this
      exact_mod_cast this
    exact_mod_cast h1
  gcongr

/-- Lemma 4.8 for fields. -/
theorem FieldConcentration.proof_of (hC : Concentration.Stmt) : FieldConcentration.Stmt := by
  intro μ _ Ω _ P _ W hW ι _ k X hX Φ hΦ σ hσ hL
  have := noiseSpace_secondCountable μ
  choose R hR hRX using fun i => (hX i).exists_pathMap
  have hae : ∀ᵐ ω ∂P, ∀ i, R i (fun g => W g ω) = X i ω ∧
      ∀ (h : NoiseSpace μ) (F : C(Plane, ℝ)),
        (∀ x, ∫ p, k i x p * h p ∂noiseMeasure μ = F x) →
        R i (noiseShift h fun g => W g ω) = X i ω + F := ae_all_iff.2 hRX
  let F' : (NoiseSpace μ → ℝ) → ℝ := fun w => Φ fun i => R i w
  have hF' : Measurable F' := hΦ.comp (measurable_pi_iff.2 hR)
  have heq : (fun ω => F' fun g => W g ω) =ᵐ[P] fun ω => Φ fun i => X i ω := by
    filter_upwards [hae] with ω hω
    exact congrArg Φ (funext fun i => (hω i).1)
  obtain ⟨h1, h2⟩ := hC _ Ω P W hW F' hF' σ hσ fun h => by
    obtain ⟨F, hF, hFL⟩ := hL h
    filter_upwards [hae, hFL] with ω hω hωL
    have e1 : F' (fun g => W g ω) = Φ fun i => X i ω := congrArg Φ (funext fun i => (hω i).1)
    have e2 : F' (noiseShift h fun g => W g ω) = Φ fun i => X i ω + F i :=
      congrArg Φ (funext fun i => (hω i).2 h (F i) (hF i))
    rwa [e1, e2]
  refine ⟨h1.congr heq, fun t ht => (le_of_eq ?_).trans (h2 t ht)⟩
  rw [integral_congr_ae heq]
  refine measure_setOf_congr ?_
  filter_upwards [heq] with ω hω
  rw [hω]

/-- Streams exist, and their law is determined by `φ`, `μ` and `γ`, §1.1. -/
theorem StreamExists.proof_of (hI : IsonormalExists.Stmt) (hF : PartFieldExists.Stmt)
    (hL : FieldLaw.Stmt) : StreamExists.Stmt := by
  intro φ μ _ hφ hμ γ hγ
  have := noiseSpace_secondCountable μ
  refine ⟨?_, fun Ω Ω' _ _ P P' _ _ ψ ψ' ⟨W, hW, hψ⟩ ⟨W', hW', hψ'⟩ =>
    hL μ Ω Ω' P P' W W' hW hW' _ _ ψ ψ' hψ hψ' fun _ _ => rfl⟩
  obtain ⟨Ω, m, P, W, hP, hW⟩ := hI (NoiseSpace μ)
  obtain ⟨⟨ψ, hψ⟩, -⟩ := hF φ μ hφ hμ Ω P W hW γ hγ univ MeasurableSet.univ
  have e : partKernel univ (streamKernel γ φ) = streamKernel γ φ := by
    funext x; exact indicator_univ _
  exact ⟨Ω, m, P, ψ, hP, W, hW, e ▸ hψ⟩

end PlanarASD
