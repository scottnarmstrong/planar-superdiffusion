module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! # A Gaussian process with covariance the inner product

The general part of `exists_isonormal` (§1.1, §4.1).
Gaussianity is closed under coordinatewise convergence in `L²`; an orthonormal family of standard
Gaussians of a product measure then gives the process by expansion in a Hilbert basis.

Adapted from an unpublished Lean project of S. Armstrong. Changes: namespace and the name of the
existence theorem. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace PlanarASD.Isonormal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem continuous_integral_l2 {𝕜 : Type*} [RCLike 𝕜] [IsFiniteMeasure P] :
    Continuous (fun f : Lp 𝕜 2 P => ∫ ω, f ω ∂P) := by
  simpa only [L2.inner_indicatorConstLp_one, Measure.restrict_univ] using
    (continuous_const.inner continuous_id :
      Continuous (fun f : Lp 𝕜 2 P =>
        ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) (1 : 𝕜), f⟫_𝕜))

private theorem continuous_variance_l2 [IsProbabilityMeasure P] :
    Continuous (fun f : Lp ℝ 2 P => Var[⇑f; P]) := by
  have heq (f : Lp ℝ 2 P) :
      Var[⇑f; P] = ⟪f, f⟫_ℝ - (∫ ω, f ω ∂P) ^ 2 := by
    rw [variance_eq_sub (Lp.memLp f), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.pow_apply]
  simp_rw [heq]
  exact (continuous_id.inner continuous_id).sub (continuous_integral_l2.pow 2)

private theorem lipschitz_exp_mul_I :
    LipschitzWith 1 (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) - 1) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
  have h :
      Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) *
          Complex.exp ((y : ℂ) * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem continuous_integral_exp_mul_I [IsProbabilityMeasure P] :
    Continuous (fun f : Lp ℝ 2 P => ∫ ω, Complex.exp ((f ω : ℂ) * Complex.I) ∂P) := by
  let g (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I) - 1
  have hg : LipschitzWith 1 g := lipschitz_exp_mul_I
  have hg0 : g 0 = 0 := by simp [g]
  have heq (f : Lp ℝ 2 P) :
      (∫ ω, Complex.exp ((f ω : ℂ) * Complex.I) ∂P) =
        (∫ ω, hg.compLp hg0 f ω ∂P) + 1 := by
    have hone : (∫ _ : Ω, (1 : ℂ) ∂P) = 1 := by simp
    conv_rhs =>
      rw [← hone, ← integral_add ((Lp.memLp _).integrable one_le_two) (integrable_const _)]
    refine integral_congr_ae ((hg.coeFn_compLp hg0 f).mono fun ω hω => ?_)
    dsimp only [Function.comp_apply] at hω ⊢
    rw [hω]
    exact (sub_add_cancel _ _).symm
  simp_rw [heq]
  exact (continuous_integral_l2.comp (hg.continuous_compLp hg0)).add continuous_const

private theorem hasGaussianLaw_of_tendsto_l2
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure P]
    {l : Filter ι} [l.NeBot] {X : ι → Lp E 2 P} {Y : Lp E 2 P}
    (hX : ∀ i, HasGaussianLaw (X i : Ω → E) P) (hlim : Tendsto X l (𝓝 Y)) :
    HasGaussianLaw (Y : Ω → E) P := by
  refine (hasGaussianLaw_iff_charFunDual_map_eq
    (Lp.aestronglyMeasurable Y).aemeasurable).2 fun L => ?_
  let Z (f : Lp E 2 P) : Lp ℝ 2 P := L.compLpL 2 P f
  have hZ : Tendsto (fun i => Z (X i)) l (𝓝 (Z Y)) :=
    (L.compLpL 2 P).continuous.continuousAt.tendsto.comp hlim
  have hchar (f : Lp E 2 P) :
      charFunDual (P.map (f : Ω → E)) L =
        ∫ ω, Complex.exp ((Z f ω : ℂ) * Complex.I) ∂P := by
    rw [charFunDual_apply, integral_map (Lp.aestronglyMeasurable f).aemeasurable (by fun_prop)]
    refine integral_congr_ae ((L.coeFn_compLpL f).mono fun ω hω => ?_)
    change Z f ω = L (f ω) at hω
    dsimp only
    rw [hω]
  have hmean (f : Lp E 2 P) : (∫ ω, (L ∘ ⇑f) ω ∂P) = ∫ ω, Z f ω ∂P :=
    integral_congr_ae (L.coeFn_compLpL f).symm
  have hvar (f : Lp E 2 P) : Var[L ∘ ⇑f; P] = Var[⇑(Z f); P] :=
    variance_congr (L.coeFn_compLpL f).symm
  have hleft := continuous_integral_exp_mul_I.continuousAt.tendsto.comp hZ
  have hright : Tendsto (fun i => Complex.exp
      (((∫ ω, Z (X i) ω ∂P : ℝ) : ℂ) * Complex.I - Var[⇑(Z (X i)); P] / 2)) l
      (𝓝 (Complex.exp (((∫ ω, Z Y ω ∂P : ℝ) : ℂ) * Complex.I - Var[⇑(Z Y); P] / 2))) := by
    have hm := continuous_integral_l2.continuousAt.tendsto.comp hZ
    have hv := continuous_variance_l2.continuousAt.tendsto.comp hZ
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hm).mul_const _).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hv).div_const _))
  rw [hchar, hmean, hvar]
  refine tendsto_nhds_unique_of_forall hleft hright fun i => ?_
  dsimp only [Function.comp_apply]
  rw [← hchar, (hX i).charFunDual_map_eq, hmean, hvar]

private theorem isGaussianProcess_of_tendsto_l2
    {E T ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P]
    {l : Filter ι} [l.NeBot] {X : ι → T → Lp E 2 P} {Y : T → Lp E 2 P}
    (hX : ∀ i, IsGaussianProcess (fun t ω => X i t ω) P)
    (hlim : ∀ t, Tendsto (fun i => X i t) l (𝓝 (Y t))) :
    IsGaussianProcess (fun t ω => Y t ω) P := by
  classical
  refine ⟨fun I => ?_⟩
  let embed (t : I) := (ContinuousLinearMap.single ℝ (fun _ : I => E) t).compLpL 2 P
  let J (U : T → Lp E 2 P) : Lp (I → E) 2 P := ∑ t : I, embed t (U t)
  have hJ (U : T → Lp E 2 P) : (J U : Ω → I → E) =ᵐ[P] fun ω => I.restrict (fun t => U t ω) := by
    have h := ae_all_iff.2 (fun t : I =>
      (ContinuousLinearMap.single ℝ (fun _ : I => E) t).coeFn_compLpL (U t))
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun t : I => embed t (U t)), h]
        with ω hsum hsingle
    funext t
    change J U ω t = U t ω
    rw [show J U ω = _ from hsum, Finset.sum_apply]
    simp_rw [show ∀ i : I, embed i (U i) ω = _ from hsingle]
    simp [ContinuousLinearMap.single_apply, Pi.single_apply]
  have hlimJ : Tendsto (fun i => J (X i)) l (𝓝 (J Y)) :=
    tendsto_finsetSum _ (fun t _ => (embed t).continuous.continuousAt.tendsto.comp (hlim t))
  exact (hasGaussianLaw_of_tendsto_l2
    (fun i => ((hX i).hasGaussianLaw I).congr (hJ (X i)).symm) hlimJ).congr (hJ Y)

private theorem gaussian_coordinates (ι : Type*) :
    let P := Measure.infinitePi (fun _ : ι => gaussianReal 0 1)
    IsGaussianProcess (fun i (ω : ι → ℝ) => ω i) P := by
  classical
  dsimp only
  refine ⟨fun I => ?_⟩
  exact ((iIndepFun_infinitePi (X := fun _ : ι => id) (fun _ => measurable_id)).precomp
    Subtype.val_injective).hasGaussianLaw fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1)
        (i : ι)).hasLaw.hasGaussianLaw

private theorem orthonormal_gaussianL2 {ι : Type*} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hindep : iIndepFun X P) :
    Orthonormal ℝ (fun i => (hlaw i).hasGaussianLaw.memLp_two.toLp (X i)) := by
  classical
  let hmem (i : ι) : MemLp (X i) 2 P := (hlaw i).hasGaussianLaw.memLp_two
  let Z (i : ι) := (hmem i).toLp (X i)
  have hmean (i : ι) : ∫ ω, X i ω ∂P = 0 :=
    (hlaw i).integral_eq.trans integral_id_gaussianReal
  apply orthonormal_iff_ite.2
  intro i j
  change ⟪Z i, Z j⟫_ℝ = _
  rw [L2.inner_def]
  have heq : (fun ω => ⟪Z i ω, Z j ω⟫_ℝ) =ᵐ[P] fun ω => X i ω * X j ω := by
    filter_upwards [(hmem i).coeFn_toLp, (hmem j).coeFn_toLp] with ω hi hj
    rw [hi, hj, real_inner_comm]
    rfl
  rw [integral_congr_ae heq]
  by_cases hij : i = j
  · subst j
    have hv := (hlaw i).variance_eq.trans (variance_id_gaussianReal (μ := 0) (v := 1))
    rw [variance_eq_sub (hmem i), hmean i, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hv
    simpa only [Pi.mul_apply, Pi.pow_apply, eq_self, ite_true, pow_two, NNReal.coe_one] using hv
  · simp only [hij, ite_false]
    simpa only [Pi.mul_apply, hmean i, zero_mul] using
      (hindep.indepFun hij).integral_mul_eq_mul_integral
        (hmem i).aestronglyMeasurable (hmem j).aestronglyMeasurable

private theorem gaussian_of_basis_sums {H ι : Type*}
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) {Z : ι → Lp ℝ 2 P}
    (hZ : ∀ i, ⇑(Z i) =ᵐ[P] X i) (c : H → ι → ℝ) (U : H → Lp ℝ 2 P)
    (hsum : ∀ h, HasSum (fun i => c h i • Z i) (U h)) :
    IsGaussianProcess (fun h ω => U h ω) P := by
  classical
  have := hX.isProbabilityMeasure
  apply isGaussianProcess_of_tendsto_l2 (l := atTop)
    (X := fun s : Finset ι => fun h => ∑ i ∈ s, c h i • Z i)
    (Y := U)
  · intro s
    refine (hX.of_isGaussianProcess
      (Y := fun h ω => ∑ i ∈ s, c h i * X i ω) (fun h => ?_)).congr fun h => ?_
    · refine ⟨s, ∑ i : s, c h i • ContinuousLinearMap.proj i, fun ω => ?_⟩
      simp [Finset.restrict_def, ← s.sum_attach]
    · refine ((Lp.coeFn_finsetSum s (fun i => c h i • Z i)).trans ?_).symm
      refine (eventuallyEq_sum (s := s) (fun i _ =>
        (Lp.coeFn_smul (c h i) (Z i)).trans ((hZ i).const_smul (c h i)))).trans ?_
      exact ae_of_all _ fun ω => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · exact hsum

private theorem mean_zero_of_basis_sum [IsProbabilityMeasure P] {ι : Type*}
    (Z : ι → Lp ℝ 2 P) (hZ : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (c : ι → ℝ) (U : Lp ℝ 2 P) (hsum : HasSum (fun i => c i • Z i) U) :
    ∫ ω, U ω ∂P = 0 := by
  let C : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) 1
  have hC (f : Lp ℝ 2 P) : ⟪C, f⟫_ℝ = ∫ ω, f ω ∂P := by
    simp only [C, L2.inner_indicatorConstLp_one, Measure.restrict_univ]
  rw [← hC U]
  have ht := hsum.mapL (innerSL ℝ C)
  change HasSum (fun i => ⟪C, c i • Z i⟫_ℝ) ⟪C, U⟫_ℝ at ht
  have heq (i : ι) : ⟪C, c i • Z i⟫_ℝ = 0 := by
    rw [real_inner_smul_right, hC, hZ, mul_zero]
  simp only [heq] at ht
  exact ht.unique hasSum_zero

/-- An isonormal Gaussian process on a separable real Hilbert space `H`, built from i.i.d. standard
Gaussians on a Hilbert basis (`Measure.infinitePi`). -/
theorem exists_gaussianProcess_inner (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : H → Ω → ℝ), IsProbabilityMeasure P ∧
      (∀ h, Measurable (W h)) ∧ IsGaussianProcess W P ∧ (∀ h, ∫ ω, W h ω ∂P = 0) ∧
      (∀ h h', ∫ ω, W h ω * W h' ω ∂P = ⟪h, h'⟫_ℝ) ∧
      ∀ a h h', W (a • h + h') =ᵐ[P] fun ω => a * W h ω + W h' ω := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ H
  let P := Measure.infinitePi (fun _ : ι => gaussianReal 0 1)
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let X (i : ι) (ω : ι → ℝ) := ω i
  have hlaw (i : ι) : HasLaw (X i) (gaussianReal 0 1) P :=
    (measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1) i).hasLaw
  have hindep : iIndepFun X P := iIndepFun_infinitePi (X := fun _ : ι => id) fun _ => measurable_id
  let hmem (i : ι) : MemLp (X i) 2 P := (hlaw i).hasGaussianLaw.memLp_two
  let Z (i : ι) := (hmem i).toLp (X i)
  have hortho : Orthonormal ℝ Z := orthonormal_gaussianL2 hlaw hindep
  let V := hortho.orthogonalFamily.linearIsometry
  let U : H →ₗᵢ[ℝ] Lp ℝ 2 P := V.comp b.repr.toLinearIsometry
  have hsum (h : H) : HasSum (fun i => b.repr h i • Z i) (U h) := by
    change HasSum _ (V (b.repr h))
    exact hortho.orthogonalFamily.hasSum_linearIsometry (b.repr h)
  refine ⟨ι → ℝ, inferInstance, P, fun h ω => U h ω, inferInstance,
    fun h => (Lp.stronglyMeasurable (U h)).measurable,
    gaussian_of_basis_sums (gaussian_coordinates ι) (fun i => (hmem i).coeFn_toLp)
      (fun h i => b.repr h i) U hsum, ?_, ?_, ?_⟩
  · intro h
    exact mean_zero_of_basis_sum Z (fun i => (integral_congr_ae (hmem i).coeFn_toLp).trans
      ((hlaw i).integral_eq.trans integral_id_gaussianReal)) _ _ (hsum h)
  · intro h h'
    calc
      _ = ⟪U h, U h'⟫_ℝ := by
        rw [L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
      _ = _ := U.inner_map_map _ _
  · intro a h h'
    change ⇑(U (a • h + h')) =ᵐ[P] _
    rw [map_add, map_smul]
    exact (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul _ _).add ae_eq_rfl)

end PlanarASD.Isonormal
