module

public import PlanarASD.Statements.Background.Gauss.Field
import PlanarASD.Proofs.Gauss.Chaining.FieldExists
import PlanarASD.Proofs.Gauss.Decay.Kernels
import PlanarASD.Proofs.Gauss.Decay.Linear
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import PlanarASD.Proofs.Gauss.Isonormal.Combine
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Splitting off independent normal coordinates

For `IndependentCoordinatesTilde.Stmt` and `IndependentCoordinates.Stmt` (proof of
Lemma 4.4), for a field with abstract kernel vectors. The square root acts only on the
finite-dimensional span of the shifts. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.Decay

/-- If `u ↦ Σ u_j k_j` is a contraction, then `1 - Σ k_j ⟨k_j, ·⟩` has a square root. -/
theorem exists_sqrt_complement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n : ℕ} (Bs : EuclideanSpace ℝ (Fin n) →L[ℝ] H)
    (hBs : ∀ u, ‖Bs u‖ ≤ ‖u‖) :
    ∃ A : H →L[ℝ] H, ∀ g g', ⟪A g, A g'⟫ + ⟪Bs.adjoint g, Bs.adjoint g'⟫ = ⟪g, g'⟫ := by
  set G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Bs.adjoint.comp Bs).toLinearMap with hG
  have hGsym : G.IsSymmetric := by
    intro u v
    change ⟪Bs.adjoint (Bs u), v⟫ = ⟪u, Bs.adjoint (Bs v)⟫
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set v := hGsym.eigenvectorBasis hfr with hv
  set ev := hGsym.eigenvalues hfr with hev
  set w : Fin n → H := fun i => Bs (v i) with hw
  have hww : ∀ i l, ⟪w i, w l⟫ = if i = l then ev l else 0 := by
    intro i l
    have h1 : ⟪w i, w l⟫ = ⟪v i, G (v l)⟫ :=
      (ContinuousLinearMap.adjoint_inner_right Bs (v i) (Bs (v l))).symm
    have h2 : G (v l) = ev l • v l := by
      rw [hv, hev]
      exact hGsym.apply_eigenvectorBasis hfr l
    rw [h1, h2, real_inner_smul_right, v.inner_eq_ite]
    split_ifs <;> simp
  have hev01 : ∀ i, 0 ≤ ev i ∧ ev i ≤ 1 := by
    intro i
    have h1 : ev i = ‖w i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hww, ite_eq_left rfl]
    have h2 : ‖w i‖ ≤ 1 := (hBs _).trans (v.orthonormal.norm_eq_one i).le
    rw [h1]
    exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) h2⟩
  set f : Fin n → ℝ := fun i => (1 + √(1 - ev i))⁻¹ with hf
  have hfid : ∀ i, 2 * f i - f i ^ 2 * ev i = 1 := by
    intro i
    have key : ∀ t : ℝ, 0 ≤ t → 2 * (1 + t)⁻¹ - ((1 + t)⁻¹) ^ 2 * (1 - t ^ 2) = 1 := by
      intro t ht
      have h1 : (1 + t) ≠ 0 := by positivity
      field_simp
      ring
    have h := key _ (Real.sqrt_nonneg (1 - ev i))
    rwa [Real.sq_sqrt (by linarith [(hev01 i).2]), sub_sub_cancel] at h
  set A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - ∑ i, (f i • innerSL ℝ (w i)).smulRight (w i)
    with hA
  have hAg : ∀ g, A g = g - ∑ i, (f i * ⟪w i, g⟫) • w i := by
    intro g
    simp [hA, sum_apply]
  refine ⟨A, fun g g' => ?_⟩
  have hBB : ⟪Bs.adjoint g, Bs.adjoint g'⟫ = ∑ i, ⟪w i, g⟫ * ⟪w i, g'⟫ := by
    rw [← v.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (w i) g]
  have h1 : ⟪g, ∑ i, (f i * ⟪w i, g'⟫) • w i⟫ = ∑ i, f i * (⟪w i, g⟫ * ⟪w i, g'⟫) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, real_inner_comm g]
    ring
  have h2 : ⟪∑ i, (f i * ⟪w i, g⟫) • w i, g'⟫ = ∑ i, f i * (⟪w i, g⟫ * ⟪w i, g'⟫) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
    ring
  have h3 : ⟪∑ i, (f i * ⟪w i, g⟫) • w i, ∑ i, (f i * ⟪w i, g'⟫) • w i⟫ =
      ∑ i, f i ^ 2 * ev i * (⟪w i, g⟫ * ⟪w i, g'⟫) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, hww, ite_eq_left rfl]
      ring
    · intro l _ hl
      rw [real_inner_smul_left, real_inner_smul_right, hww, ite_eq_right (Ne.symm hl), mul_zero,
        mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have h4 : ∑ i, ⟪w i, g⟫ * ⟪w i, g'⟫ = 2 * (∑ i, f i * (⟪w i, g⟫ * ⟪w i, g'⟫)) -
      ∑ i, f i ^ 2 * ev i * (⟪w i, g⟫ * ⟪w i, g'⟫) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination -(⟪w i, g⟫ * ⟪w i, g'⟫) * hfid i
  rw [hAg, hAg, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, hBB, h4]
  ring

/-- An isonormal family pulled back by a measure preserving map. -/
theorem isonormal_comp {H Ω Ω' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {W : H → Ω' → ℝ}
    (hW : IsIsonormal W Q) {f : Ω → Ω'} (hf : MeasurePreserving f P Q) :
    IsIsonormal (fun h ω => W h (f ω)) P := by
  refine ⟨fun h => (hW.measurable h).comp hf.measurable, ⟨fun I => ?_⟩, fun h => ?_,
    fun g h => ?_⟩
  · have h1 := (hW.isGaussianProcess.hasGaussianLaw I).isGaussian_map
    have hm : Measurable fun ω' => I.restrict (W · ω') :=
      measurable_pi_iff.2 fun i => hW.measurable _
    refine ⟨(hm.comp hf.measurable).aemeasurable, ?_⟩
    have e : P.map (fun ω => I.restrict (W · (f ω))) = Q.map fun ω' => I.restrict (W · ω') := by
      rw [← hf.map_eq, Measure.map_map hm hf.measurable]
      rfl
    rw [e]
    exact h1
  · have := integral_map (μ := P) hf.measurable.aemeasurable
      (f := W h) (hW.measurable h).aestronglyMeasurable
    rw [hf.map_eq] at this
    rw [← this, hW.integral_eq_zero]
  · have := integral_map (μ := P) hf.measurable.aemeasurable (f := fun ω' => W g ω' * W h ω')
      ((hW.measurable g).mul (hW.measurable h)).aestronglyMeasurable
    rw [hf.map_eq] at this
    rw [← this, hW.integral_mul]

/-- An isonormal family on `ℝ^n` whose coordinates are a standard normal vector. -/
private theorem exists_coordinates (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : EuclideanSpace ℝ (Fin n) → Ω → ℝ), IsProbabilityMeasure P ∧ IsIsonormal W P ∧
      P.map (fun ω j => W (EuclideanSpace.single j 1) ω) =
        Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
  obtain ⟨Ω, mΩ, P, W, hP, hW⟩ := exists_isonormal (EuclideanSpace ℝ (Fin n))
  refine ⟨Ω, mΩ, P, W, hP, hW, ?_⟩
  have horth : Pairwise fun i j : Fin n => ∀ g ∈ ({EuclideanSpace.single i (1 : ℝ)} : Set _),
      ∀ h ∈ ({EuclideanSpace.single j (1 : ℝ)} : Set _), ⟪g, h⟫ = 0 := by
    intro i j hij g hg h hh
    rw [mem_singleton_iff] at hg hh
    rw [hg, hh, EuclideanSpace.inner_single_left]
    simp [hij]
  have h1 := hW.iIndepFun_of_orthogonal (S := fun j : Fin n => {EuclideanSpace.single j (1 : ℝ)})
    horth
  have h2 : iIndepFun (fun (j : Fin n) ω => W (EuclideanSpace.single j 1) ω) P :=
    h1.comp (fun j f => f ⟨EuclideanSpace.single j 1, rfl⟩) fun j => measurable_pi_apply _
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun j => (hW.measurable _).aemeasurable).mp h2]
  congr 1
  funext j
  rw [Chaining.isonormal_map_eq hW]
  simp [PiLp.norm_single]

/-- Lemma 4.4 (iii) for abstract kernel vectors `g x`: if every combination `Σ t_j G_j` is added to
the field by a shift `h` with `‖h‖² ≤ M N |t|²`, then `c N^{-1/2} Σ t_j G_j`, with standard normal
`t_j` and `c = M^{-1/2}`, splits off from the field. -/
theorem exists_split (hFL : FieldLaw.Stmt) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (g : Plane → NoiseSpace μ) (k : Plane → NoisePoint → ℝ)
    (hk : ∀ x, g x =ᵐ[noiseMeasure μ] k x) {β C : ℝ} (hβ : 0 < β)
    (hhol : ∀ x y, ‖g x - g y‖ ^ 2 ≤ C * ‖x - y‖ ^ (2 * β)) (n N : ℕ) (hN : 1 ≤ N)
    (G : Fin n → C(Plane, ℝ)) {M : ℝ} (hM : 0 < M)
    (hshift : ∀ t : Fin n → ℝ, ∃ h : NoiseSpace μ, ‖h‖ ^ 2 ≤ M * N * ∑ j, t j ^ 2 ∧
      ∀ x, ⟪g x, h⟫ = ∑ j, t j * G j x) :
    ∃ ν : Measure C(Plane, ℝ), IsProbabilityMeasure ν ∧
      IsGaussianProcess (fun x (f : C(Plane, ℝ)) => f x) ν ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : NoiseSpace μ → Ω → ℝ) (ψ : Ω → C(Plane, ℝ)), IsIsonormal W P →
        IsFieldOf k W P ψ →
        P.map ψ = (ν.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
          fun q => q.1 + ((√M)⁻¹ / √N) • ∑ j, q.2 j • G j := by
  set c : ℝ := (√M)⁻¹ / √N with hc
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- the shifts in the closed span of the kernel vectors
  set V : Submodule ℝ (NoiseSpace μ) := (Submodule.span ℝ (range g)).topologicalClosure with hV
  have hVc : IsClosed (V : Set (NoiseSpace μ)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace V := hVc.completeSpace_coe
  have hgV : ∀ x, g x ∈ V := fun x =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)
  have hsingle : ∀ j : Fin n, ∃ h : NoiseSpace μ, ∀ x, ⟪g x, h⟫ = G j x := by
    intro j
    obtain ⟨h, -, hh⟩ := hshift (Pi.single j 1)
    refine ⟨h, fun x => (hh x).trans ?_⟩
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul])
      (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, one_mul]
  choose h0 hh0 using hsingle
  set h : Fin n → NoiseSpace μ := fun j => V.starProjection (h0 j) with hh
  have hhV : ∀ j, h j ∈ V := fun j => V.starProjection_apply_mem _
  have hgh : ∀ j x, ⟪g x, h j⟫ = G j x := by
    intro j x
    rw [hh]
    change ⟪g x, V.starProjection (h0 j)⟫ = G j x
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (hgV x), hh0]
  have hnorm : ∀ t : Fin n → ℝ, ‖∑ j, t j • h j‖ ^ 2 ≤ M * N * ∑ j, t j ^ 2 := by
    intro t
    obtain ⟨ht, htn, htg⟩ := hshift t
    set u : NoiseSpace μ := ∑ j, t j • h j with hu
    have huV : u ∈ V := V.sum_mem fun j _ => V.smul_mem _ (hhV j)
    have heq : ∀ x, ⟪g x, u - ht⟫ = 0 := by
      intro x
      rw [inner_sub_right, htg, hu, inner_sum]
      simp_rw [real_inner_smul_right, hgh]
      exact sub_self _
    have horth : ⟪u, u - ht⟫ = 0 := by
      have hle : V ≤ (Submodule.span ℝ {u - ht})ᗮ := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
          (Submodule.isClosed_orthogonal _)
        rintro _ ⟨x, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact heq x
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle huV)
    have h1 : ‖u‖ * ‖u‖ ≤ ‖u‖ * ‖ht‖ := by
      rw [← real_inner_self_eq_norm_mul_norm]
      have : ⟪u, u⟫ = ⟪u, ht⟫ := by
        rw [inner_sub_right, sub_eq_zero] at horth
        exact horth
      rw [this]
      exact real_inner_le_norm _ _
    have h2 : ‖u‖ ≤ ‖ht‖ := by
      rcases (norm_nonneg u).eq_or_lt' with h0 | h0
      · rw [h0]
        exact norm_nonneg _
      · exact le_of_mul_le_mul_left h1 h0
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans htn
  -- the contraction and its complement
  set Bs : EuclideanSpace ℝ (Fin n) →L[ℝ] NoiseSpace μ :=
    ∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (c • h j) with hBsd
  have hBsa : ∀ u, Bs u = c • ∑ j, u j • h j := by
    intro u
    rw [hBsd, sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, smul_comm]
    rfl
  have hc2 : c ^ 2 = (M * N)⁻¹ := by
    rw [hc, div_pow, inv_pow, Real.sq_sqrt hM.le, Real.sq_sqrt hN0.le, mul_inv, div_eq_mul_inv]
  have hBs : ∀ u, ‖Bs u‖ ≤ ‖u‖ := by
    intro u
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hBsa, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc2]
    have hu : ‖u‖ ^ 2 = ∑ j, u j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [hu, inv_mul_le_iff₀ (mul_pos hM hN0)]
    exact hnorm fun j => u j
  obtain ⟨A, hAB⟩ := exists_sqrt_complement Bs hBs
  set B := Bs.adjoint with hB
  have hAn : ∀ v, ‖A v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    intro v
    have h1 := hAB v v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    nlinarith [sq_nonneg ‖B v‖]
  -- the field `ψ'` and the normal variables
  obtain ⟨Ω₀, mΩ₀, P₀, W₀, hP₀, hW₀⟩ :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : NoiseSpace μ → Ω → ℝ),
        IsProbabilityMeasure P ∧ IsIsonormal W P := by
    have := noiseSpace_secondCountable μ
    exact exists_isonormal (NoiseSpace μ)
  obtain ⟨Ω₁, mΩ₁, P₁, W₁, hP₁, hW₁, hlaw⟩ := exists_coordinates n
  have hAg : ∀ x y, ∫ p, ((A (g x)) p - (A (g y)) p) ^ 2 ∂noiseMeasure μ ≤
      C * ‖x - y‖ ^ (2 * β) := by
    intro x y
    have h1 : ∫ p, ((A (g x)) p - (A (g y)) p) ^ 2 ∂noiseMeasure μ =
        ‖A (g x - g y)‖ ^ 2 := by
      rw [map_sub, ← real_inner_self_eq_norm_sq, inner_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (A (g x)) (A (g y))] with p hp
      rw [hp, Pi.sub_apply, pow_two]
    rw [h1]
    exact (hAn _).trans (hhol x y)
  obtain ⟨ψ', hψ'⟩ := FieldExists.proof μ Ω₀ P₀ W₀ hW₀ (fun x => ⇑(A (g x)))
    (fun x => Lp.memLp _) β hβ (fun _ => ⟨C, fun x _ y _ => hAg x y⟩)
  have hψ'x : ∀ x, (fun ω => ψ' ω x) =ᵐ[P₀] W₀ (A (g x)) := by
    intro x
    obtain ⟨g', hg', he⟩ := hψ'.eval x
    rwa [show g' = A (g x) from Lp.ext hg'] at he
  set ν : Measure C(Plane, ℝ) := P₀.map ψ' with hν
  have hνp : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hψ'.measurable.aemeasurable).mpr hP₀
  have hνG : IsGaussianProcess (fun x (f : C(Plane, ℝ)) => f x) ν := by
    have hG : IsGaussianProcess (fun x ω => ψ' ω x) P₀ :=
      (hW₀.isGaussianProcess.comp_right fun x => A (g x)).congr fun x => (hψ'x x).symm
    refine ⟨fun I => ?_⟩
    have hm : Measurable fun f : C(Plane, ℝ) => I.restrict (fun x => f x) :=
      measurable_pi_iff.2 fun i => (continuous_eval_const (i : Plane)).measurable
    refine ⟨hm.aemeasurable, ?_⟩
    have h1 := (hG.hasGaussianLaw I).isGaussian_map
    rw [hν, Measure.map_map hm hψ'.measurable]
    exact h1
  refine ⟨ν, hνp, hνG, fun Ω _ P _ W ψ hW hψ => ?_⟩
  set T : Ω₁ → Fin n → ℝ := fun ω j => W₁ (EuclideanSpace.single j 1) ω with hT
  have hTm : Measurable T := measurable_pi_iff.2 fun j => hW₁.measurable _
  set Φ : C(Plane, ℝ) × (Fin n → ℝ) → C(Plane, ℝ) := fun q => q.1 + c • ∑ j, q.2 j • G j with hΦ
  have hΦc : Continuous Φ := by
    rw [hΦ]
    fun_prop
  have hfst : MeasurePreserving (Prod.fst : Ω₀ × Ω₁ → Ω₀) (P₀.prod P₁) P₀ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Ω₀ × Ω₁ → Ω₁) (P₀.prod P₁) P₁ :=
    measurePreserving_snd
  have hW0' := isonormal_comp hW₀ hfst
  have hW1' := isonormal_comp hW₁ hsnd
  have hind : IndepFun (fun (ω : Ω₀ × Ω₁) h => W₀ h ω.1) (fun ω u => W₁ u ω.2) (P₀.prod P₁) :=
    indepFun_prod hW₀.path_measurable hW₁.path_measurable
  have hW'' := hW0'.combine hW1' hind A B hAB
  set ψ'' : Ω₀ × Ω₁ → C(Plane, ℝ) := fun ω => Φ (ψ' ω.1, T ω.2) with hψ''
  have hpair : Measurable (Prod.map ψ' T) := hψ'.measurable.prodMap hTm
  have hψ''m : Measurable ψ'' := hΦc.measurable.comp hpair
  have hfield : IsFieldOf k (fun v (ω : Ω₀ × Ω₁) => W₀ (A v) ω.1 + W₁ (B v) ω.2)
      (P₀.prod P₁) ψ'' := by
    refine ⟨hψ''m, fun x => ⟨g x, hk x, ?_⟩⟩
    have hBg : B (g x) = ∑ j, (c * G j x) • EuclideanSpace.single j (1 : ℝ) := by
      refine PiLp.ext fun i => ?_
      have h1 : B (g x) i = ⟪EuclideanSpace.single i (1 : ℝ), B (g x)⟫ := by
        rw [EuclideanSpace.inner_single_left]
        simp
      have h2 : Bs (EuclideanSpace.single i 1) = c • h i := by
        rw [hBsa]
        congr 1
        rw [Finset.sum_eq_single i (fun j _ hj => by
          rw [PiLp.single_apply, ite_eq_right hj, zero_smul])
          (fun h => (h (Finset.mem_univ _)).elim), PiLp.single_apply, ite_eq_left rfl, one_smul]
      rw [h1, hB, ContinuousLinearMap.adjoint_inner_right, h2, real_inner_smul_left,
        real_inner_comm, hgh]
      simp [Finset.sum_apply, Pi.single_apply]
    have h1 := sum_ae hW₁ Finset.univ (fun j => c * G j x) fun j => EuclideanSpace.single j (1 : ℝ)
    rw [← hBg] at h1
    have h2 := (measurePreserving_snd (μ := P₀) (ν := P₁)).quasiMeasurePreserving.ae_eq_comp h1
    have h3 := (measurePreserving_fst (μ := P₀) (ν := P₁)).quasiMeasurePreserving.ae_eq_comp
      (hψ'x x)
    filter_upwards [h2, h3] with ω e2 e3
    simp only [Function.comp_apply] at e2 e3
    rw [e2, ← e3, hψ'', hΦ]
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
      smul_eq_mul, hT, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hlawψ := hFL μ Ω (Ω₀ × Ω₁) P (P₀.prod P₁) W _ hW hW'' k k ψ ψ'' hψ hfield
    fun _ _ => rfl
  rw [hlawψ, ← hlaw, hν, Measure.map_prod_map _ _ hψ'.measurable hTm,
    Measure.map_map hΦc.measurable hpair]
  rfl

end PlanarASD.Decay
