module

public import PlanarASD.Proofs.Process.Square.Evolution
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Uniqueness in the solution class

Tool for `EvolutionUnique.Stmt` (§12.1). Let `d` be the difference of two solutions with the
same initial value and `X(t) = ∫₀ᵗ (d, ∇d)`. The equation says that `-𝓛_ν X = -d`, so that
`Z = R_1 X` satisfies `∂_t Z = 𝓛_ν Z`, `Z(0) = 0`, and dissipativity gives `Z = 0`. -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace PlanarASD.SquareSemi

variable {U : Set Plane} {ν M : ℝ} {ψ : Plane → ℝ} (h : Setting U ν ψ M)

/-- A linear map into a Hilbert space which is bounded below has a bounded left inverse. -/
theorem exists_leftInverse {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] (J : E →L[ℝ] G) {c : ℝ≥0}
    (hA : AntilipschitzWith c J) : ∃ T : G →L[ℝ] E, ∀ x, T (J x) = x := by
  have hcl : IsClosed (Set.range J) := hA.isClosed_range J.uniformContinuous
  have : CompleteSpace J.range := hcl.completeSpace_coe
  refine ⟨((J.equivRange hA.injective hcl).symm : J.range →L[ℝ] E).comp
    J.range.orthogonalProjectionOnto, fun x => ?_⟩
  have hx : J.range.orthogonalProjectionOnto (J x) = J.equivRange hA.injective hcl x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (J.equivRange hA.injective hcl x)
  change (J.equivRange hA.injective hcl).symm (J.range.orthogonalProjectionOnto (J x)) = x
  rw [hx, ContinuousLinearEquiv.symm_apply_apply]

include h in
/-- A bounded linear map which recovers an element of `H¹₀(U)` from its gradient. -/
theorem exists_recover : ∃ T : KU U →L[ℝ] V U, ∀ x : V U, T (x : HU U × KU U).2 = x := by
  obtain ⟨C, -, hC⟩ := h.poincare
  refine exists_leftInverse ((ContinuousLinearMap.snd ℝ (HU U) (KU U)).comp (V U).subtypeL)
    (c := Real.toNNReal (max C 1)) (ContinuousLinearMap.antilipschitz_of_bound _ fun x => ?_)
  rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_right _ _))]
  change ‖(x : HU U × KU U)‖ ≤ max C 1 * ‖(x : HU U × KU U).2‖
  rw [Prod.norm_def]
  exact max_le ((hC _ x.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (norm_nonneg _))) (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))

/-- The gradient of a solution as a measurable curve in `L²(U; ℝ²)`. -/
theorem exists_grad_curve {f : Plane → ℝ} {u : ℝ → Plane → ℝ} {p : ℝ → Plane → Plane}
    (hu : IsEvolution ν ψ U f u p) : ∃ κ : ℝ → KU U, StronglyMeasurable κ ∧
      (∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), κ s =ᵐ[volume.restrict U] p s) ∧
      ∀ T, MemLp κ 2 (volume.restrict (Ioc 0 T)) := by
  obtain ⟨F', hF'm, hF'⟩ := hu.gradMeasurable
  obtain ⟨κ, hκm, hκ⟩ := exists_curve (U := U) F' hF'm
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), p s =ᵐ[volume.restrict U] fun x => F' (s, x) :=
    Measure.ae_ae_of_ae_prod hF'
  have h2 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), κ s =ᵐ[volume.restrict U] p s := by
    filter_upwards [h1, hu.isH10] with s hs hH
    exact (hκ s (hH.gradMemLp.ae_eq hs)).trans hs.symm
  refine ⟨κ, hκm, h2, fun T => ?_⟩
  refine (memLp_two_iff_integrable_sq_norm hκm.aestronglyMeasurable).2
    ⟨(hκm.norm.pow 2).aestronglyMeasurable, ?_⟩
  change ∫⁻ s in Ioc 0 T, ‖‖κ s‖ ^ 2‖ₑ < ⊤
  have e : ∫⁻ s in Ioc 0 T, ‖‖κ s‖ ^ 2‖ₑ =
      ∫⁻ s in Ioc 0 T, eLpNorm (p s) 2 (volume.restrict U) ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h2] with s hs
    rw [enorm_pow, enorm_norm, Lp.enorm_def, eLpNorm_congr_ae hs]
  rw [e]
  exact hu.gradSq T

/-- The primitive `X` of a curve `d` in `H¹₀(U)` with `-𝓛_ν X = -d` vanishes, and so does `d`. -/
theorem eq_zero_of_primitive_eqn {y : ℝ → V U} (hy : ∀ a b : ℝ, IntervalIntegrable y volume a b)
    {d : ℝ → HU U} (hyd : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), (y s : HU U × KU U).1 = d s)
    (heq : ∀ s, 0 ≤ s → ∀ (φ : Plane → ℝ) (hφ : IsTest U φ), ⟪d s, testFun hφ⟫ =
      -form ν h.stream ((∫ r in (0 : ℝ)..s, y r : V U) : HU U × KU U).2 (testGrad hφ))
    {t : ℝ} (ht : 0 ≤ t) : d t = 0 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ → V U, X = fun s => ∫ r in (0 : ℝ)..s, y r := ⟨_, rfl⟩
  have hXc : Continuous X := by
    rw [hX]
    exact intervalIntegral.continuous_primitive hy 0
  obtain ⟨P₁, hP₁⟩ : ∃ P : V U →L[ℝ] HU U, ∀ x : V U, P x = (x : HU U × KU U).1 :=
    ⟨(ContinuousLinearMap.fst ℝ (HU U) (KU U)).comp (V U).subtypeL, fun _ => rfl⟩
  have hrel : ∀ s, 0 ≤ s → R h (d s) = R h (P₁ (X s)) - P₁ (X s) := by
    intro s hs
    have hsol : Solves h 1 (P₁ (X s) - d s) (X s : HU U × KU U) := by
      refine ⟨(X s).2, fun z hz => ?_⟩
      have hall : (0 : ℝ) * ⟪d s, z.1⟫ + form ν h.stream (X s : HU U × KU U).2 z.2 =
          ⟪-d s, z.1⟫ := by
        refine eqn_of_test h.stream (fun φ hφ => ?_) hz
        rw [zero_mul, zero_add, inner_neg_left, heq s hs φ hφ, neg_neg, hX]
      rw [zero_mul, zero_add, inner_neg_left] at hall
      rw [hall, hP₁, inner_sub_left]
      ring
    have h1 := eq_res h (lam := one') hsol
    rw [← hP₁] at h1
    change P₁ (X s) = R h (P₁ (X s) - d s) at h1
    rw [map_sub] at h1
    nth_rewrite 2 [h1]
    abel
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → HU U, Z = fun s => R h (P₁ (X s)) := ⟨_, rfl⟩
  have hZc : Continuous Z := by
    rw [hZ]
    exact (R h).continuous.comp (P₁.continuous.comp hXc)
  have hZint : ∀ s, 0 ≤ s → Z s = ∫ r in (0 : ℝ)..s, (Z r - P₁ (X r)) := by
    intro s hs
    have e : Z s = ∫ r in (0 : ℝ)..s, (R h).comp P₁ (y r) := by
      rw [hZ, hX]
      exact (((R h).comp P₁).intervalIntegral_comp_comm (hy 0 s)).symm
    rw [e, intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hyd,
      ae_restrict_mem measurableSet_Ioc] with r hr hr'
    rw [ContinuousLinearMap.comp_apply, hP₁ (y r), hr, hrel r hr'.1.le, hZ]
  have hZd : ∀ s, 0 < s → HasDerivAt Z (Z s - P₁ (X s)) s := by
    intro s hs
    have hc : Continuous fun r => Z r - P₁ (X r) := hZc.sub (P₁.continuous.comp hXc)
    refine (hc.integral_hasStrictDerivAt 0 s).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact hZint r (le_of_lt hr)
  have hder : ∀ r, 0 < r → ∃ D, HasDerivAt (fun r => ‖Z r‖ ^ 2) D r ∧ D ≤ 0 := by
    intro r hr
    refine ⟨_, hasDerivAt_norm_sq (hZd r hr), ?_⟩
    have e : ⟪Z r, Z r - P₁ (X r)⟫ = -(ν * ‖Γ h (P₁ (X r))‖ ^ 2) := by
      rw [real_inner_comm, hZ]
      exact inner_gen h _
    rw [e]
    have := mul_nonneg h.pos.le (sq_nonneg ‖Γ h (P₁ (X r))‖)
    linarith
  have hZ0 : Z t = 0 := by
    have hanti : AntitoneOn (fun r => ‖Z r‖ ^ 2) (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hZc.norm.pow 2).continuousOn
        (fun r hr => ?_) fun r hr => ?_
      · rw [interior_Icc] at hr
        obtain ⟨D, hD, -⟩ := hder r hr.1
        exact hD.differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hr
        obtain ⟨D, hD, hD0⟩ := hder r hr.1
        rw [hD.deriv]
        exact hD0
    have h00 : Z 0 = 0 := by
      rw [hZint 0 le_rfl, intervalIntegral.integral_same]
    have := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    dsimp only at this
    rw [h00, norm_zero, zero_pow two_ne_zero] at this
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm this (sq_nonneg _)))
  have hX0 : P₁ (X t) = 0 := by
    refine R_injective h ?_
    rw [map_zero]
    rw [hZ] at hZ0
    exact hZ0
  refine R_injective h ?_
  rw [hrel t ht, hX0, map_zero, sub_zero]

/-- The difference of two solutions with the same initial value, against a test function. -/
theorem inner_diff_eqn {f : Plane → ℝ} {u u₀ : ℝ → Plane → ℝ} {p p₀ : ℝ → Plane → Plane}
    (hu : IsEvolution ν ψ U f u p) (hu₀ : IsEvolution ν ψ U f u₀ p₀) {κ κ₀ : ℝ → KU U}
    (hκ : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), κ s =ᵐ[volume.restrict U] p s)
    (hκ₀ : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), κ₀ s =ᵐ[volume.restrict U] p₀ s)
    {s : ℝ} (hs : 0 ≤ s) (hi : MemLp κ 2 (volume.restrict (Ioc 0 s)))
    (hi₀ : MemLp κ₀ 2 (volume.restrict (Ioc 0 s))) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    (∫ x in U, u s x * φ x) - ∫ x in U, u₀ s x * φ x =
      -∫ r in Ioc 0 s, formL ν h.stream (testGrad hφ) (κ r - κ₀ r) := by
  have conv : ∀ {p' : ℝ → Plane → Plane} {κ' : ℝ → KU U},
      (∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), κ' r =ᵐ[volume.restrict U] p' r) →
      ∫ r in Ioc 0 s, ∫ x in U, ⟪flux ν ψ (p' r) x, ∇ φ x⟫ =
        ∫ r in Ioc 0 s, formL ν h.stream (testGrad hφ) (κ' r) := by
    intro p' κ' hk
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hk] with r hr
    rw [formL_apply]
    exact integral_flux h.stream hr (coeFn_testGrad hφ)
  have hint : ∀ {κ' : ℝ → KU U}, MemLp κ' 2 (volume.restrict (Ioc 0 s)) →
      Integrable (fun r => formL ν h.stream (testGrad hφ) (κ' r)) (volume.restrict (Ioc 0 s)) :=
    fun hk => (formL ν h.stream (testGrad hφ)).integrable_comp (hk.integrable one_le_two)
  have e1 := hu.eqn φ hφ s hs
  have e2 := hu₀.eqn φ hφ s hs
  rw [conv hκ] at e1
  rw [conv hκ₀] at e2
  simp only [map_sub]
  rw [e1, e2, integral_sub (hint hi) (hint hi₀)]
  ring

/-- Uniqueness: a solution is the orbit of the semigroup. -/
theorem evolution_eq_orbit {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U))
    {u : ℝ → Plane → ℝ} {p : ℝ → Plane → Plane} (hu : IsEvolution ν ψ U f u p) {t : ℝ}
    (ht : 0 ≤ t) : u t =ᵐ[volume.restrict U] orbit h (hf.toLp f) t := by
  obtain ⟨u₀, p₀, hu₀, hu0, -⟩ := exists_evolution h hf
  obtain ⟨κ, hκm, hκ, hκ2⟩ := exists_grad_curve hu
  obtain ⟨κ₀, hκm₀, hκ₀, hκ2₀⟩ := exists_grad_curve hu₀
  obtain ⟨T, hT⟩ := exists_recover h
  obtain ⟨z, hz⟩ : ∃ z : ℝ → KU U, z = (Ioi 0).indicator fun s => κ s - κ₀ s := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ → V U, y = fun s => T (z s) := ⟨_, rfl⟩
  -- the difference `d`, as a curve
  have hmem : ∀ s, 0 ≤ s → MemLp (fun x => u s x - u₀ s x) 2 (volume.restrict U) :=
    fun s hs => (hu.memLp s hs).sub (hu₀.memLp s hs)
  obtain ⟨d, hdae⟩ : ∃ d : ℝ → HU U, ∀ s, 0 ≤ s →
      d s =ᵐ[volume.restrict U] fun x => u s x - u₀ s x := by
    refine ⟨fun s => if hs : 0 ≤ s then (hmem s hs).toLp _ else 0, fun s hs => ?_⟩
    dsimp only
    rw [dite_eq_left hs]
    exact (hmem s hs).coeFn_toLp
  have hyd : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), (y s : HU U × KU U).1 = d s ∧
      (y s : HU U × KU U).2 = κ s - κ₀ s := by
    filter_upwards [hu.isH10, hu₀.isH10, hκ, hκ₀, ae_restrict_mem measurableSet_Ioi]
      with s h1 h2 h3 h4 hs
    have hs' : 0 < s := hs
    have hm : (d s, κ s - κ₀ s) ∈ V U := by
      refine mem_V.2 ((IsH10.sub h1 h2).congr_ae (hdae s hs'.le).symm ?_)
      filter_upwards [Lp.coeFn_sub (κ s) (κ₀ s), h3, h4] with x a b c
      rw [a, Pi.sub_apply, Pi.sub_apply, b, c]
    have hys : y s = ⟨_, hm⟩ := by
      rw [hy]
      dsimp only
      rw [hz, indicator_of_mem hs]
      exact hT ⟨_, hm⟩
    rw [hys]
    exact ⟨rfl, rfl⟩
  have hzi : ∀ b : ℝ, IntegrableOn z (Iic b) := by
    intro b
    rw [hz, IntegrableOn, integrable_indicator_iff (measurableSet_Ioi (a := (0 : ℝ))),
      IntegrableOn, Measure.restrict_restrict (measurableSet_Ioi (a := (0 : ℝ))), Ioi_inter_Iic]
    exact ((hκ2 b).sub (hκ2₀ b)).integrable one_le_two
  have hyb : ∀ b : ℝ, IntegrableOn y (Iic b) := by
    intro b
    rw [hy]
    exact T.integrable_comp (hzi b)
  have hyi : ∀ b : ℝ, IntegrableOn y (Ioc 0 b) := fun b => (hyb b).mono_set Ioc_subset_Iic_self
  have hyint : ∀ a b : ℝ, IntervalIntegrable y volume a b := fun a b =>
    ⟨(hyb b).mono_set Ioc_subset_Iic_self, (hyb a).mono_set Ioc_subset_Iic_self⟩
  have heq : ∀ s, 0 ≤ s → ∀ (φ : Plane → ℝ) (hφ : IsTest U φ), ⟪d s, testFun hφ⟫ =
      -form ν h.stream ((∫ r in (0 : ℝ)..s, y r : V U) : HU U × KU U).2 (testGrad hφ) := by
    intro s hs φ hφ
    obtain ⟨P₂, hP₂⟩ : ∃ P : V U →L[ℝ] KU U, ∀ x : V U, P x = (x : HU U × KU U).2 :=
      ⟨(ContinuousLinearMap.snd ℝ (HU U) (KU U)).comp (V U).subtypeL, fun _ => rfl⟩
    have e3 : form ν h.stream ((∫ r in (0 : ℝ)..s, y r : V U) : HU U × KU U).2 (testGrad hφ) =
        ∫ r in Ioc 0 s, formL ν h.stream (testGrad hφ) (κ r - κ₀ r) := by
      rw [← formL_apply, ← hP₂, intervalIntegral.integral_of_le hs]
      refine (((formL ν h.stream (testGrad hφ)).comp P₂).integral_comp_comm (hyi s)).symm.trans
        (integral_congr_ae ?_)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hyd] with r hr
      rw [ContinuousLinearMap.comp_apply, hP₂, hr.2]
    have e4 : ⟪d s, testFun hφ⟫ = (∫ x in U, u s x * φ x) - ∫ x in U, u₀ s x * φ x := by
      have a : Integrable (fun x => u s x * φ x) (volume.restrict U) :=
        (hu.memLp s hs).integrable_mul (hφ.memLp 2 (volume.restrict U))
      have b : Integrable (fun x => u₀ s x * φ x) (volume.restrict U) :=
        (hu₀.memLp s hs).integrable_mul (hφ.memLp 2 (volume.restrict U))
      rw [inner_HU (hdae s hs) (coeFn_testFun hφ), ← integral_sub a b]
      simp only [sub_mul]
    rw [e4, e3]
    exact inner_diff_eqn h hu hu₀ hκ hκ₀ hs (hκ2 s) (hκ2₀ s) hφ
  have hd0 : d t = 0 :=
    eq_zero_of_primitive_eqn h hyint (hyd.mono fun _ x => x.1) heq ht
  have := hdae t ht
  rw [hd0] at this
  filter_upwards [this, Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x h1 h2
  rw [h2, Pi.zero_apply] at h1
  rw [sub_eq_zero.1 h1.symm, hu0]

end PlanarASD.SquareSemi
