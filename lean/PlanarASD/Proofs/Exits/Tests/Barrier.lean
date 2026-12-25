module

public import PlanarASD.Proofs.Exits.Tests.Small
public import PlanarASD.Proofs.Inverse.AssemblyBasic

/-! The cost of a barrier placed in a small square, for Lemma 13.6 on the squares of side
`l ≥ r^{1-2ζ}`. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.ExitTests

theorem gradient_comp_affine {g : Plane → ℝ} (hg : Differentiable ℝ g) (c : Plane) (s : ℝ)
    (y : Plane) : ∇ (fun x => g (c + s • x)) y = s • ∇ g (c + s • y) := by
  have h1 : HasFDerivAt (fun x : Plane => c + s • x) (s • ContinuousLinearMap.id ℝ Plane) y :=
    ((hasFDerivAt_id y).const_smul s).const_add c
  have h2 := ((hg (c + s • y)).hasFDerivAt.comp y h1).fderiv
  unfold gradient
  rw [show (fun x => g (c + s • x)) = g ∘ fun x : Plane => c + s • x from rfl, h2,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, map_smul]

/-- A flux without divergence stays without divergence after rescaling. -/
private theorem integral_inner_rescaled_flux {q₀ : Plane → Plane}
    (hdiv : ∀ φ : Plane → ℝ, IsTest univ φ → ∫ x, ⟪q₀ x, ∇ φ x⟫ = 0) (c : Plane) {s : ℝ}
    (hs : 0 < s) {φ : Plane → ℝ} (hφ : IsTest univ φ) :
    ∫ x, ⟪q₀ (s⁻¹ • (-c + x)), ∇ φ x⟫ = 0 := by
  have hφ' : IsTest univ fun y => φ (c + s • y) := by
    have := Spaces.isTest_comp_affine (z := c) hφ hs.ne'
    rwa [preimage_univ] at this
  have e : ∀ x, ⟪q₀ (s⁻¹ • (-c + x)), ∇ φ x⟫ =
      (fun y => ⟪q₀ y, ∇ φ (c + s • y)⟫) (s⁻¹ • (-c + x)) := by
    intro x
    have : c + s • s⁻¹ • (-c + x) = x := by
      rw [smul_inv_smul₀ hs.ne', add_neg_cancel_left]
    simp only [this]
  have e2 : ∫ y, ⟪q₀ y, ∇ φ (c + s • y)⟫ = 0 := by
    have h := hdiv _ hφ'
    simp only [gradient_comp_affine (hφ.contDiff.differentiable (by simp)) c s,
      real_inner_smul_right, integral_const_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hs.ne'
  rw [integral_congr_ae (Eventually.of_forall e),
    integral_rescale (fun y => ⟪q₀ y, ∇ φ (c + s • y)⟫) c hs, e2, mul_zero]

/-- The nine squares of side one which cover `3Q₀`, proof of Lemma 13.6. -/
private theorem integral_le_nine {h : Plane → ℝ} (h0 : ∀ x, 0 ≤ h x) (hi : Integrable h)
    (hsupp : ∀ x, x ∉ openSquare 0 3 → h x = 0) {K : ℝ}
    (hK : ∀ z : Plane, ∫ x in closedSquare z 1, h x ≤ K) : ∫ x, h x ≤ 9 * K := by
  set z : (Fin 2 → Fin 3) → Plane := fun j => WithLp.toLp 2 fun i => ((j i : ℕ) : ℝ) - 1 with hz
  have hm : ∀ j, MeasurableSet (closedSquare (z j) 1) := by
    intro j
    have e : closedSquare (z j) 1 = ⋂ i, {x : Plane | |x i - z j i| ≤ 1 / 2} := by
      ext x
      simp only [closedSquare, mem_ofPred_eq, mem_iInter]
    rw [e]
    refine MeasurableSet.iInter fun i => (isClosed_le ?_ continuous_const).measurableSet
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs
  have hpt : ∀ x, h x ≤ ∑ j, (closedSquare (z j) 1).indicator h x := by
    intro x
    by_cases hx : x ∈ openSquare 0 3
    · have : ∀ i, ∃ a : Fin 3, |x i - (((a : ℕ) : ℝ) - 1)| ≤ 1 / 2 := by
        intro i
        have hxi := abs_lt.1 (hx i)
        rw [PiLp.zero_apply, sub_zero] at hxi
        rcases le_or_gt (x i) (-(1 / 2)) with h1 | h1
        · exact ⟨0, abs_le.2 ⟨by norm_num; linarith [hxi.1], by norm_num; linarith⟩⟩
        rcases le_or_gt (x i) (1 / 2) with h2 | h2
        · exact ⟨1, abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
        · exact ⟨2, abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith [hxi.2]⟩⟩
      choose j hj using this
      have hxj : x ∈ closedSquare (z j) 1 := fun i => hj i
      have := Finset.single_le_sum (f := fun j => (closedSquare (z j) 1).indicator h x)
        (fun j _ => indicator_nonneg (fun y _ => h0 y) x) (Finset.mem_univ j)
      rwa [indicator_of_mem hxj] at this
    · rw [hsupp x hx]
      exact Finset.sum_nonneg fun j _ => indicator_nonneg (fun y _ => h0 y) x
  refine (integral_mono hi (integrable_finsetSum _ fun j _ => hi.indicator (hm j)) hpt).trans ?_
  rw [integral_finsetSum _ fun j _ => hi.indicator (hm j)]
  have : ∀ j, ∫ x, (closedSquare (z j) 1).indicator h x ≤ K := fun j => by
    rw [integral_indicator (hm j)]
    exact hK (z j)
  refine (Finset.sum_le_sum fun j _ => this j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- The pair of Proposition 3.3 for `ψ_c = s^{-γ}(ψ(c + s ·) - ψ(c))`, moved to the square of
side `3s` around `c`, proof of Lemma 13.6. -/
theorem barrier_square {γ ν s K : ℝ} (hν : 0 ≤ ν) (hs : 0 < s) (ψ : C(Plane, ℝ)) (c : Plane)
    {S : Set Plane} (hS : openSquare c (3 * s) ⊆ S) {V₀ : Plane → ℝ} {q₀ : Plane → Plane}
    (hbp : IsBarrierPair V₀ q₀)
    (hK : ∀ z : Plane, ∫ x in closedSquare z 1,
      costDensity (s ^ (-γ) * ν) (rebase γ c s ψ) (∇ V₀) q₀ x ≤ K) :
    ∃ (V : Plane → ℝ) (q : Plane → Plane), IsTest S V ∧ Measurable q ∧
      (∃ C : ℝ, ∀ x, ‖q x‖ ≤ C) ∧ tsupport q ⊆ S ∧
      (∀ φ : Plane → ℝ, IsTest univ φ → ∫ x, ⟪q x, ∇ φ x⟫ = 0) ∧
      (∀ x, V x ∈ Icc (0 : ℝ) 1) ∧ s ^ 2 ≤ ∫ x in S, V x ∧ S.indicator 1 c = (1 : ℝ) ∧
      ∫ x in S, costDensity ν ψ (∇ V) q x ≤ s ^ γ * (9 * K) := by
  have hbdd : Bornology.IsBounded (openSquare (0 : Plane) 3) := Spaces.isBounded_openSquare 0 3
  have hcV : HasCompactSupport V₀ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hbdd.subset hbp.support)
  have hcq : HasCompactSupport q₀ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hbdd.subset hbp.support_flux)
  have hV₀ : IsTest (openSquare 0 3) V₀ := ⟨hbp.contDiff, hcV, hbp.support⟩
  set V : Plane → ℝ := fun x => V₀ (s⁻¹ • (-c + x)) with hVdef
  have hV' : IsTest (openSquare c (3 * s)) V := isTest_rescale hV₀ c hs
  have hV : IsTest S V := hV'.mono hS
  set q : Plane → Plane := fun x =>
    s ^ (γ - 1) • q₀ (s⁻¹ • (-c + x)) + ψ c • rot (∇ V x) with hq
  have haff : Continuous fun x : Plane => s⁻¹ • (-c + x) := by fun_prop
  have hrc : Continuous fun x => rot (∇ V x) := Spaces.continuous_rot.comp hV.continuous_gradient
  have hm0 : Measurable fun x => q₀ (s⁻¹ • (-c + x)) := hbp.measurable_flux.comp haff.measurable
  have hqm : Measurable q :=
    (hm0.const_smul (s ^ (γ - 1))).add (hrc.measurable.const_smul (ψ c))
  obtain ⟨M, hM⟩ := hbp.bounded_flux
  obtain ⟨M', hM'⟩ := exists_bound_gradient hV
  have hs1 : 0 ≤ s ^ (γ - 1) := Real.rpow_nonneg hs.le _
  have hqb : ∀ x, ‖q x‖ ≤ s ^ (γ - 1) * M + |ψ c| * M' := by
    intro x
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs1]
      exact mul_le_mul_of_nonneg_left (hM _) hs1
    · rw [norm_smul, Real.norm_eq_abs, Spaces.norm_rot]
      exact mul_le_mul_of_nonneg_left (hM' x) (abs_nonneg _)
  have hback : ∀ x, c + s • s⁻¹ • (-c + x) = x := fun x => by
    rw [smul_inv_smul₀ hs.ne', add_neg_cancel_left]
  have hrot0 : rot 0 = 0 := by rw [← Spaces.rotL_apply, map_zero]
  have hqs : tsupport q ⊆ S := by
    set Kq := (fun y : Plane => c + s • y) '' tsupport q₀ ∪ tsupport V with hKq
    have hcomp : IsCompact Kq := (hcq.image (by fun_prop)).union hV.compact
    have hsub : Function.support q ⊆ Kq := by
      intro x hx
      by_contra h
      rw [hKq, mem_union, not_or] at h
      refine hx ?_
      have h1 : q₀ (s⁻¹ • (-c + x)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hy => h.1 ⟨_, hy, hback x⟩
      have h2 : ∇ V x = 0 := by rw [gradient, fderiv_of_notMem_tsupport ℝ h.2, map_zero]
      simp only [hq, h1, h2, hrot0, smul_zero, add_zero]
    refine (closure_minimal hsub hcomp.isClosed).trans (union_subset ?_ hV.support)
    rintro x ⟨y, hy, rfl⟩
    refine hS ?_
    have hy' : y ∈ openSquare 0 3 := hbp.support_flux hy
    rw [← preimage_affine_openSquare c (s := s) (a := 3) hs] at hy'
    exact hy'
  have hdiv₀ : ∀ φ : Plane → ℝ, IsTest univ φ → ∫ x, ⟪q₀ x, ∇ φ x⟫ = 0 := by
    intro φ hφ
    have := hbp.divergence_free (fun _ => 1) ⟨0, LipschitzWith.const 1⟩ φ hφ
    simpa only [one_mul] using this
  have hdiv : ∀ φ : Plane → ℝ, IsTest univ φ → ∫ x, ⟪q x, ∇ φ x⟫ = 0 := by
    intro φ hφ
    have hgi : Integrable (∇ φ) :=
      hφ.continuous_gradient.integrable_of_hasCompactSupport hφ.hasCompactSupport_gradient
    have i1 : Integrable fun x => ⟪q₀ (s⁻¹ • (-c + x)), ∇ φ x⟫ := by
      refine Integrable.mono' (hgi.norm.const_mul M)
        (hm0.aestronglyMeasurable.inner hgi.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    have i2 : Integrable fun x => ⟪rot (∇ V x), ∇ φ x⟫ := by
      refine Integrable.mono' (hgi.norm.const_mul M')
        (hrc.aestronglyMeasurable.inner hgi.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [Spaces.norm_rot]
      exact hM' x
    have h2 : ∫ x, ⟪rot (∇ V x), ∇ φ x⟫ = 0 := by
      have := integral_rot_gradient_test hV hφ 1
      simpa only [one_smul] using this
    simp only [hq, inner_add_left, real_inner_smul_left]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_inner_rescaled_flux hdiv₀ c hs hφ, h2, mul_zero, mul_zero, add_zero]
  have hIcc : ∀ x, V x ∈ Icc (0 : ℝ) 1 := fun x => hbp.mem_Icc _
  have hVi : Integrable V :=
    hV.contDiff.continuous.integrable_of_hasCompactSupport hV.compact
  have hcS : openSquare c s ⊆ S := by
    have h : openSquare c s ⊆ openSquare c (3 * s) := fun x hx i =>
      (hx i).trans_le (by linarith)
    exact h.trans hS
  have hint : s ^ 2 ≤ ∫ x in S, V x := by
    have h1 : ∫ x in openSquare c s, V x = s ^ 2 := by
      have : ∀ x ∈ openSquare c s, V x = (fun _ => (1 : ℝ)) x := by
        intro x hx
        refine hbp.eq_one _ fun i => ?_
        have hx' : x = c + s • s⁻¹ • (-c + x) := (hback x).symm
        rw [hx'] at hx
        have h2 : s⁻¹ • (-c + x) ∈ openSquare 0 1 := by
          rw [← preimage_affine_openSquare c (s := s) (a := 1) hs, one_mul]
          exact hx
        exact (h2 i).le
      rw [setIntegral_congr_fun (Spaces.isOpen_openSquare c s).measurableSet this,
        setIntegral_const, InverseAsm.volume_real_openSquare c hs, smul_eq_mul, mul_one]
    rw [← h1]
    exact setIntegral_mono_set hVi.integrableOn (Eventually.of_forall fun x => (hIcc x).1)
      (Eventually.of_forall hcS)
  have hc : c ∈ S := by
    refine hcS fun i => ?_
    rw [sub_self, abs_zero]
    exact half_pos hs
  refine ⟨V, q, hV, hqm, ⟨_, hqb⟩, hqs, hdiv, hIcc, hint, by rw [indicator_of_mem hc]; rfl, ?_⟩
  -- the cost
  set a := s ^ γ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hs _
  have e1 : s ^ (-γ) = a⁻¹ := Real.rpow_neg hs.le _
  have e2 : s ^ (γ - 1) = a / s := by rw [Real.rpow_sub hs, Real.rpow_one]
  set g := rebase γ c s ψ with hg
  set h₀ : Plane → ℝ := costDensity (s ^ (-γ) * ν) g (∇ V₀) q₀ with hh₀
  have hcost : ∀ x, costDensity ν ψ (∇ V) q x = a / s ^ 2 * h₀ (s⁻¹ • (-c + x)) := by
    intro x
    set y := s⁻¹ • (-c + x) with hy
    have hgrad : ∇ V x = s⁻¹ • ∇ V₀ y :=
      gradient_rescale (hbp.contDiff.differentiable (by simp)) c s x
    have hgy : g y = a⁻¹ * (ψ x - ψ c) := by
      have : g y = s ^ (-γ) * (ψ (c + s • y) - ψ c) := (rfl)
      rw [this, hy, hback, e1]
    have hw : q x - ψ x • rot (∇ V x) = (a / s) • (q₀ y - g y • rot (∇ V₀ y)) := by
      have h1 : q x = (a / s) • q₀ y + ψ c • rot (∇ V x) := by
        rw [← e2]
      rw [h1, hgrad, Spaces.rot_smul, hgy, smul_sub, smul_smul, smul_smul, smul_smul,
        add_sub_assoc, ← sub_smul, sub_eq_add_neg _ (_ • _), ← neg_smul]
      congr 2
      field_simp
      ring
    rw [hh₀, costDensity, costDensity, hw, hgrad, e1, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_inv, inv_inv]
    field_simp
  have hh₀0 : ∀ y, 0 ≤ h₀ y := by
    intro y
    have : 0 ≤ s ^ (-γ) * ν := mul_nonneg (Real.rpow_nonneg hs.le _) hν
    exact add_nonneg (mul_nonneg this (sq_nonneg _))
      (mul_nonneg (inv_nonneg.2 this) (sq_nonneg _))
  have hgr : MemLp (∇ V₀) 2 volume := hV₀.memLp_gradient 2 _
  have hqm₀ : MemLp q₀ 2 volume := by
    have : MemLp q₀ ⊤ volume :=
      memLp_top_of_bound hbp.measurable_flux.aestronglyMeasurable M (Eventually.of_forall hM)
    exact this.mono_exponent_of_measure_support_ne_top (s := tsupport q₀)
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) hcq.measure_lt_top.ne le_top
  have hgm : MemLp (fun y => g y • rot (∇ V₀ y)) 2 volume := by
    have hcont : Continuous fun y => g y • rot (∇ V₀ y) :=
      (map_continuous g).smul (Spaces.continuous_rot.comp hV₀.continuous_gradient)
    refine hcont.memLp_of_hasCompactSupport (hV₀.hasCompactSupport_gradient.mono fun y hy => ?_)
    intro h
    refine hy ?_
    simp only [h, hrot0, smul_zero]
  have hi₀ : Integrable h₀ := by
    have i1 := (hgr.integrable_norm_pow two_ne_zero).const_mul (s ^ (-γ) * ν)
    have i2 := ((hqm₀.sub hgm).integrable_norm_pow two_ne_zero).const_mul (s ^ (-γ) * ν)⁻¹
    exact i1.add i2
  have hsupp : ∀ y, y ∉ openSquare 0 3 → h₀ y = 0 := by
    intro y hy
    have h1 : q₀ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hbp.support_flux h)
    have h2 : ∇ V₀ y = 0 := hV₀.gradient_eq_zero_of_notMem hy
    simp only [hh₀, costDensity, h1, h2, hrot0, smul_zero, sub_zero, norm_zero]
    ring
  have h9 := integral_le_nine hh₀0 hi₀ hsupp hK
  have hi : Integrable fun x => a / s ^ 2 * h₀ (s⁻¹ • (-c + x)) :=
    ((hi₀.comp_smul (inv_ne_zero hs.ne')).comp_add_left (-c)).const_mul _
  rw [integral_congr_ae (Eventually.of_forall hcost)]
  refine (setIntegral_le_integral hi (Eventually.of_forall fun x => ?_)).trans ?_
  · exact mul_nonneg (div_nonneg ha0.le (sq_nonneg _)) (hh₀0 _)
  rw [integral_const_mul, integral_rescale h₀ c hs, ← mul_assoc, div_mul_cancel₀ a
    (pow_ne_zero 2 hs.ne')]
  exact mul_le_mul_of_nonneg_left h9 ha0.le

end PlanarASD.ExitTests
