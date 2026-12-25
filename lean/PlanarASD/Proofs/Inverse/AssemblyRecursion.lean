module

public import PlanarASD.Proofs.Inverse.AssemblyMoments
public import PlanarASD.Statements.Field.Products
public import PlanarASD.Statements.Field.Shells
public import PlanarASD.Statements.Section3.Moments

/-! Assembly of Proposition 3.1 (§5.2) and of Lemma 5.4, from the product
inequality of Lemma 4.7(ii), the invariance and the uniqueness of the law of the stream, and
Lemmas 5.2 and 5.3. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

open InverseAsm

namespace InverseAsm

theorem rebase_rebase {γ r : ℝ} (w c : Plane) (f : C(Plane, ℝ)) :
    rebase γ c r (rebase γ w 1 f) = rebase γ (w + c) r f := by
  ext x
  simp only [rebase, ContinuousMap.coe_mk, Real.one_rpow, one_mul, one_smul, add_assoc]
  ring

/-- The norm in a square and in its translate, for the shifted stream. -/
theorem coarseNorm_translate (hS : InverseScaling.Stmt) (γ : ℝ) (w c : Plane) {r y : ℝ}
    (hr : 0 < r) (hy : 0 < y) (f : C(Plane, ℝ)) :
    coarseNorm (openSquare (w + c) r) y f = coarseNorm (openSquare c r) y (rebase γ w 1 f) := by
  rw [coarseNorm, coarseNorm, coarseInv_rebase hS γ (w + c) hr hy f,
    coarseInv_rebase hS γ c hr hy (rebase γ w 1 f), rebase_rebase]

end InverseAsm

/-- It is rare that `k` squares of `𝒟_m(Q)` have a large matrix, proof of Proposition 3.1. The
squares of `𝒟_m(Q)` for the centred square `Q` are translates of mesh squares; the law of the
increments does not change. -/
theorem ManyLargeTerms.proof_of (hP : ProductSquares.Stmt) (hI : StreamInvariance.Stmt)
    (hF : CoarseInvForm.Stmt) (hC : InverseContinuous.Stmt) (hL : InverseLaw.Stmt)
    (hM : MeanInvMonotone.Stmt) (hS : InverseScaling.Stmt) (hD : InverseLocal.Stmt) :
    ManyLargeTerms.Stmt := by
  classical
  intro φ μ _ hφ hμ γ hγ p hp
  have hγ' : 0 < min γ (1 - γ) := lt_min hγ.1 (by linarith [hγ.2])
  obtain ⟨C, C1, hP⟩ := hP φ μ hφ hμ (min γ (1 - γ)) hγ'
  replace hP := hP γ ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  set ξ := min γ (1 - γ) / 2 with hξ
  have ξ0 : 0 < ξ := by positivity
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ ξ) atTop atTop :=
    (tendsto_rpow_atTop ξ0).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk, hk1⟩ := ((h1.eventually_ge_atTop (2 * p * C)).and
    (eventually_ge_atTop 1)).exists
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk1
  refine ⟨k, hk1, fun Ω _ P _ ψ hψ m y hy T hT τ hτ => ?_⟩
  have mψ : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  set A := (3 : ℝ) ^ (γ * m) * meanInv P (fun ω => ψ ω) ((3 : ℝ) ^ (γ * m) * y) with hA
  set r : ℝ := 1 / 3 ^ m with hr
  have r0 : 0 < r := by positivity
  let e : T ≃ Fin k := T.equivFinOfCardEq hT
  let M : Fin k → Fin 2 → ℤ := fun a j => (((e.symm a).1 j : ℕ) : ℤ)
  have hMi : Function.Injective M := by
    intro a b hab
    refine e.symm.injective (Subtype.ext (funext fun j => Fin.ext ?_))
    have h2 : M a j = M b j := congrFun hab j
    simp only [M] at h2
    exact_mod_cast h2
  let w : Plane := WithLp.toLp 2 fun _ => -(1 / 2)
  have hw : ∀ i : Fin 2 → Fin (3 ^ m), subCentre 0 1 (3 ^ m) i =
      w + meshCentre r fun j => (((i j : ℕ) : ℤ)) := by
    intro i
    ext j
    simp only [subCentre_apply, PiLp.add_apply, meshCentre, w, PiLp.zero_apply, hr]
    push_cast; ring
  let G : Fin k → Set C(Plane, ℝ) := fun a =>
    {f | τ * A < coarseNorm (openSquare (meshCentre r (M a)) r) y f}
  have mG : ∀ a, MeasurableSet (G a) := fun a =>
    (isOpen_lt continuous_const (continuous_coarseNorm hC _ r0 hy)).measurableSet
  let F : Fin k → C(Plane, ℝ) → ℝ≥0∞ := fun a => (G a).indicator fun _ => 1
  -- the translation
  have mR : Measurable fun ω => rebase γ w 1 (ψ ω) := (continuous_rebase γ w 1).measurable.comp mψ
  have law : P.map (fun ω => rebase γ w 1 (ψ ω)) = P.map ψ := by
    simpa using (hI φ μ hφ hμ γ hγ Ω P ψ hψ).1 w 0
  have e1 : {ω | ∀ i ∈ T, τ * A < coarseNorm (cell 0 1 m i) y (ψ ω)} =
      (fun ω => rebase γ w 1 (ψ ω)) ⁻¹' ⋂ a, G a := by
    ext ω
    have e2 : ∀ i, coarseNorm (cell 0 1 m i) y (ψ ω) =
        coarseNorm (openSquare (meshCentre r fun j => (((i j : ℕ) : ℤ))) r) y
          (rebase γ w 1 (ψ ω)) := fun i => by
      rw [cell, hw, coarseNorm_translate hS γ w _ r0 hy (ψ ω)]
    simp only [mem_ofPred_eq, mem_preimage, mem_iInter, e2, G, M]
    refine ⟨fun h a => h _ (e.symm a).2, fun h i hi => ?_⟩
    have := h (e ⟨i, hi⟩)
    rwa [e.symm_apply_apply] at this
  have e3 : P {ω | ∀ i ∈ T, τ * A < coarseNorm (cell 0 1 m i) y (ψ ω)} =
      ∫⁻ ω, ∏ a, F a (ψ ω) ∂P := by
    rw [e1, ← Measure.map_apply mR (MeasurableSet.iInter mG), law,
      Measure.map_apply mψ (MeasurableSet.iInter mG),
      ← lintegral_indicator_one (mψ (MeasurableSet.iInter mG))]
    refine lintegral_congr fun ω => ?_
    by_cases h : ∀ a, ψ ω ∈ G a
    · rw [indicator_of_mem (by simpa using h), Finset.prod_eq_one fun a _ =>
        indicator_of_mem (h a) _]; rfl
    · rw [indicator_of_notMem (by simpa using h)]
      push Not at h
      obtain ⟨a, ha⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ a) (indicator_of_notMem ha _)).symm
  -- the product inequality
  set q := C * (k : ℝ) ^ (1 - ξ) with hq
  have q0 : 0 < q := by positivity
  have h2 := (hP Ω P ψ hψ k F q hk1 fun a => measurable_const.indicator (mG a)).1 r M r0 hMi
    (fun a f g hfg => by
      have : (f ∈ G a) = (g ∈ G a) := by
        have h4 : coarseInv (openSquare (meshCentre r (M a)) r) y f =
          coarseInv (openSquare (meshCentre r (M a)) r) y g := hD _ r y r0 hy f g hfg
        simp only [G, mem_ofPred_eq, coarseNorm, h4]
      simp only [F, indicator, this]) le_rfl
  rw [e3]
  refine h2.trans ?_
  have h3 : ∀ a, (∫⁻ ω, F a (ψ ω) ^ q ∂P) ^ (1 / q) ≤ ENNReal.ofReal (2 / τ) ^ (1 / q) := by
    intro a
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have e4 : ∀ ω, F a (ψ ω) ^ q = (ψ ⁻¹' G a).indicator 1 ω := fun ω => by
      by_cases h : ψ ω ∈ G a
      · simp only [F]; rw [indicator_of_mem h, indicator_of_mem (by exact h)]; simp
      · simp only [F]; rw [indicator_of_notMem h, indicator_of_notMem (by exact h),
          ENNReal.zero_rpow_of_pos q0]
    simp only [e4]
    rw [lintegral_indicator_one (mψ (mG a))]
    exact tail_cell hF hC hL hM hφ hμ hγ hψ _ m hy (by linarith)
  refine (Finset.prod_le_prod fun a _ => h3 a).trans ?_
  have t0 : 0 < 2 / τ := by positivity
  have t1 : 2 / τ ≤ 1 := (div_le_one (by linarith)).2 hτ
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos t0]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge t0 t1 ?_)
  have e5 : 1 / q * k = (k : ℝ) ^ ξ / C := by
    rw [hq, Real.rpow_sub k0, Real.rpow_one]; field_simp
  rw [e5, le_div_iff₀ (by linarith)]
  exact hk

namespace InverseAsm

/-- The `L^p` norm of the matrix norm in a square of side `l`. -/
theorem eLpNorm_coarseNorm (hL : InverseLaw.Stmt) (hC : InverseContinuous.Stmt) {φ : Plane → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : Ω → C(Plane, ℝ)} (hψ : IsStream φ μ γ P ψ) (z : Plane) {l ν : ℝ} (hl : IsTriadic l)
    (hν : 0 < ν) (p : ℝ≥0∞) : eLpNorm (fun ω => coarseNorm (openSquare z l) ν (ψ ω)) p P =
      ENNReal.ofReal (l ^ (-γ)) *
        eLpNorm (fun ω => coarseNorm (openSquare 0 1) (ν * l ^ (-γ)) (ψ ω)) p P := by
  have l0 : 0 < l := by obtain ⟨n, rfl⟩ := hl; positivity
  have ν0 : 0 < ν * l ^ (-γ) := by positivity
  have mψ : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have m1 := measurable_coarseNorm hC mψ z l0 hν
  have m2 := (measurable_coarseNorm hC mψ 0 one_pos ν0).const_mul (l ^ (-γ))
  have h1 := map_coarseNorm hL hC hφ hμ hγ hψ z hl hν
  have h2 := congrArg (fun κ : Measure ℝ => eLpNorm id p κ) h1
  rw [eLpNorm_map_measure aestronglyMeasurable_id m1.aemeasurable,
    eLpNorm_map_measure aestronglyMeasurable_id m2.aemeasurable] at h2
  have h3 := eLpNorm_const_smul (l ^ (-γ))
    (fun ω => coarseNorm (openSquare 0 1) (ν * l ^ (-γ)) (ψ ω)) p P
  rw [Real.enorm_of_nonneg (by positivity)] at h3
  exact h2.trans h3

theorem eLpNorm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} (hp : 0 < p) {f : Ω → ℝ}
    (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) :
    eLpNorm f (ENNReal.ofReal p) P = (∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂P) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [fun ω => Real.enorm_of_nonneg (h0 ω)]

theorem iSup_rpow_le_sum {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → ℝ≥0∞) (p : ℝ) :
    (⨆ i, X i) ^ p ≤ ∑ i, X i ^ p := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := X)
  rw [← hi]
  exact Finset.single_le_sum (f := fun i => X i ^ p) (fun _ _ => zero_le) (Finset.mem_univ i)

/-- Jensen's inequality for powers, `0 < q ≤ p`. -/
theorem lintegral_rpow_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q p : ℝ} (hqp : q ≤ p) (hq : 0 < q) {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f P) : ∫⁻ ω, f ω ^ q ∂P ≤ (∫⁻ ω, f ω ^ p ∂P) ^ (q / p) := by
  have h1 := eLpNorm'_le_eLpNorm'_of_exponent_le hq hqp P hf.aestronglyMeasurable
  simp only [eLpNorm', enorm_eq_self] at h1
  have h2 := ENNReal.rpow_le_rpow h1 hq.le
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    one_div_mul_eq_div] at h2

end InverseAsm

/-- The recursion for the normalized moments of the norm, proof of Proposition 3.1. -/
theorem MomentRecursion.proof_of (hT : ManyLargeTerms.Stmt) (hS : Subadditive.Stmt)
    (hC : InverseContinuous.Stmt) (hL : InverseLaw.Stmt) (hM : MeanInvMonotone.Stmt) :
    MomentRecursion.Stmt := by
  intro φ μ _ hφ hμ γ hγ p hp
  have g1 : 0 < 1 - γ := by linarith [hγ.2]
  have p1 : 1 ≤ p := le_trans (by rw [le_div_iff₀ g1]; linarith [hγ.1]) hp.le
  have p0 : 0 < p := by linarith
  obtain ⟨k, hk, hT⟩ := hT φ μ hφ hμ γ hγ p p1
  -- the choice of `N = 3 ^ m`
  set δ := 2 - 2 * γ - 2 / p with hδ
  have δ0 : 0 < δ := by
    have : 1 / p < 1 - γ := by
      rw [div_lt_iff₀ p0]; rw [div_lt_iff₀ g1] at hp; linarith
    rw [hδ, show 2 / p = 2 * (1 / p) by ring]; linarith
  have h1 : Tendsto (fun m : ℕ => (k : ℝ) * (3 : ℝ) ^ (-(δ * m))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => ((3 : ℝ) ^ (-δ)) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have h3 := h2.const_mul (k : ℝ)
    rw [mul_zero] at h3
    refine h3.congr fun m => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul]
  obtain ⟨m, hm, hm1⟩ := ((h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹))).and
    (eventually_ge_atTop 1)).exists
  set N : ℝ := (3 : ℝ) ^ (γ * m) with hN
  have N0 : 0 < N := by positivity
  have N1 : 1 ≤ N := Real.one_le_rpow (by norm_num) (by have := hγ.1; positivity)
  set K : ℝ := (2 ^ p * (1 + (9 ^ m : ℝ) ^ k)) ^ (1 / p) with hK
  have K0 : 0 < K := by positivity
  refine ⟨m, hm1, N ^ 2 * K, by positivity, fun Ω _ P _ ψ hψ y hy => ?_⟩
  have mψ : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have y0 : 0 < N * y := by positivity
  set c := meanInv P (fun ω => ψ ω) y with hc
  set c' := meanInv P (fun ω => ψ ω) (N * y) with hc'
  have c0 : 0 < c := (hM Ω P ψ mψ y hy).1
  have c0' : 0 < c' := (hM Ω P ψ mψ _ y0).1
  have cc : c' ≤ N * c := ((hM Ω P ψ mψ y hy).2.2 N N1).1
  set A := N * c' with hA
  have A0 : 0 < A := by positivity
  let X : (Fin 2 → Fin (3 ^ m)) → Ω → ℝ≥0∞ := fun i ω =>
    ENNReal.ofReal (coarseNorm (cell 0 1 m i) y (ψ ω) / A)
  have mN : ∀ i, Measurable fun ω => coarseNorm (cell 0 1 m i) y (ψ ω) := fun i =>
    measurable_coarseNorm hC mψ _ (side_pos one_pos m) hy
  have mX : ∀ i, Measurable (X i) := fun i => ((mN i).div_const A).ennreal_ofReal
  let κ : Ω → ℝ≥0∞ := fun ω => kthLargest k fun i => X i ω
  have mκ : Measurable κ := measurable_kthLargest k mX
  have mS : Measurable fun ω => ⨆ i, X i ω := .iSup mX
  -- the `k`-th largest term
  have hκ : (∫⁻ ω, κ ω ^ p ∂P) ^ (1 / p) ≤ ENNReal.ofReal K := by
    have h2 := KthLargestMoment.proof p p1 _ k Ω P X mX fun T hTk τ hτ => by
      have h4 : {ω | ∀ i ∈ T, ENNReal.ofReal τ < X i ω} ⊆
          {ω | ∀ i ∈ T, τ * A < coarseNorm (cell 0 1 m i) y (ψ ω)} := by
        intro ω hω i hi
        have h3 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 (hω i hi)
        exact (lt_div_iff₀ A0).1 h3
      exact (measure_mono h4).trans (hT Ω P ψ hψ m y hy T hTk τ hτ)
    rw [card_index] at h2
    push_cast at h2
    refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans (le_of_eq ?_)
    rw [hK, ENNReal.ofReal_rpow_of_pos (by positivity)]
  -- the largest term
  set b := eLpNorm (fun ω => coarseNorm (openSquare 0 1) (N * y) (ψ ω)) (ENNReal.ofReal p) P /
    ENNReal.ofReal c' with hb
  have hX : ∀ i, ∫⁻ ω, X i ω ^ p ∂P = b ^ p := by
    intro i
    have h2 := eLpNorm_coarseNorm hL hC hφ hμ hγ hψ (subCentre 0 1 (3 ^ m) i) (isTriadic_side m) hy
      (ENNReal.ofReal p)
    rw [side_rpow, ← hN, mul_comm y N] at h2
    have h3 : (∫⁻ ω, X i ω ^ p ∂P) ^ (1 / p) = b := by
      rw [← eLpNorm_eq p0 ((mN i).div_const A) fun ω =>
        div_nonneg (coarseNorm_nonneg _ _ _) A0.le]
      have h4 := eLpNorm_const_smul A⁻¹ (fun ω => coarseNorm (cell 0 1 m i) y (ψ ω))
        (ENNReal.ofReal p) P
      have h5 : (fun ω => coarseNorm (cell 0 1 m i) y (ψ ω) / A) =
          A⁻¹ • fun ω => coarseNorm (cell 0 1 m i) y (ψ ω) := by
        ext ω; rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [h5, h4, Real.enorm_of_nonneg (by positivity)]
      refine (congrArg (ENNReal.ofReal A⁻¹ * ·) h2).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hb, ENNReal.div_eq_inv_mul,
        ← ENNReal.ofReal_inv_of_pos c0']
      congr 2
      rw [hA]; field_simp
    rw [← h3, ← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one]
  have hmax : (∫⁻ ω, (⨆ i, X i ω) ^ p ∂P) ^ (1 / p) ≤
      ENNReal.ofReal ((9 ^ m : ℝ) ^ (1 / p)) * b := by
    have h2 : ∫⁻ ω, (⨆ i, X i ω) ^ p ∂P ≤ ENNReal.ofReal (9 ^ m) * b ^ p := by
      refine (lintegral_mono fun ω => iSup_rpow_le_sum (fun i => X i ω) p).trans (le_of_eq ?_)
      rw [lintegral_finsetSum _ fun i _ => (mX i).pow_const p]
      simp only [hX]
      rw [Finset.sum_const, Finset.card_univ, card_index, nsmul_eq_mul, ENNReal.ofReal_pow
        (by norm_num)]
      norm_num
    refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel p0.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (by positivity)]
  -- the subdivision
  set B : ℝ≥0∞ := ENNReal.ofReal ((9 ^ m : ℝ)⁻¹ * A) with hB
  have sub : ∀ ω, ENNReal.ofReal (coarseNorm (openSquare 0 1) y (ψ ω)) ≤
      B * (k * ⨆ i, X i ω) + B * (ENNReal.ofReal (9 ^ m) * κ ω) := by
    intro ω
    have h2 := (hS 0 1 y one_pos hy (ψ ω) (ψ ω).continuous.continuousOn m).2
    have h3 : (9 ^ m : ℝ)⁻¹ * ∑ i, coarseNorm (cell 0 1 m i) y (ψ ω) =
        (9 ^ m : ℝ)⁻¹ * A * ∑ i, coarseNorm (cell 0 1 m i) y (ψ ω) / A := by
      rw [← Finset.sum_div]; field_simp
    rw [h3] at h2
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ← mul_add,
      ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (coarseNorm_nonneg _ _ _) A0.le]
    refine mul_le_mul_right ?_ _
    have h4 := SumOfLargest.proof _ k hk fun i => X i ω
    rw [card_index] at h4
    refine h4.trans (le_of_eq ?_)
    congr 2
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
  have scale : ∀ (a : ℝ≥0∞) (f : Ω → ℝ≥0∞), Measurable f →
      (∫⁻ ω, (a * f ω) ^ p ∂P) ^ (1 / p) = a * (∫⁻ ω, f ω ^ p ∂P) ^ (1 / p) := by
    intro a f hf
    simp only [ENNReal.mul_rpow_of_nonneg _ _ p0.le]
    rw [lintegral_const_mul _ (hf.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel p0.ne', ENNReal.rpow_one]
  have main : eLpNorm (fun ω => coarseNorm (openSquare 0 1) y (ψ ω)) (ENNReal.ofReal p) P ≤
      B * (k * (ENNReal.ofReal ((9 ^ m : ℝ) ^ (1 / p)) * b)) +
        B * (ENNReal.ofReal (9 ^ m) * ENNReal.ofReal K) := by
    rw [eLpNorm_eq p0 (measurable_coarseNorm hC mψ 0 one_pos hy) fun ω => coarseNorm_nonneg _ _ _]
    refine (ENNReal.rpow_le_rpow (lintegral_mono fun ω => ENNReal.rpow_le_rpow (sub ω) p0.le)
      (by positivity)).trans ?_
    refine (ENNReal.lintegral_Lp_add_le ((mS.const_mul _).const_mul B).aemeasurable
      ((mκ.const_mul _).const_mul B).aemeasurable p1).trans (add_le_add ?_ ?_)
    · rw [scale _ _ (mS.const_mul _), scale _ _ mS]; gcongr
    · rw [scale _ _ (mκ.const_mul _), scale _ _ mκ]; gcongr
  have hAc : A / c ≤ N ^ 2 := by
    rw [div_le_iff₀ c0, hA]; nlinarith
  have r9 : (9 : ℝ) ^ m = (3 : ℝ) ^ ((2 : ℝ) * m) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num
  have coef : (9 ^ m : ℝ)⁻¹ * (A / c) * (k * (9 ^ m : ℝ) ^ (1 / p)) ≤ 2⁻¹ := by
    calc _ ≤ (9 ^ m : ℝ)⁻¹ * N ^ 2 * (k * (9 ^ m : ℝ) ^ (1 / p)) := by gcongr
      _ = k * (3 : ℝ) ^ (-(δ * m)) := by
          rw [r9, hN, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
            ← Real.rpow_add (by norm_num), mul_left_comm, ← Real.rpow_add (by norm_num)]
          congr 2; rw [hδ]; push_cast; ring
      _ ≤ _ := hm
  calc _ ≤ (B * (k * (ENNReal.ofReal ((9 ^ m : ℝ) ^ (1 / p)) * b)) +
        B * (ENNReal.ofReal (9 ^ m) * ENNReal.ofReal K)) / ENNReal.ofReal c := by gcongr
    _ = ENNReal.ofReal ((9 ^ m : ℝ)⁻¹ * (A / c) * (k * (9 ^ m : ℝ) ^ (1 / p))) * b +
        ENNReal.ofReal (A / c * K) := by
        have e1 : (ENNReal.ofReal c)⁻¹ = ENNReal.ofReal c⁻¹ := (ENNReal.ofReal_inv_of_pos c0).symm
        have e2 : (k : ℝ≥0∞) = ENNReal.ofReal k := (ENNReal.ofReal_natCast k).symm
        rw [ENNReal.div_eq_inv_mul, e1, e2, hB, mul_add]
        congr 1
        · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp
        · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
    _ ≤ ENNReal.ofReal 2⁻¹ * b + ENNReal.ofReal (N ^ 2 * K) := by gcongr
    _ = _ := by
        congr 2
        rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num

/-- **Proposition 3.1**, §5.2. -/
theorem Moments.proof_of (hR : MomentRecursion.Stmt) (hU : StreamExists.Stmt)
    (hF : CoarseInvForm.Stmt) (hC : InverseContinuous.Stmt) (hL : InverseLaw.Stmt)
    (hM : MeanInvMonotone.Stmt) : Moments.Stmt := by
  intro φ μ _ hφ hμ γ hγ q hq
  have g1 : 0 < 1 - γ := by linarith [hγ.2]
  set p := max q (1 / (1 - γ) + 1) with hp
  have hp1 : 1 / (1 - γ) < p := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have p0 : 0 < p := hq.trans_le (le_max_left _ _)
  obtain ⟨m, hm, C, C0, hR⟩ := hR φ μ hφ hμ γ hγ p hp1
  -- the number `c(1)` depends on the parameters only
  obtain ⟨⟨Ω₀, i₀, P₀, ψ₀, hP₀, hψ₀⟩, huniq⟩ := hU φ μ hφ hμ γ hγ
  have mψ₀ : Measurable ψ₀ := by obtain ⟨W, -, h⟩ := hψ₀; exact h.measurable
  set c₁ := meanInv P₀ (fun ω => ψ₀ ω) 1 with hc₁
  have c10 : 0 < c₁ := (hM Ω₀ P₀ ψ₀ mψ₀ 1 one_pos).1
  set D := 2 * C + c₁⁻¹ with hD
  have D0 : 0 < D := by positivity
  refine ⟨D, D0, fun Ω _ P _ ψ hψ => ?_⟩
  have mψ : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have hc1 : meanInv P (fun ω => ψ ω) 1 = c₁ := by
    rw [hc₁, meanInv, meanInv]
    congr 1
    exact integral_eq_of_map_eq mψ.aemeasurable mψ₀.aemeasurable (huniq Ω Ω₀ P P₀ ψ ψ₀ hψ hψ₀)
      (hC 0 1 1 one_pos one_pos).matrix_trace.measurable
  have cpos : ∀ y, 0 < y → 0 < meanInv P (fun ω => ψ ω) y := fun y hy => (hM Ω P ψ mψ y hy).1
  let a : ℝ → ℝ≥0∞ := fun y =>
    eLpNorm (fun ω => coarseNorm (openSquare 0 1) y (ψ ω)) (ENNReal.ofReal p) P /
      ENNReal.ofReal (meanInv P (fun ω => ψ ω) y)
  have start : ∀ y, 1 ≤ y → a y ≤ ENNReal.ofReal D := by
    intro y hy
    have y0 : 0 < y := by linarith
    have h1 : eLpNorm (fun ω => coarseNorm (openSquare 0 1) y (ψ ω)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal y⁻¹ := by
      have := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) (μ := P)
        (measurable_coarseNorm hC mψ 0 one_pos y0).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (coarseNorm_nonneg _ _ _)]
          exact (CoarseNormBounds.proof_of hF 0 1 y one_pos y0 (ψ ω)
            (ψ ω).continuous.continuousOn).2.1)
      simpa using this
    have h2 := ((hM Ω P ψ mψ 1 one_pos).2.2 y hy).2
    rw [mul_one, one_mul, hc1] at h2
    calc a y ≤ ENNReal.ofReal y⁻¹ / ENNReal.ofReal (meanInv P (fun ω => ψ ω) y) := by
          simp only [a]; gcongr
      _ = ENNReal.ofReal (y * meanInv P (fun ω => ψ ω) y)⁻¹ := by
          rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (cpos y y0),
            ← ENNReal.ofReal_mul (inv_nonneg.2 (cpos y y0).le), mul_inv, mul_comm]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          ((inv_anti₀ c10 h2).trans (by rw [hD]; linarith))
  set N : ℝ := (3 : ℝ) ^ (γ * m) with hN
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have N1 : 1 < N := Real.one_lt_rpow (by norm_num) (mul_pos hγ.1 m0)
  have iter : ∀ (i : ℕ) (y : ℝ), 0 < y → 1 ≤ N ^ i * y → a y ≤ ENNReal.ofReal D := by
    intro i
    induction i with
    | zero => intro y _ h; exact start y (by simpa using h)
    | succ i ih =>
      intro y hy h
      have h1 := ih (N * y) (by positivity) (by rw [pow_succ] at h; linarith)
      refine (hR Ω P ψ hψ y hy).trans ?_
      calc _ ≤ 2⁻¹ * ENNReal.ofReal D + ENNReal.ofReal C := by gcongr
        _ = ENNReal.ofReal (2⁻¹ * D + C) := by
            rw [ENNReal.ofReal_add (by positivity) C0.le, ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_inv_of_pos two_pos]; norm_num
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            have : 0 < c₁⁻¹ := by positivity
            rw [hD]; linarith)
  have bound : ∀ y, 0 < y → a y ≤ ENNReal.ofReal D := by
    intro y hy
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt y⁻¹ N1
    exact iter i y hy (by rw [← inv_mul_cancel₀ hy.ne']; gcongr)
  have unit : ∀ ν : ℝ, 0 < ν →
      eLpNorm (fun ω => coarseNorm (openSquare 0 1) ν (ψ ω)) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (D * meanInv P (fun ω => ψ ω) ν) := by
    intro ν hν
    refine (eLpNorm_le_eLpNorm_of_exponent_le
      (show ENNReal.ofReal q ≤ ENNReal.ofReal p from
        ENNReal.ofReal_le_ofReal (le_max_left _ _))).trans ?_
    have h1 := bound ν hν
    simp only [a] at h1
    rw [ENNReal.div_le_iff (by simpa using cpos ν hν) ENNReal.ofReal_ne_top] at h1
    rwa [ENNReal.ofReal_mul D0.le]
  refine ⟨unit, fun ν hν z l hl _ => ?_⟩
  have l0 : 0 < l := by obtain ⟨n, rfl⟩ := hl; positivity
  rw [eLpNorm_coarseNorm hL hC hφ hμ hγ hψ z hl hν]
  refine (mul_le_mul_right (unit _ (by positivity)) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Lemma 5.4. -/
theorem OneConstant.proof_of (hP : Moments.Stmt) (hC : InverseContinuous.Stmt)
    (hM : MeanInvMonotone.Stmt) : OneConstant.Stmt := by
  intro φ μ _ hφ hμ γ hγ ε q hε hq
  set p := max q (3 / ε) with hp
  have hqp : q ≤ p := le_max_left _ _
  have p0 : 0 < p := hq.trans_le hqp
  have hpε : 3 ≤ p * ε := by
    have := le_max_right q (3 / ε)
    rwa [← hp, div_le_iff₀ hε] at this
  obtain ⟨C, C0, hP⟩ := hP φ μ hφ hμ γ hγ p p0
  set D : ℝ := C ^ p * (1 - 3⁻¹)⁻¹ with hD
  have D0 : 0 < D := mul_pos (by positivity) (by norm_num)
  refine ⟨D ^ (q / p), by positivity, fun Ω _ P _ ψ hψ z ν hν => ?_⟩
  have mψ : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  let c : ℕ → ℝ := fun j => meanInv P (fun ω => ψ ω) (ν * (3 : ℝ) ^ (γ * j))
  have c0 : ∀ j, 0 < c j := fun j => (hM Ω P ψ mψ _ (by positivity)).1
  let Y : (j : ℕ) → (Fin 2 → Fin (3 ^ j)) → Ω → ℝ≥0∞ := fun j k ω =>
    ENNReal.ofReal (coarseNorm (cell z 1 j k) ν (ψ ω) / ((3 : ℝ) ^ ((γ + ε) * j) * c j))
  have mN : ∀ j k, Measurable fun ω => coarseNorm (cell z 1 j k) ν (ψ ω) := fun j k =>
    measurable_coarseNorm hC mψ _ (side_pos one_pos j) hν
  have mY : ∀ j k, Measurable (Y j k) := fun j k => ((mN j k).div_const _).ennreal_ofReal
  have one : ∀ j k, ∫⁻ ω, Y j k ω ^ p ∂P ≤ ENNReal.ofReal (C ^ p * (27⁻¹ : ℝ) ^ j) := by
    intro j k
    have h1 := (hP Ω P ψ hψ).2 ν hν (subCentre z 1 (3 ^ j) k) _ (isTriadic_side j)
      (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    rw [side_rpow] at h1
    set E : ℝ := (3 : ℝ) ^ ((γ + ε) * j) * c j with hE
    have E0 : 0 < E := mul_pos (by positivity) (c0 j)
    have h2 : (∫⁻ ω, Y j k ω ^ p ∂P) ^ (1 / p) ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(ε * j))) := by
      rw [← eLpNorm_eq p0 ((mN j k).div_const E) fun ω =>
        div_nonneg (coarseNorm_nonneg _ _ _) E0.le]
      have h4 := eLpNorm_const_smul E⁻¹ (fun ω => coarseNorm (cell z 1 j k) ν (ψ ω))
        (ENNReal.ofReal p) P
      have h5 : (fun ω => coarseNorm (cell z 1 j k) ν (ψ ω) / E) =
          E⁻¹ • fun ω => coarseNorm (cell z 1 j k) ν (ψ ω) := by
        ext ω; rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [h5, h4, Real.enorm_of_nonneg (by positivity)]
      refine (mul_le_mul_right h1 _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have e1 : (3 : ℝ) ^ ((γ + ε) * j) = (3 : ℝ) ^ (γ * j) * (3 : ℝ) ^ (ε * j) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have := (c0 j).ne'
      rw [hE, e1, Real.rpow_neg (by norm_num)]
      change (_ * c j)⁻¹ * (C * _ * c j) = _
      field_simp
    have h3 := ENNReal.rpow_le_rpow h2 p0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (by positivity)] at h3
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow C0.le (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e2 : (27⁻¹ : ℝ) ^ j = (3 : ℝ) ^ (-(3 * j : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast, inv_pow]
      norm_num
    rw [← Real.rpow_mul (by norm_num), e2]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (0 : ℝ) ≤ j := by positivity
    nlinarith
  have mS : Measurable fun ω => ⨆ (j : ℕ) (k : Fin 2 → Fin (3 ^ j)), Y j k ω :=
    .iSup fun j => .iSup fun k => mY j k
  have big : ∫⁻ ω, (⨆ (j : ℕ) (k : Fin 2 → Fin (3 ^ j)), Y j k ω) ^ p ∂P ≤ ENNReal.ofReal D := by
    calc _ ≤ ∫⁻ ω, ∑' j, ∑ k, Y j k ω ^ p ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.le_rpow_inv_iff p0]
          refine iSup_le fun j => ?_
          rw [ENNReal.le_rpow_inv_iff p0]
          exact (iSup_rpow_le_sum _ p).trans (ENNReal.le_tsum (f := fun j => ∑ k, Y j k ω ^ p) j)
      _ = ∑' j, ∑ k, ∫⁻ ω, Y j k ω ^ p ∂P := by
          rw [lintegral_tsum fun j => (Finset.measurable_sum _ fun k _ =>
            (mY j k).pow_const p).aemeasurable]
          exact tsum_congr fun j => lintegral_finsetSum _ fun k _ => (mY j k).pow_const p
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (C ^ p * (3⁻¹ : ℝ) ^ j) := by
          refine ENNReal.tsum_le_tsum fun j => (Finset.sum_le_sum fun k _ => one j k).trans ?_
          rw [Finset.sum_const, Finset.card_univ, card_index, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have : (27⁻¹ : ℝ) ^ j = 9⁻¹ ^ j * 3⁻¹ ^ j := by rw [← mul_pow]; norm_num
          push_cast
          rw [this, inv_pow 9]; field_simp
      _ = _ := by
          have h1 := (hasSum_geometric_of_lt_one (r := (3⁻¹ : ℝ)) (by norm_num) (by norm_num)
            ).mul_left (C ^ p)
          rw [hD, ← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h1.summable]
  have last := lintegral_rpow_le_of_le hqp hq mS.aemeasurable (P := P)
  refine last.trans ((ENNReal.rpow_le_rpow big (by positivity)).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_rpow_of_pos D0]

end PlanarASD
