module

public import PlanarASD.Statements.Borderline.Depth
import PlanarASD.Defs.SobolevNorm
import PlanarASD.Proofs.Borderline.AssemblyLoss
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Field.Shells.SobolevTools
import PlanarASD.Proofs.Gauss.Decay.Sobolev
import PlanarASD.Proofs.Gauss.Shift.Duality

/-! # The change of the law

Proof of `LawChange` (Lemma 11.5, §11.4). The density of a shifted normal variable has the
second moment `e^{a²}`, and it is bounded by `e^{a²/2}` on the half line on which the sign of the
shift is opposite to that of the variable. -/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal FourierTransform

namespace PlanarASD

namespace BCells

/-! ## The normal law -/

/-- The density of `N(a, 1)` with respect to `N(0, 1)`. -/
@[expose] noncomputable def shiftDensity (a y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a * y - a ^ 2 / 2))

theorem measurable_shiftDensity (a : ℝ) : Measurable (shiftDensity a) := by
  unfold shiftDensity; fun_prop

theorem lintegral_gauss_shift (a : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g (y + a) ∂gaussianReal 0 1 = ∫⁻ y, shiftDensity a y * g y ∂gaussianReal 0 1 := by
  have h1 : ∀ {f : ℝ → ℝ≥0∞}, Measurable f →
      ∫⁻ y, f y ∂gaussianReal 0 1 = ∫⁻ y, gaussianPDF 0 1 y * f y := fun hf => by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf
  have hga : Measurable fun y => g (y + a) := hg.comp (measurable_id.add_const a)
  have hgb : Measurable fun y => shiftDensity a y * g y := (measurable_shiftDensity a).mul hg
  rw [h1 hga, h1 hgb,
    ← lintegral_sub_right_eq_self (fun y => gaussianPDF 0 1 y * g (y + a)) a]
  refine lintegral_congr fun y => ?_
  rw [sub_add_cancel, ← mul_assoc]
  congr 1
  rw [gaussianPDF, gaussianPDF, shiftDensity, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal_def]
  congr 1
  simp only
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

theorem lintegral_shiftDensity_sq (a : ℝ) :
    ∫⁻ y, shiftDensity a y ^ 2 ∂gaussianReal 0 1 = ENNReal.ofReal (Real.exp (a ^ 2)) := by
  have h1 : ∀ y, shiftDensity a y ^ 2 =
      ENNReal.ofReal (Real.exp (a ^ 2)) * (shiftDensity (2 * a) y * 1) := fun y => by
    rw [shiftDensity, shiftDensity, mul_one, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast; ring
  simp_rw [h1]
  rw [lintegral_const_mul _ ((measurable_shiftDensity _).mul_const _),
    ← lintegral_gauss_shift (2 * a) (g := fun _ => 1) measurable_const]
  simp

/-- The bounded density on a half line, (11.18), for either sign. -/
theorem lintegral_half_le {a : ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hSa : ∀ y ∈ S, a * y ≤ 0)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in S, g (y + a) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 2)) * ∫⁻ y, g y ∂gaussianReal 0 1 := by
  let T : Set ℝ := {y | y - a ∈ S}
  have hT : MeasurableSet T := hS.preimage (measurable_id.sub_const a)
  have h1 : ∫⁻ y in S, g (y + a) ∂gaussianReal 0 1 =
      ∫⁻ y, T.indicator g (y + a) ∂gaussianReal 0 1 := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem (show y + a ∈ T by simpa [T] using hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show y + a ∉ T by simpa [T] using hy)]
  rw [h1, lintegral_gauss_shift a (hg.indicator hT), ← lintegral_const_mul _ hg]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
    have := hSa _ hy
    nlinarith
  · rw [indicator_of_notMem hy, mul_zero]; exact bot_le

/-! ## The norm of the added function -/

private theorem homSobolevSq_const_mul (s a : ℝ) (F : Plane → ℝ) :
    homSobolevSq s (fun x => a * F x) = ENNReal.ofReal (a ^ 2) * homSobolevSq s F := by
  have h : ∀ ξ, 𝓕 (fun x => ((a * F x : ℝ) : ℂ)) ξ = (a : ℂ) * 𝓕 (fun x => (F x : ℂ)) ξ := by
    intro ξ
    simp only [Real.fourier_eq]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    push_cast
    ring
  unfold homSobolevSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [h, enorm_mul, mul_pow]
  have : ‖(a : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [this]
  ring

/-- A factor `a` for which `a χ` has a norm of at most one. -/
private theorem exists_factor {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {χ : Plane → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    ∃ a : ℝ, 0 < a ∧ homSobolevSq (1 + γ) (fun x => a * χ x) ≤ 1 := by
  have h1 : homSobolevSq (1 + γ) χ ≠ ∞ := ne_top_of_le_ne_top (Shift.sobolevSq_ne_top le_rfl hχ hc)
    (Decay.homSobolevSq_le_sobolevSq_two hγ.1.le hγ.2.le χ)
  set B := (homSobolevSq (1 + γ) χ).toReal with hB
  have B0 : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨(B + 1)⁻¹, by positivity, ?_⟩
  rw [homSobolevSq_const_mul, ← ENNReal.ofReal_toReal h1, ← hB,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
  nlinarith

end BCells

open BCells

/-- **Lemma 11.5**, §11.4. -/
theorem LawChange.proof : LawChange.Stmt := by
  intro φ μ _ hφ hμ γ hγ χ N b hχ K hK
  have hc : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (5 / 2)) fun x hx => ?_
    refine hχ.eq_zero x fun h => hx ?_
    simpa using h.2
  obtain ⟨a, a0, ha⟩ := exists_factor hγ hχ.contDiff hc
  obtain ⟨CS, hCS⟩ := SobolevTools.proof
  set b₀ : ℝ := min γ (1 - γ) with hb₀
  have hb₀0 : 0 < b₀ := lt_min hγ.1 (sub_pos.2 hγ.2)
  have hγb : γ ∈ Icc b₀ (1 - b₀) :=
    ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨c, c0, hcoord⟩ := IndependentCoordinates.proof φ μ hφ hμ b₀ hb₀0
  have K0 : 0 < K := by linarith
  set θ := c * (a / K) with hθ
  have θ0 : 0 < θ := by positivity
  refine ⟨θ, Real.exp (2 / θ ^ 2), θ0, Real.exp_pos _, fun j k => ?_⟩
  intro H
  have hl := depthLen_pos j
  -- the normalized function
  have haχ : ContDiff ℝ (⊤ : ℕ∞) fun x => a * χ x := contDiff_const.mul hχ.contDiff
  have hF : ∀ x, ((a / K) • H) x =
      depthLen j ^ γ * (a * χ ((depthLen j)⁻¹ • (x - ringCentre j k))) := fun x => by
    rw [ContinuousMap.smul_apply, smul_eq_mul, ringBump_apply]
    field_simp
  have hFeq : ⇑((a / K) • H) = fun x =>
      depthLen j ^ γ * (a * χ ((depthLen j)⁻¹ • (x - ringCentre j k))) := funext hF
  have hFs : ContDiff ℝ (⊤ : ℕ∞) ⇑((a / K) • H) := by
    rw [hFeq]
    exact contDiff_const.mul (haχ.comp ((contDiff_id.sub contDiff_const).const_smul _))
  have hFc : HasCompactSupport ⇑((a / K) • H) := by
    refine HasCompactSupport.intro
      (isCompact_closedBall (ringCentre j k) (5 / 2 * depthLen j)) fun x hx => ?_
    rw [ContinuousMap.smul_apply, ringBump_eq_zero hχ, smul_zero]
    simpa [dist_eq_norm] using hx
  have hFn : homSobolevSq (1 + γ) ⇑((a / K) • H) ≤ 1 := by
    rw [hFeq, (hCS _ haχ hc.mul_left).1 γ (depthLen j) (ringCentre j k) hl]
    exact ha
  obtain ⟨ρ, hρ, -, hlaw⟩ := hcoord γ hγb 1 1 (fun _ => (a / K) • H) le_rfl (fun _ => hFs)
    (fun _ => hFc) (fun _ => hFn) fun z => (Set.ncard_le_ncard (subset_univ _) finite_univ).trans
      (by simp)
  refine ⟨ρ, hρ, ?_⟩
  intro Ω _ P _ ψ hψ
  have ψm : Measurable ψ := by
    obtain ⟨W, -, h⟩ := hψ
    exact h.measurable
  set S : C(Plane, ℝ) × ℝ → C(Plane, ℝ) := fun q => q.1 + (θ * q.2) • (H - .const _ (H 0)) with hS
  have hSm : Measurable S := by
    have : Continuous S := by rw [hS]; fun_prop
    exact this.measurable
  have hPψ : P.map ψ = (ρ.prod (gaussianReal 0 1)).map S := by
    rw [hlaw Ω P ψ hψ]
    have hu := measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)
    have h2 := (MeasurePreserving.id ρ).prod hu
    rw [← h2.map_eq, Measure.map_map hSm h2.measurable]
    congr 1
    funext ⟨f, y⟩
    simp only [hS, Function.comp_apply, Prod.map_apply, id_eq, Finset.univ_unique,
      Finset.sum_singleton, Nat.cast_one, Real.sqrt_one, div_one]
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, smul_eq_mul, MeasurableEquiv.funUnique_apply, hθ,
          Fin.default_eq_zero]
    ring
  refine ⟨hPψ, fun Φ hΦ hinv => ?_⟩
  -- the function of `ψ'` and `Y`
  let G : C(Plane, ℝ) → ℝ → ℝ≥0∞ := fun f y => Φ (f + (θ * y) • H)
  have hGm : Measurable fun q : C(Plane, ℝ) × ℝ => G q.1 q.2 := by
    have : Continuous fun q : C(Plane, ℝ) × ℝ => q.1 + (θ * q.2) • H := by fun_prop
    exact hΦ.comp this.measurable
  have hGs : ∀ r : ℝ, Measurable fun q : C(Plane, ℝ) × ℝ => G q.1 (q.2 + r) := fun r => by
    have : Continuous fun q : C(Plane, ℝ) × ℝ => (q.1, q.2 + r) := by fun_prop
    exact hGm.comp this.measurable
  have hE : ∀ F : C(Plane, ℝ) → ℝ≥0∞, Measurable F →
      ∫⁻ ω, F (ψ ω) ∂P = ∫⁻ q, F (S q) ∂(ρ.prod (gaussianReal 0 1)) := fun F hF' => by
    rw [← lintegral_map hF' ψm, hPψ, lintegral_map hF' hSm]
  have hshift : ∀ (t : ℝ) (q : C(Plane, ℝ) × ℝ), Φ (S q + t • H) = G q.1 (q.2 + t / θ) := by
    intro t q
    rw [← hinv (S q + t • H) (θ * q.2 * H 0)]
    simp only [G, hS]
    congr 1
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, smul_eq_mul]
    field_simp; ring
  have hS0 : ∀ q, Φ (S q) = G q.1 q.2 := fun q => by
    have := hshift 0 q
    rwa [zero_smul, add_zero, zero_div, add_zero] at this
  have hsq : ∀ t : ℝ, |t| ≤ 2 → (t / θ) ^ 2 / 2 ≤ 2 / θ ^ 2 := fun t ht => by
    have h1 := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg θ, sq_pos_of_pos θ0]
  constructor
  · intro t ht
    set a' := t / θ with ha'
    have m1 : Measurable fun q : C(Plane, ℝ) × ℝ => shiftDensity a' q.2 :=
      (measurable_shiftDensity a').comp measurable_snd
    have m2 : Measurable fun q : C(Plane, ℝ) × ℝ => shiftDensity a' q.2 * G q.1 q.2 := m1.mul hGm
    have m3 : Measurable fun q : C(Plane, ℝ) × ℝ => shiftDensity a' q.2 ^ (2 : ℝ) :=
      m1.pow_const _
    have h1 : ∫⁻ ω, Φ (ψ ω + t • H) ∂P =
        ∫⁻ q, shiftDensity a' q.2 * G q.1 q.2 ∂(ρ.prod (gaussianReal 0 1)) := by
      rw [hE (fun f => Φ (f + t • H)) (hΦ.comp (by fun_prop : Continuous fun f : C(Plane, ℝ) =>
        f + t • H).measurable)]
      simp only [hshift]
      rw [lintegral_prod _ (hGs (t / θ)).aemeasurable,
        lintegral_prod _ m2.aemeasurable]
      exact lintegral_congr fun f => lintegral_gauss_shift a' (hGm.comp measurable_prodMk_left)
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (ρ.prod (gaussianReal 0 1))
      Real.HolderConjugate.two_two
      m1.aemeasurable hGm.aemeasurable
    have h3 : ∫⁻ q : C(Plane, ℝ) × ℝ, shiftDensity a' q.2 ^ (2 : ℝ) ∂(ρ.prod (gaussianReal 0 1)) =
        ENNReal.ofReal (Real.exp (a' ^ 2)) := by
      rw [lintegral_prod _ m3.aemeasurable]
      simp only [ENNReal.rpow_two, lintegral_shiftDensity_sq]
      simp
    have h4 : ∫⁻ q, G q.1 q.2 ^ (2 : ℝ) ∂(ρ.prod (gaussianReal 0 1)) = ∫⁻ ω, Φ (ψ ω) ^ 2 ∂P := by
      rw [hE (fun f => Φ f ^ 2) (hΦ.pow_const 2)]
      simp only [hS0, ENNReal.rpow_two]
    rw [h1]
    refine h2.trans ?_
    rw [h3, h4]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := hsq t ht
    linarith
  · intro t ht
    have key : ∀ (T : Set ℝ), MeasurableSet T → ∀ t' : ℝ, |t'| ≤ 2 → (∀ y ∈ T, t' / θ * y ≤ 0) →
        ∫⁻ q in {q | q.2 ∈ T}, Φ (q.1 + (θ * q.2 + t') • H) ∂(ρ.prod (gaussianReal 0 1)) ≤
          ENNReal.ofReal (Real.exp (2 / θ ^ 2)) * ∫⁻ ω, Φ (ψ ω) ∂P := by
      intro T hT t' ht' hneg
      have e1 : ∀ q : C(Plane, ℝ) × ℝ, Φ (q.1 + (θ * q.2 + t') • H) = G q.1 (q.2 + t' / θ) :=
        fun q => by simp only [G]; congr 3; field_simp
      have e2 : {q : C(Plane, ℝ) × ℝ | q.2 ∈ T} = univ ×ˢ T := by ext q; simp
      simp only [e1]
      rw [hE Φ hΦ, e2, ← Measure.prod_restrict, Measure.restrict_univ]
      simp only [hS0]
      rw [lintegral_prod _ (hGs (t' / θ)).aemeasurable, lintegral_prod _ hGm.aemeasurable,
        ← lintegral_const_mul _ hGm.lintegral_prod_right']
      refine lintegral_mono fun f => ?_
      refine (lintegral_half_le hT hneg (hGm.comp measurable_prodMk_left)).trans ?_
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hsq t' ht'))) _
    constructor
    · refine key (Iic 0) measurableSet_Iic t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) fun y hy => ?_
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht.1 θ0.le) hy
    · have ht2 : |-t| ≤ 2 := (abs_neg t).trans_le (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
      have h := key (Ici 0) measurableSet_Ici (-t) ht2 fun y hy => by
        rw [neg_div, neg_mul]
        exact neg_nonpos.2 (mul_nonneg (div_nonneg ht.1 θ0.le) hy)
      simp only [← sub_eq_add_neg, mem_Ici] at h
      exact h

end PlanarASD
