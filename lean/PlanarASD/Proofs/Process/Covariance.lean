module

public import PlanarASD.Statements.Background.Process.Covariance
import PlanarASD.Proofs.PDE.Spaces.Test
import PlanarASD.Proofs.Process.AffineSolution
import PlanarASD.Proofs.Process.ExitTimes
import PlanarASD.Proofs.Process.PathSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Scaling and translation of the diffusion, and Tonelli on the path space

Proofs of `DiffusionScale.Stmt`, `DiffusionTranslate.Stmt` (Proposition 12.4) and
`OccupationSwap.Stmt`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

namespace PlanarASD

namespace Process

/-- The Markov property passes to the image of the laws under a map of paths that respects the
past and intertwines the shifts. -/
private theorem markov_image {P : Kernel Plane Path}
    (hmarkov : ∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
      MeasurableSet B → P x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, P (ω s) B ∂(P x))
    {Q : Kernel Plane Path} {Φ : Path → Path} (hΦ : Measurable Φ) {e : Plane → Plane}
    (hQ : ∀ x, Q x = (P (e x)).map Φ) {k : ℝ≥0 → ℝ≥0}
    (hpast : ∀ s, Measurable[pathFiltration (k s), pathFiltration s] Φ)
    (hshift : ∀ s ω, shift s (Φ ω) = Φ (shift (k s) ω))
    (he : ∀ (s : ℝ≥0) (ω : Path), e (Φ ω s) = ω (k s))
    (x : Plane) (s : ℝ≥0) (A B : Set Path) (hA : MeasurableSet[pathFiltration s] A)
    (hB : MeasurableSet B) : Q x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, Q (ω s) B ∂(Q x) := by
  have hAm : MeasurableSet A := pathFiltration.le s _ hA
  have hBm : MeasurableSet (shift s ⁻¹' B) := measurable_shift s hB
  have hQm : Measurable fun ω : Path => Q (ω s) B :=
    (Q.measurable_coe hB).comp (ContinuousMap.measurable_eval s)
  rw [hQ x, Measure.map_apply hΦ (hAm.inter hBm), setLIntegral_map hAm hQm hΦ]
  have hset : Φ ⁻¹' (A ∩ shift s ⁻¹' B) = Φ ⁻¹' A ∩ shift (k s) ⁻¹' (Φ ⁻¹' B) := by
    ext ω
    simp only [preimage_inter, mem_inter_iff, mem_preimage, hshift]
  rw [hset, hmarkov (e x) (k s) _ _ (hpast s hA) (hΦ hB)]
  refine lintegral_congr fun ω => ?_
  rw [hQ, he, Measure.map_apply hΦ hB]

private theorem measurable_scalePath_past (R : ℝ) (c s : ℝ≥0) :
    Measurable[pathFiltration (c * s), pathFiltration s] (scalePath R c) := by
  rw [← generateFrom_cylinders s]
  refine @measurable_generateFrom _ _ (pathFiltration (c * s)) _ _ fun D hD => ?_
  obtain ⟨I, E, hI, hE, rfl⟩ := hD
  have h1 : Measurable[pathFiltration (c * s)] fun (ω : Path) (t : I) => scalePath R c ω t :=
    @Measurable.of_eval _ _ _ (pathFiltration (c * s)) _ _ fun t =>
      (measurable_eval_pathFiltration (mul_le_mul_right (hI _ t.2) c)).const_smul R⁻¹
  exact h1 hE

private theorem measurable_translatePath_past (a : Plane) (s : ℝ≥0) :
    Measurable[pathFiltration s, pathFiltration s] (translatePath a) := by
  nth_rw 2 [← generateFrom_cylinders s]
  refine @measurable_generateFrom _ _ (pathFiltration s) _ _ fun D hD => ?_
  obtain ⟨I, E, hI, hE, rfl⟩ := hD
  have h1 : Measurable[pathFiltration s] fun (ω : Path) (t : I) => translatePath a ω t :=
    @Measurable.of_eval _ _ _ (pathFiltration s) _ _ fun t =>
      (measurable_eval_pathFiltration (hI _ t.2)).sub_const a
  exact h1 hE

/-- The killed expectation of an image law is a killed expectation of the original law. -/
private theorem killedExpect_image {P Q : Kernel Plane Path} {Φ : Path → Path}
    (hΦ : Measurable Φ) {x y : Plane} (hQ : Q x = (P y).map Φ) {U V : Set Plane}
    (hV : IsOpen V) {t τ : ℝ≥0} (hstays : Φ ⁻¹' stays V t = stays U τ) {f g : Plane → ℝ}
    (hf : Measurable f) (hfg : ∀ ω : Path, f (Φ ω t) = g (ω τ)) :
    killedExpect Q V t f x = killedExpect P U τ g y := by
  have hst : MeasurableSet (stays V t) := measurableSet_stays hV t
  unfold killedExpect
  have h := setIntegral_map (μ := P y) (f := fun η : Path => f (η t)) hst
    (hf.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable hΦ.aemeasurable
  rw [hQ, h, hstays]
  simp only [hfg]

end Process

open Process

/-- **Scaling** (Proposition 12.4). -/
theorem DiffusionScale.proof : DiffusionScale.Stmt := by
  intro ν R c ψ P _ hψ hP hR hc
  have := hP.isMarkovKernel
  have hRm : Measurable fun x : Plane => R • x := measurable_const_smul R
  have hΦ : Measurable (scalePath R c) := measurable_scalePath R c
  have hQ : ∀ x, scaleLaw P R c x = (P (R • x)).map (scalePath R c) := by
    intro x
    rw [scaleLaw, Kernel.map_apply _ hΦ, Kernel.comap_apply]
  have hcR : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · have : IsMarkovKernel (P.comap (fun x : Plane => R • x) hRm) := inferInstance
    exact Kernel.IsMarkovKernel.map _ hΦ
  · have h0 : MeasurableSet {ω : Path | ω 0 = x} :=
      ContinuousMap.measurable_eval 0 (measurableSet_singleton x)
    rw [hQ, ae_map_iff hΦ.aemeasurable h0]
    filter_upwards [hP.start (R • x)] with ω hω
    change R⁻¹ • ω (c * 0) = x
    rw [mul_zero, hω, inv_smul_smul₀ hR.ne']
  · refine markov_image hP.markov hΦ (e := fun x => R • x) hQ (k := fun s => c * s)
      (measurable_scalePath_past R c) (fun s ω => ?_) fun s ω => ?_
    · ext t : 1
      change R⁻¹ • ω (c * (s + t)) = R⁻¹ • ω (c * s + c * t)
      rw [mul_add]
    · change R • R⁻¹ • ω (c * s) = ω (c * s)
      rw [smul_inv_smul₀ hR.ne']
  · intro z l hl lam hlam f hf hb
    set g : Plane → ℝ := fun y => f (R⁻¹ • y) with hg
    have hgm : Measurable g := hf.comp (measurable_const_smul R⁻¹)
    have hgb : ∃ C, ∀ x, |g x| ≤ C := hb.imp fun C h x => h _
    have hmem : ∀ y : Plane, R⁻¹ • y ∈ openSquare z l ↔ y ∈ openSquare (R • z) (R * l) := by
      intro y
      refine forall_congr' fun i => ?_
      have h1 : (R⁻¹ • y) i - z i = R⁻¹ * (y i - (R • z) i) := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp
      rw [h1, abs_mul, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, mul_div_assoc]
    have hres : ∀ x, killedResolvent (scaleLaw P R c) (openSquare z l) lam f x =
        (c : ℝ)⁻¹ * killedResolvent P (openSquare (R • z) (R * l)) (lam / c) g (R • x) := by
      intro x
      set G : ℝ → ℝ := fun u => Real.exp (-(lam / c) * u) *
        killedExpect P (openSquare (R • z) (R * l)) u.toNNReal g (R • x) with hG
      have h1 : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-lam * t) *
          killedExpect (scaleLaw P R c) (openSquare z l) t.toNNReal f x = G (c * t) := by
        intro t _
        have h2 : (c * t : ℝ).toNNReal = c * t.toNNReal := by
          rw [Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]
        have h3 : -(lam / c) * (c * t) = -lam * t := by field_simp
        simp only [hG, h2, h3]
        congr 1
        refine killedExpect_image hΦ (hQ x) (Spaces.isOpen_openSquare z l) ?_ hf fun ω => rfl
        ext ω
        refine ⟨fun h s hs => ?_, fun h s hs => ?_⟩
        · have h4 : s / c ≤ t.toNNReal := by
            rw [div_le_iff₀ hc, mul_comm]
            exact hs
          have h5 : R⁻¹ • ω (c * (s / c)) ∈ openSquare z l := h (s / c) h4
          rw [mul_div_cancel₀ s hc.ne'] at h5
          exact (hmem _).1 h5
        · exact (hmem _).2 (h (c * s) (mul_le_mul_right hs c))
      unfold killedResolvent
      rw [setIntegral_congr_fun measurableSet_Ioi h1,
        integral_comp_mul_left_Ioi G 0 (NNReal.coe_pos.2 hc), mul_zero, smul_eq_mul]
    obtain ⟨hcont, hsol⟩ := hP.generator (R • z) (R * l) (mul_pos hR hl) (lam / c)
      (div_pos hlam (NNReal.coe_pos.2 hc)) g hgm hgb
    have hfun := funext hres
    refine ⟨?_, ?_⟩
    · rw [hfun]
      refine continuousOn_const.mul (hcont.comp (continuous_const_smul R).continuousOn
        fun x hx => (hmem _).1 ?_)
      rwa [inv_smul_smul₀ hR.ne']
    · have h := isDirichletSolution_affine hψ hsol 0 hR.ne' hcR 0
      have hset : (fun y : Plane => 0 + R • y) ⁻¹' openSquare (R • z) (R * l) =
          openSquare z l := by
        ext y
        rw [mem_preimage, zero_add, ← hmem, inv_smul_smul₀ hR.ne']
      have hgf : (fun y : Plane => g (0 + R • y)) = f := by
        funext y
        rw [hg]
        simp only [zero_add, inv_smul_smul₀ hR.ne']
      rw [hset, hgf, mul_div_cancel₀ lam hcR] at h
      rw [hfun]
      simpa only [zero_add, sub_zero] using h

/-- **Translation** ((12.12), proof of Proposition 12.4). -/
theorem DiffusionTranslate.proof : DiffusionTranslate.Stmt := by
  intro ν b a ψ P _ hψ hP
  have := hP.isMarkovKernel
  have ham : Measurable fun x : Plane => a + x := measurable_const_add a
  have hΦ : Measurable (translatePath a) := measurable_translatePath a
  have hQ : ∀ x, translateLaw P a x = (P (a + x)).map (translatePath a) := by
    intro x
    rw [translateLaw, Kernel.map_apply _ hΦ, Kernel.comap_apply]
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · have : IsMarkovKernel (P.comap (fun x : Plane => a + x) ham) := inferInstance
    exact Kernel.IsMarkovKernel.map _ hΦ
  · have h0 : MeasurableSet {ω : Path | ω 0 = x} :=
      ContinuousMap.measurable_eval 0 (measurableSet_singleton x)
    rw [hQ, ae_map_iff hΦ.aemeasurable h0]
    filter_upwards [hP.start (a + x)] with ω hω
    change ω 0 - a = x
    rw [hω, add_sub_cancel_left]
  · refine markov_image hP.markov hΦ (e := fun x => a + x) hQ (k := id)
      (measurable_translatePath_past a) (fun s ω => ?_) fun s ω => ?_
    · rfl
    · exact add_sub_cancel a (ω s)
  · intro z l hl lam hlam f hf hb
    set g : Plane → ℝ := fun y => f (y - a) with hg
    have hgm : Measurable g := hf.comp (measurable_id.sub_const a)
    have hgb : ∃ C, ∀ x, |g x| ≤ C := hb.imp fun C h x => h _
    have hmem : ∀ y : Plane, y - a ∈ openSquare z l ↔ y ∈ openSquare (a + z) l := by
      intro y
      refine forall_congr' fun i => ?_
      have h1 : (y - a) i - z i = y i - (a + z) i := by
        simp only [PiLp.sub_apply, PiLp.add_apply]
        ring
      rw [h1]
    have hres : ∀ x, killedResolvent (translateLaw P a) (openSquare z l) lam f x =
        killedResolvent P (openSquare (a + z) l) lam g (a + x) := by
      intro x
      unfold killedResolvent
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      refine congrArg (Real.exp (-lam * t) * ·) ?_
      refine killedExpect_image hΦ (hQ x) (Spaces.isOpen_openSquare z l) ?_ hf fun ω => rfl
      ext ω
      exact forall₂_congr fun s _ => hmem _
    obtain ⟨hcont, hsol⟩ := hP.generator (a + z) l hl lam hlam g hgm hgb
    have hfun := funext hres
    refine ⟨?_, ?_⟩
    · rw [hfun]
      refine hcont.comp (continuous_const_add a).continuousOn fun x hx => (hmem _).1 ?_
      rwa [add_sub_cancel_left]
    · have h := isDirichletSolution_affine hψ hsol a one_ne_zero one_ne_zero b
      have hset : (fun y : Plane => a + (1 : ℝ) • y) ⁻¹' openSquare (a + z) l =
          openSquare z l := by
        ext y
        rw [mem_preimage, one_smul, ← hmem, add_sub_cancel_left]
      have hgf : (fun y : Plane => g (a + (1 : ℝ) • y)) = f := by
        funext y
        rw [hg]
        simp only [one_smul, add_sub_cancel_left]
      rw [hset, hgf] at h
      rw [hfun]
      simpa only [one_smul, one_pow, div_one, one_mul, inv_one] using h

/-- Tonelli's theorem on the path space. -/
theorem OccupationSwap.proof : OccupationSwap.Stmt := by
  intro P hP x θ _ F hF
  have := hP
  have hev : Measurable fun q : ℝ≥0 × Path => q.2 q.1 := by
    have h : Continuous fun q : ℝ≥0 × Path => q.2 q.1 := by fun_prop
    exact h.measurable
  have hm : Measurable fun q : ℝ≥0 × Path => F (q.1, q.2 q.1) :=
    hF.comp (measurable_fst.prodMk hev)
  refine ⟨hm, lintegral_lintegral_swap ?_⟩
  exact (hm.comp measurable_swap).aemeasurable

end PlanarASD
