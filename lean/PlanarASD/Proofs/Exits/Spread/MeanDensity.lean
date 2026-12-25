module

public import PlanarASD.Statements.Exits.Spreading
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.StreamTools
import PlanarASD.Proofs.Exits.Spread.Rebase
import PlanarASD.Proofs.Main.StartingPoints

/-! # The mean density

Proof of `MeanDensity.Stmt`, (13.36), §13.6. The
Cauchy–Schwarz inequalities of the paper are replaced by `2ab ≤ a² + b²`, because the two norms have
the same mean square. -/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD.Spread

theorem isSublinear_neg {f : C(Plane, ℝ)} (h : IsSublinear f) : IsSublinear ⇑(-f) := by
  obtain ⟨M, β, h0, h1, -, hb⟩ := h
  exact ⟨M, β, h0, h1, (-f).continuous, fun x => by simpa using hb x⟩

theorem continuous_density {L : Kernel Plane Path} {p : ℝ → Plane → Plane → ℝ}
    (hp : IsTransitionDensity L p) {t : ℝ} (ht : 0 < t) :
    Continuous fun q : Plane × Plane => p t q.1 q.2 :=
  hp.continuousOn.comp_continuous (f := fun q : Plane × Plane => (t, q.1, q.2)) (by fun_prop)
    fun _ => ⟨ht, mem_univ _⟩

/-- The transition density of the particle seen from `a`. -/
theorem isTransitionDensity_translate {L : Kernel Plane Path} {p : ℝ → Plane → Plane → ℝ}
    (hp : IsTransitionDensity L p) (a : Plane) :
    IsTransitionDensity (translateLaw L a) fun t x y => p t (a + x) (a + y) where
  continuousOn := hp.continuousOn.comp
    (f := fun q : ℝ × Plane × Plane => (q.1, a + q.2.1, a + q.2.2)) (by fun_prop)
    fun _ hq => ⟨hq.1, mem_univ _⟩
  nonneg t ht x y := hp.nonneg t ht _ _
  law t ht x := by
    have hm : Measurable fun y => ENNReal.ofReal (p t (a + x) y) :=
      ((continuous_density hp (NNReal.coe_pos.2 ht)).comp
        (Continuous.prodMk_right (a + x))).measurable.ennreal_ofReal
    ext B hB
    have hB' : MeasurableSet ((fun y : Plane => y - a) ⁻¹' B) := (measurable_sub_const a) hB
    rw [Measure.map_apply (measurable_eval_path t) hB, translateLaw,
      Kernel.map_apply' _ (measurable_translatePath a) _ ((measurable_eval_path t) hB),
      Kernel.comap_apply, withDensity_apply _ hB]
    change L (a + x) ((fun X : Path => X t) ⁻¹' ((fun y : Plane => y - a) ⁻¹' B)) = _
    rw [← Measure.map_apply (measurable_eval_path t) hB', hp.law t ht, withDensity_apply _ hB',
      ← lintegral_indicator hB', ← lintegral_indicator hB,
      ← lintegral_add_left_eq_self _ a]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ B <;> simp [indicator, hy]

/-- The first line of §13.6 with `2ab ≤ a² + b²`, for one stream. -/
theorem two_mul_prob_le {ν : ℝ} {f : C(Plane, ℝ)} {L L' : Kernel Plane Path}
    {p p' : ℝ → Plane → Plane → ℝ} (hν : 0 < ν) (hf : IsSublinear f) (hL : IsDiffusion ν f L)
    (hL' : IsDiffusion ν ⇑(-f) L') (hp : IsTransitionDensity L p) (hp' : IsTransitionDensity L' p')
    {s : ℝ≥0} (hs : 0 < s) {B : Set Plane} (hB : MeasurableSet B) :
    2 * L 0 {X | X s ∈ B} ≤ ∫⁻ y in B, ((∫⁻ v, ENNReal.ofReal (p (s / 2) 0 v) ^ 2) +
      ∫⁻ v, ENNReal.ofReal (p' (s / 2) y (y + v)) ^ 2) := by
  have hs2 : (0 : ℝ) < s / 2 := by have := NNReal.coe_pos.2 hs; linarith
  have e : L 0 {X | X s ∈ B} = ∫⁻ y in B, ENNReal.ofReal (p s 0 y) := by
    rw [← withDensity_apply _ hB, ← hp.law s hs, Measure.map_apply (measurable_eval_path s) hB]
    rfl
  have hc := continuous_density hp hs2
  have hc' := continuous_density hp' hs2
  have hm : Measurable fun y => ENNReal.ofReal (p s 0 y) :=
    ((continuous_density hp (NNReal.coe_pos.2 hs)).comp
      (Continuous.prodMk_right 0)).measurable.ennreal_ofReal
  rw [e, ← lintegral_const_mul _ hm]
  refine lintegral_mono fun y => ?_
  have h1 : p s 0 y = ∫ v, p (s / 2) 0 v * p' (s / 2) y v := by
    have h := DensityChapmanKolmogorov.proof ν f L p hν hf hL hp _ _ hs2 hs2 0 y
    rw [add_halves] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [DensityDuality.proof ν f L L' p p' hν hf hL hL' hp hp' _ hs2 v y]
  have h2 : ENNReal.ofReal (p s 0 y) ≤
      ∫⁻ v, ENNReal.ofReal (p (s / 2) 0 v * p' (s / 2) y v) := by
    rw [h1]
    by_cases hi : Integrable fun v => p (s / 2) 0 v * p' (s / 2) y v
    · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v =>
        mul_nonneg (hp.nonneg _ hs2 _ _) (hp'.nonneg _ hs2 _ _))]
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact zero_le
  have m1 : Measurable fun v => ENNReal.ofReal (p (s / 2) 0 v) ^ 2 :=
    (hc.comp (Continuous.prodMk_right 0)).measurable.ennreal_ofReal.pow_const 2
  have m2 : Measurable fun v => ENNReal.ofReal (p (s / 2) 0 v * p' (s / 2) y v) :=
    ((hc.comp (Continuous.prodMk_right 0)).mul
      (hc'.comp (Continuous.prodMk_right y))).measurable.ennreal_ofReal
  rw [lintegral_add_left_eq_self (fun v => ENNReal.ofReal (p' (s / 2) y v) ^ 2) y,
    ← lintegral_add_left m1]
  refine (mul_le_mul_right h2 2).trans ?_
  rw [← lintegral_const_mul _ m2]
  refine lintegral_mono fun v => ?_
  have a0 := hp.nonneg _ hs2 0 v
  have b0 := hp'.nonneg _ hs2 y v
  rw [← ENNReal.ofReal_pow a0, ← ENNReal.ofReal_pow b0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have e2 : ∀ a : ℝ, 2 * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := fun a => by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [e2]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (p (s / 2) 0 v - p' (s / 2) y v)])

end PlanarASD.Spread

namespace PlanarASD

open Spread

/-- **(13.36)**, §13.6: the averaged probability to be in a set at the time `s` is at most its area
times the mean of the integral of the square of the density at the time `s/2`. -/
theorem MeanDensity.proof : MeanDensity.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ ν hν Q p hQp s B hs hB
  have hψm := hψ.measurable
  have hsub := StreamSublinear.proof φ μ hφ hμ γ hγ Ω P ψ hψ
  have hQ : ∀ᵐ ω ∂P, IsDiffusion ν (ψ ω) (Q ω) := hQp.mono fun ω h => h.1
  refine ⟨aemeasurable_prob StreamKernelExists.proof DiffusionUnique.proof hν hψm hsub hQ
    (E := {q | q.2 s ∈ B}) (((measurable_eval_path s).comp measurable_snd) hB) 0, ?_⟩
  have hs2 : (0 : ℝ) < s / 2 := by have := NNReal.coe_pos.2 hs; linarith
  obtain ⟨K, hK⟩ := StreamKernelExists.proof ν hν
  obtain ⟨q, hqm, hq⟩ := DensityMeasurable.proof ν K hν hK
  -- the square of the norm of the density, as a function of the stream
  set Φ : C(Plane, ℝ) → ℝ≥0∞ := fun f => ∫⁻ v, ENNReal.ofReal (q (f, s / 2, 0, v)) ^ 2 with hΦ
  have hΦm : Measurable Φ := by
    have h : Measurable fun a : C(Plane, ℝ) × Plane =>
        ENNReal.ofReal (q (a.1, s / 2, 0, a.2)) ^ 2 :=
      (hqm.comp (measurable_fst.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_snd)))).ennreal_ofReal.pow_const 2
    exact h.lintegral_prod_right'
  have hrec : Measurable fun a : Ω × Plane => recentre a.2 (-ψ a.1) :=
    continuous_recentre.measurable.comp
      (measurable_snd.prodMk ((continuous_neg.measurable.comp hψm).comp measurable_fst))
  -- one stream
  have h1 : ∀ᵐ ω ∂P, 2 * Q ω 0 {X | X s ∈ B} ≤
      ∫⁻ y in B, (Φ (ψ ω) + Φ (recentre y (-ψ ω))) := by
    filter_upwards [hsub, hQp] with ω h1 h2
    have h3 := isSublinear_neg h1
    have hd := hK.isDiffusion _ h3
    refine (two_mul_prob_le hν h1 h2.1 hd h2.2 (hq _ h3) hs hB).trans (le_of_eq ?_)
    refine lintegral_congr fun y => congrArg₂ (· + ·) ?_ ?_
    · refine lintegral_congr fun v => ?_
      have e : Q ω = streamLaw K (ψ ω) :=
        DiffusionUnique.proof ν _ _ _ hν (ψ ω).continuous h2.1 (hK.isDiffusion _ h1)
      have h4 := h2.2
      rw [e] at h4
      rw [RandomTime.density_unique h4 (hq _ h1) hs2 0 v]
    · refine lintegral_congr fun v => ?_
      have e : translateLaw (streamLaw K (-ψ ω)) y = streamLaw K (recentre y (-ψ ω)) :=
        DiffusionUnique.proof ν _ _ _ hν (recentre y (-ψ ω)).continuous
          ((DiffusionScaling.proof ν 0 _ _ hν (-ψ ω).continuous hd).2 y)
          (hK.isDiffusion _ (h3.recentre y))
      have h4 := isTransitionDensity_translate (hq _ h3) y
      rw [e] at h4
      have h5 := RandomTime.density_unique h4 (hq _ (h3.recentre y)) hs2 0 v
      simp only [add_zero] at h5
      rw [h5]
  -- the law of the stream
  have hlaw : ∀ y, ∫⁻ ω, Φ (recentre y (-ψ ω)) ∂P = ∫⁻ ω, Φ (ψ ω) ∂P := by
    intro y
    have h := StreamRebase.proof φ μ hφ hμ γ hγ Ω P _
      ((StreamRebase.proof φ μ hφ hμ γ hγ Ω P ψ hψ).2)
    have h2 := h.1 y 0
    simp only [zpow_zero, rebase_one] at h2
    have h3 := (StreamExists.proof φ μ hφ hμ γ hγ).2 Ω Ω P P _ _ h2 hψ
    rw [← lintegral_map hΦm h2.measurable, h3, lintegral_map hΦm hψm]
  have hnorm : ∫⁻ ω, (∫⁻ v, ENNReal.ofReal (p ω (s / 2) 0 v) ^ 2) ∂P = ∫⁻ ω, Φ (ψ ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsub, hQp] with ω h1 h2
    refine lintegral_congr fun v => ?_
    have e : Q ω = streamLaw K (ψ ω) :=
      DiffusionUnique.proof ν _ _ _ hν (ψ ω).continuous h2.1 (hK.isDiffusion _ h1)
    have h4 := h2.2
    rw [e] at h4
    rw [RandomTime.density_unique h4 (hq _ h1) hs2 0 v]
  rw [hnorm]
  have hj : Measurable fun a : Ω × Plane => Φ (ψ a.1) + Φ (recentre a.2 (-ψ a.1)) :=
    (hΦm.comp (hψm.comp measurable_fst)).add (hΦm.comp hrec)
  have h2 : 2 * ∫⁻ ω, Q ω 0 {X | X s ∈ B} ∂P ≤ 2 * (volume B * ∫⁻ ω, Φ (ψ ω) ∂P) := by
    calc 2 * ∫⁻ ω, Q ω 0 {X | X s ∈ B} ∂P = ∫⁻ ω, 2 * Q ω 0 {X | X s ∈ B} ∂P :=
          (lintegral_const_mul' _ _ (by simp)).symm
      _ ≤ ∫⁻ ω, (∫⁻ y in B, (Φ (ψ ω) + Φ (recentre y (-ψ ω)))) ∂P := lintegral_mono_ae h1
      _ = ∫⁻ y in B, (∫⁻ ω, (Φ (ψ ω) + Φ (recentre y (-ψ ω))) ∂P) :=
          lintegral_lintegral_swap hj.aemeasurable
      _ = ∫⁻ _ in B, 2 * ∫⁻ ω, Φ (ψ ω) ∂P := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_add_left (f := fun ω => Φ (ψ ω)) (hΦm.comp hψm), hlaw y, two_mul]
      _ = _ := by rw [setLIntegral_const]; ring
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h2

end PlanarASD
