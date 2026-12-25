module

public import PlanarASD.Statements.Density.RandomTime
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.RandomTime.Times
import PlanarASD.Proofs.Density.RandomTime.Tools
import PlanarASD.Proofs.Density.StreamTools

/-! # Two random times

Lemma 12.9, §12.3. Proofs of `TwoTimesOccupation.Stmt` and, from
Lemma 12.8, `TwoTimesMoments.Stmt`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

open RandomTime

theorem TwoTimesOccupation.proof : TwoTimesOccupation.Stmt := by
  obtain ⟨C, hC, h⟩ := lintegral_Icc_le
  refine ⟨C, hC, fun ν _ ψ P p _ hP hp x B hB => ?_⟩
  have := hP.isMarkovKernel
  have := isProbabilityMeasure_timeLaw ν
  rw [setLIntegral_timeDensity hp (conv_zero_left (timeLaw_zero ν)) x hB]
  refine h ν (fun t => P x {X | X t ∈ B}) ?_
  have hS : MeasurableSet {q : ℝ≥0 × Path | q.2 q.1 ∈ B} := measurable_eval_time hB
  exact Kernel.measurable_kernel_prodMk_left
    (κ := Kernel.const ℝ≥0 (P x)) hS

namespace RandomTime

variable {P : Kernel Plane Path} {p : ℝ → Plane → Plane → ℝ} {θ : Measure ℝ≥0}

/-- The equation of Chapman and Kolmogorov at the sum of two random times, proof of Lemma 12.9. -/
theorem timeDensity_conv {ν : ℝ} {ψ : Plane → ℝ} (hν : 0 < ν) (hψ : IsSublinear ψ)
    (hP : IsDiffusion ν ψ P) (hp : IsTransitionDensity P p) [IsProbabilityMeasure θ]
    (hθ : θ {0} = 0) (x y : Plane) :
    timeDensity p (θ.conv θ) x y = ∫⁻ v, timeDensity p θ x v * timeDensity p θ v y := by
  have hm := measurable_density hp
  set D : ℝ≥0 → Plane → Plane → ℝ≥0∞ :=
    fun t x y => if 0 < t then ENNReal.ofReal (p t x y) else 0 with hD
  have hm1 : ∀ y, Measurable fun q : ℝ≥0 × Plane => D q.1 q.2 y := fun y =>
    hm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hm2 : ∀ x, Measurable fun q : ℝ≥0 × Plane => D q.1 x q.2 := fun x =>
    hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hm3 : ∀ x y, Measurable fun t : ℝ≥0 => D t x y := fun x y =>
    hm.comp ((measurable_id (α := ℝ≥0)).prodMk (measurable_const (a := (x, y))))
  obtain ⟨C, -, hE⟩ := DiffusionDensity.proof
  obtain ⟨p', hp', hb⟩ := hE ν ψ P hν hψ hP
  have hCK : ∀ s t : ℝ≥0, 0 < s → 0 < t → D (s + t) x y = ∫⁻ v, D s x v * D t v y := by
    intro s t hs ht
    have hs' : (0 : ℝ) < s := hs
    have ht' : (0 : ℝ) < t := ht
    simp only [hD, ite_eq_left hs, ite_eq_left ht, ite_eq_left (add_pos hs ht)]
    have h0 : ∀ v, 0 ≤ p s x v * p t v y := fun v =>
      mul_nonneg (hp.nonneg s hs' x v) (hp.nonneg t ht' v y)
    have c1 : Continuous fun v => p s x v := by
      have := hp.continuousOn.comp_continuous (f := fun v : Plane => ((s : ℝ), x, v))
        (by fun_prop) fun v => ⟨hs', mem_univ _⟩
      exact this
    have c2 : Continuous fun v => p t v y := by
      have := hp.continuousOn.comp_continuous (f := fun v : Plane => ((t : ℝ), v, y))
        (by fun_prop) fun v => ⟨ht', mem_univ _⟩
      exact this
    have i1 : Integrable fun v => p s x v := by
      refine (lintegral_ofReal_ne_top_iff_integrable c1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => hp.nonneg s hs' x v)).1 ?_
      have h1 := (hb s hs').2.1 x
      simp only [← density_unique hp hp' hs'] at h1
      rw [h1]
      exact ENNReal.one_ne_top
    have hi : Integrable fun v => p s x v * p t v y :=
      i1.mul_bdd (c := C / (ν * t)) c2.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (hp.nonneg t ht' v y), density_unique hp hp' ht']
          exact (hb t ht').1 v y)
    rw [NNReal.coe_add, DensityChapmanKolmogorov.proof ν ψ P p hν hψ hP hp s t hs' ht' x y,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall h0)]
    exact lintegral_congr fun v => ENNReal.ofReal_mul (hp.nonneg s hs' x v)
  rw [timeDensity_eq (conv_zero_left hθ)]
  change ∫⁻ t, D t x y ∂(θ.conv θ) = _
  rw [lintegral_conv (hm3 x y)]
  calc ∫⁻ s, ∫⁻ t, D (s + t) x y ∂θ ∂θ = ∫⁻ s, ∫⁻ t, ∫⁻ v, D s x v * D t v y ∂volume ∂θ ∂θ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_pos hθ] with s hs
        refine lintegral_congr_ae ?_
        filter_upwards [ae_pos hθ] with t ht using hCK s t hs ht
    _ = ∫⁻ s, ∫⁻ v, D s x v * timeDensity p θ v y ∂volume ∂θ := by
        refine lintegral_congr fun s => ?_
        rw [lintegral_lintegral_swap ((((hm2 x).comp
          (measurable_const.prodMk measurable_snd)).mul (hm1 y)).aemeasurable)]
        refine lintegral_congr fun v => ?_
        rw [timeDensity_eq hθ]
        exact lintegral_const_mul _ (hm3 v y)
    _ = _ := by
        have hg : Measurable fun v => timeDensity p θ v y :=
          (measurable_timeDensity hp hθ).comp (measurable_id.prodMk measurable_const)
        rw [lintegral_lintegral_swap ((hm2 x).mul (hg.comp measurable_snd)).aemeasurable]
        refine lintegral_congr fun v => ?_
        rw [timeDensity_eq hθ p x v]
        exact lintegral_mul_const _ (hm3 x v)

/-- (12.8) at a random time. -/
theorem timeDensity_dual {ν : ℝ} {ψ : Plane → ℝ} {P' : Kernel Plane Path}
    {p' : ℝ → Plane → Plane → ℝ} (hν : 0 < ν) (hψ : IsSublinear ψ) (hP : IsDiffusion ν ψ P)
    (hP' : IsDiffusion ν (fun x => -ψ x) P') (hp : IsTransitionDensity P p)
    (hp' : IsTransitionDensity P' p') (hθ : θ {0} = 0) (x y : Plane) :
    timeDensity p θ x y = timeDensity p' θ y x := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos hθ] with t ht
  rw [DensityDuality.proof ν ψ P P' p p' hν hψ hP hP' hp hp' t ht]

end RandomTime

/-- Lemma 12.9, the moments, from Lemma 12.8. -/
theorem TwoTimesMoments.proof_of (h : RandomTimeDensity.Stmt) : TwoTimesMoments.Stmt := by
  intro φ μ _ hφ hμ γ hγ hb q hq
  obtain ⟨C, hC, h⟩ := h φ μ hφ hμ γ hγ hb q hq
  refine ⟨C + C, by positivity, fun Ω _ P _ ψ hψ ν hν Q p hQ x => ?_⟩
  have hS := StreamSublinear.proof φ μ hφ hμ γ hγ Ω P ψ hψ
  have := isProbabilityMeasure_timeLaw ν
  have hθ := timeLaw_zero ν
  obtain ⟨g, hg, hgd⟩ := exists_streamDensity (θ := timeLaw ν) hν.1 hθ
  obtain ⟨g₂, hg₂, hgd₂⟩ := exists_streamDensity (θ := (timeLaw ν).conv (timeLaw ν)) hν.1
    (conv_zero_left hθ)
  constructor
  · refine ⟨fun a => g₂ (ψ a.1, x, a.2), hg₂.comp ((hψ.measurable.comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd)), ?_⟩
    have h1 : ∀ᵐ ω ∂P, ∀ v, timeDensity (p ω) ((timeLaw ν).conv (timeLaw ν)) x v =
        g₂ (ψ ω, x, v) := by
      filter_upwards [hS, hQ] with ω h1 h2 v using hgd₂ _ _ _ h1 h2.1 h2.2 x v
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with a ha using ha a.2
  intro y
  set Φ : C(Plane, ℝ) → ℝ≥0∞ := fun f => (∫⁻ v, g (f, y, v) ^ 2) ^ q with hΦ
  have hΦm : Measurable Φ := (Measurable.lintegral_prod_right'
    (f := fun a : C(Plane, ℝ) × Plane => g (a.1, y, a.2) ^ 2) ((hg.comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd))).pow_const 2)).pow_const q
  have e1 : ∫⁻ ω, Φ (ψ ω) ∂P ≤ ENNReal.ofReal C := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h Ω P ψ hψ ν hν Q p hQ y).2
    filter_upwards [hS, hQ] with ω h1 h2
    simp only [hΦ, hgd _ _ _ h1 h2.1 h2.2]
  have e2 : ∫⁻ ω, Φ (-ψ ω) ∂P ≤ ENNReal.ofReal C := by
    have h1 := (StreamInvariance.proof φ μ hφ hμ γ hγ Ω P ψ hψ).2.1
    have hneg : Measurable fun ω => -ψ ω :=
      (continuous_neg (G := C(Plane, ℝ))).measurable.comp hψ.measurable
    rw [← lintegral_map (μ := P) hΦm hneg, h1, lintegral_map hΦm hψ.measurable]
    exact e1
  have hx := h Ω P ψ hψ ν hν Q p hQ x
  have hpt : ∀ᵐ ω ∂P, timeDensity (p ω) ((timeLaw ν).conv (timeLaw ν)) x y ^ q ≤
      (∫⁻ v, timeDensity (p ω) (timeLaw ν) x v ^ 2) ^ q + Φ (-ψ ω) := by
    filter_upwards [hS, hQ] with ω h1 h2
    have h3 : IsSublinear fun x => -ψ ω x := by
      obtain ⟨M, β, a1, a2, a3, a4⟩ := h1
      exact ⟨M, β, a1, a2, a3.neg, fun x => by rw [abs_neg]; exact a4 x⟩
    obtain ⟨P', hP', -⟩ := DiffusionExists.proof ν _ hν.1 h3
    obtain ⟨_, -, hE⟩ := DiffusionDensity.proof
    obtain ⟨p', hp', -⟩ := hE ν _ P' hν.1 h3 hP'
    have h4 : ∀ v, timeDensity (p ω) (timeLaw ν) v y = g (-ψ ω, y, v) := fun v => by
      rw [timeDensity_dual hν.1 h1 h2.1 hP' h2.2 hp' hθ v y]
      exact hgd (-ψ ω) P' p' h3 hP' hp' y v
    have m1 : Measurable fun v => timeDensity (p ω) (timeLaw ν) x v :=
      (measurable_timeDensity h2.2 hθ).comp (measurable_const.prodMk measurable_id)
    have m2 : Measurable fun v => timeDensity (p ω) (timeLaw ν) v y :=
      (measurable_timeDensity h2.2 hθ).comp (measurable_id.prodMk measurable_const)
    have h5 := lintegral_mul_le_sqrt (μ := volume) m1.aemeasurable m2.aemeasurable
    rw [← timeDensity_conv hν.1 h1 h2.1 h2.2 hθ] at h5
    simp only [h4] at h5
    set a := ∫⁻ v, timeDensity (p ω) (timeLaw ν) x v ^ 2
    set b := ∫⁻ v, g (-ψ ω, y, v) ^ 2 with hbdef
    refine (ENNReal.rpow_le_rpow h5 hq.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    refine (mul_le_sq_add_sq _ _).trans (le_of_eq ?_)
    have e : ∀ c : ℝ≥0∞, ((c ^ (1 / 2 : ℝ)) ^ q) ^ 2 = c ^ q := fun c => by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 1
      ring
    rw [e, e]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left' (hx.1.pow_const q), ENNReal.ofReal_add hC.le hC.le]
  exact add_le_add hx.2 e2

end PlanarASD
