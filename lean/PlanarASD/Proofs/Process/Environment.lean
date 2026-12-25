module

public import PlanarASD.Statements.Background.Process.Covariance
public import PlanarASD.Statements.Background.Process.DensityAndExit
public import PlanarASD.Statements.Background.Process.TransitionKernels
import PlanarASD.Proofs.Process.Covariance
import PlanarASD.Proofs.Process.DensityMeasurable
import PlanarASD.Proofs.Process.StreamMeasurable
import PlanarASD.Proofs.Process.Unique

/-!
# The environment seen from the particle

Proofs of `EnvironmentInvariant.Stmt` and `RandomEnvironment.Stmt` (Proposition 12.4 (iii), §12.1).
The proof uses the translation `p_t^ψ(0, z) = p_t^{ψ_z}(-z, 0)`, the stationarity of the stream and
conservation of mass in the first variable.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

namespace PlanarASD

namespace Process

private theorem isSublinear_recentre {χ : C(Plane, ℝ)} (hχ : IsSublinear χ) (y : Plane) :
    IsSublinear (recentre y χ) := by
  obtain ⟨M, β, hβ0, hβ1, -, hb⟩ := hχ
  have hM : 0 ≤ M := by
    have h := (abs_nonneg _).trans (hb 0)
    simpa using h
  refine ⟨M * (1 + ‖y‖) ^ β + |χ y|, β, hβ0, hβ1, (recentre y χ).continuous, fun w => ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ β :=
    Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg w)) hβ0
  have h2 : (1 + ‖y + w‖) ^ β ≤ (1 + ‖y‖) ^ β * (1 + ‖w‖) ^ β := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hβ0
    nlinarith [norm_add_le y w, mul_nonneg (norm_nonneg y) (norm_nonneg w)]
  change |χ (y + w) - χ y| ≤ _
  calc |χ (y + w) - χ y| ≤ |χ (y + w)| + |χ y| := abs_sub _ _
    _ ≤ M * ((1 + ‖y‖) ^ β * (1 + ‖w‖) ^ β) + |χ y| * (1 + ‖w‖) ^ β :=
      add_le_add ((hb _).trans (mul_le_mul_of_nonneg_left h2 hM))
        (le_mul_of_one_le_right (abs_nonneg _) h1)
    _ = (M * (1 + ‖y‖) ^ β + |χ y|) * (1 + ‖w‖) ^ β := by ring

variable {ν : ℝ} {Q : Kernel (C(Plane, ℝ) × Plane) Path}

/-- The laws in the recentred stream are the translated laws. -/
private theorem streamLaw_recentre (hν : 0 < ν) (hQ : IsStreamKernel ν Q) {χ : C(Plane, ℝ)}
    (hχ : IsSublinear χ) (y : Plane) :
    streamLaw Q (recentre y χ) = translateLaw (streamLaw Q χ) y :=
  DiffusionUnique.proof ν _ _ _ hν (recentre y χ).continuous
    (hQ.isDiffusion _ (isSublinear_recentre hχ y))
    (DiffusionTranslate.proof ν (χ y) y χ _ hν χ.continuous (hQ.isDiffusion χ hχ))

/-- `p_t^ψ(0, z) = p_t^{ψ_z}(-z, 0)`. -/
private theorem ballDensity_recentre (hν : 0 < ν) (hQ : IsStreamKernel ν Q)
    {χ : C(Plane, ℝ)} (hχ : IsSublinear χ) {t : ℝ} (z : Plane) :
    ballDensity Q (χ, t, 0, z) = ballDensity Q (recentre z χ, t, -z, 0) := by
  have := hQ.isMarkovKernel
  have hS : ∀ n : ℕ, Q (recentre z χ, -z) {ω | ω t.toNNReal ∈ Metric.ball 0 (1 / (n + 1))} =
      Q (χ, 0) {ω | ω t.toNNReal ∈ Metric.ball z (1 / (n + 1))} := by
    intro n
    have h := congrArg (fun κ : Kernel Plane Path =>
      κ (-z) {ω | ω t.toNNReal ∈ Metric.ball 0 (1 / (n + 1))})
      (streamLaw_recentre hν hQ hχ z)
    have hm : MeasurableSet {ω : Path | ω t.toNNReal ∈ Metric.ball 0 (1 / (n + 1))} :=
      ContinuousMap.measurable_eval _ measurableSet_ball
    refine h.trans ?_
    rw [translateLaw, Kernel.map_apply' _ (measurable_translatePath z) _ hm,
      Kernel.comap_apply, add_neg_cancel]
    refine congrArg _ (Set.ext fun ω => ?_)
    change dist (ω t.toNNReal - z) 0 < 1 / (n + 1) ↔ dist (ω t.toNNReal) z < 1 / (n + 1)
    rw [dist_zero_right, dist_eq_norm]
  unfold ballDensity
  simp only [hS, Measure.addHaar_ball_center volume (0 : Plane),
    Measure.addHaar_ball_center volume z]

/-- The expectation of `G(ψ_{X_t})` for the stream `χ`. -/
private theorem measurable_environment [IsMarkovKernel Q] {G : C(Plane, ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    Measurable fun q : C(Plane, ℝ) × ℝ≥0 =>
      ∫⁻ ω, G (recentre (ω q.2) q.1) ∂(Q (q.1, 0)) := by
  have hg : Measurable fun q : C(Plane, ℝ) × ℝ≥0 => (q.1, (0 : Plane)) :=
    measurable_fst.prodMk measurable_const
  set κ : Kernel (C(Plane, ℝ) × ℝ≥0) Path := Q.comap _ hg with hκ
  have : IsMarkovKernel κ := by rw [hκ]; infer_instance
  have hev : Measurable fun z : (C(Plane, ℝ) × ℝ≥0) × Path => z.2 z.1.2 := by
    have h : Continuous fun w : Path × ℝ≥0 => w.1 w.2 := continuous_eval
    exact h.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hF : Measurable fun z : (C(Plane, ℝ) × ℝ≥0) × Path => G (recentre (z.2 z.1.2) z.1.1) :=
    hG.comp (continuous_recentre.measurable.comp
      (hev.prodMk (measurable_fst.comp measurable_fst)))
  exact Measurable.lintegral_kernel_prod_right (κ := κ) hF

/-- Stationarity of the environment for one kernel for all streams. -/
private theorem environment_kernel (hν : 0 < ν) (hQ : IsStreamKernel ν Q)
    (hD : DiffusionDensity.Stmt) {μ : Measure C(Plane, ℝ)} [IsProbabilityMeasure μ]
    (hsub : ∀ᵐ χ : C(Plane, ℝ) ∂μ, IsSublinear χ) (hstat : ∀ x, μ.map (recentre x) = μ)
    {G : C(Plane, ℝ) → ℝ≥0∞} (hG : Measurable G) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ χ, ∫⁻ ω, G (recentre (ω t) χ) ∂(Q (χ, 0)) ∂μ = ∫⁻ χ, G χ ∂μ := by
  have := hQ.isMarkovKernel
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  obtain ⟨_, -, hDe⟩ := hD
  have hrc : ∀ z : Plane, Measurable (recentre z) := fun z =>
    (continuous_recentre.comp (continuous_const.prodMk continuous_id)).measurable
  obtain ⟨p, hp⟩ : ∃ p : C(Plane, ℝ) → Plane → Plane → ℝ≥0∞,
      p = fun χ x y => ENNReal.ofReal (ballDensity Q (χ, t, x, y)) := ⟨_, rfl⟩
  have hpm : ∀ (f g : C(Plane, ℝ) × Plane → Plane), Measurable f → Measurable g →
      Measurable fun a : C(Plane, ℝ) × Plane => p a.1 (f a) (g a) := by
    intro f g hf hg
    subst hp
    exact ((measurable_ballDensity Q).comp
      (measurable_fst.prodMk (measurable_const.prodMk (hf.prodMk hg)))).ennreal_ofReal
  have hGr : Measurable fun a : C(Plane, ℝ) × Plane => G (recentre a.2 a.1) :=
    hG.comp (continuous_recentre.measurable.comp (measurable_snd.prodMk measurable_fst))
  -- the density of a stream of the class
  have hstream : ∀ χ : C(Plane, ℝ), IsSublinear χ →
      (∫⁻ ω, G (recentre (ω t) χ) ∂(Q (χ, 0)) = ∫⁻ z, p χ 0 z * G (recentre z χ)) ∧
      ∫⁻ z, p χ (-z) 0 = 1 := by
    intro χ hχ
    obtain ⟨q, hq, hmass⟩ := hDe ν χ (streamLaw Q χ) hν hχ (hQ.isDiffusion χ hχ)
    have heq : ∀ x y, p χ x y = ENNReal.ofReal (q t x y) := fun x y => by
      simp only [hp, ballDensity_eq hq ht']
    have hGχ : Measurable fun z => G (recentre z χ) :=
      hGr.comp (measurable_const.prodMk measurable_id)
    constructor
    · have hlaw : (Q (χ, 0)).map (fun ω => ω t) =
          volume.withDensity fun z => p χ 0 z := by
        simp only [heq]
        exact hq.law t ht 0
      rw [← lintegral_map (μ := Q (χ, 0)) hGχ (ContinuousMap.measurable_eval t), hlaw,
        lintegral_withDensity_eq_lintegral_mul _ _ hGχ]
      · rfl
      · exact (hpm _ _ measurable_const measurable_snd).comp
          (measurable_const.prodMk (measurable_id (α := Plane)) : Measurable fun z => (χ, z))
    · have h := (hmass t ht').2.2 0
      simp only [heq]
      have hm : Measurable fun x => ENNReal.ofReal (q t x 0) := by
        have hm' : Measurable fun x => p χ x 0 :=
          (hpm _ _ measurable_snd measurable_const).comp
            (measurable_const.prodMk (measurable_id (α := Plane)) : Measurable fun x => (χ, x))
        simpa only [heq] using hm'
      exact ((LinearIsometryEquiv.neg ℝ (E := Plane)).measurePreserving.lintegral_comp hm).trans h
  have hA : Measurable fun a : C(Plane, ℝ) × Plane => p a.1 0 a.2 * G (recentre a.2 a.1) :=
    (hpm _ _ measurable_const measurable_snd).mul hGr
  have hB : Measurable fun a : C(Plane, ℝ) × Plane => p a.1 (-a.2) 0 * G a.1 :=
    (hpm _ _ measurable_snd.neg measurable_const).mul (hG.comp measurable_fst)
  -- the translation and the stationarity, at a fixed point
  have hz : ∀ z : Plane, ∫⁻ χ, p χ 0 z * G (recentre z χ) ∂μ = ∫⁻ χ, p χ (-z) 0 * G χ ∂μ := by
    intro z
    have hF : Measurable fun χ => p χ (-z) 0 * G χ :=
      hB.comp (measurable_id.prodMk measurable_const)
    conv_rhs => rw [← hstat z]
    rw [lintegral_map hF (hrc z)]
    refine lintegral_congr_ae (hsub.mono fun χ hχ => ?_)
    simp only [hp]
    rw [ballDensity_recentre hν hQ hχ]
  calc ∫⁻ χ, ∫⁻ ω, G (recentre (ω t) χ) ∂(Q (χ, 0)) ∂μ
      = ∫⁻ χ, ∫⁻ z, p χ 0 z * G (recentre z χ) ∂volume ∂μ :=
        lintegral_congr_ae (hsub.mono fun χ hχ => (hstream χ hχ).1)
    _ = ∫⁻ z, ∫⁻ χ, p χ 0 z * G (recentre z χ) ∂μ :=
        lintegral_lintegral_swap hA.aemeasurable
    _ = ∫⁻ z, ∫⁻ χ, p χ (-z) 0 * G χ ∂μ := lintegral_congr hz
    _ = ∫⁻ χ, ∫⁻ z, p χ (-z) 0 * G χ ∂volume ∂μ := (lintegral_lintegral_swap hB.aemeasurable).symm
    _ = ∫⁻ χ, G χ ∂μ := by
        refine lintegral_congr_ae (hsub.mono fun χ hχ => ?_)
        have hm : Measurable fun z => p χ (-z) 0 :=
          (hpm _ _ measurable_snd.neg measurable_const).comp
            (measurable_const.prodMk (measurable_id (α := Plane)) : Measurable fun z => (χ, z))
        change ∫⁻ z, p χ (-z) 0 * G χ = G χ
        rw [lintegral_mul_const _ hm, (hstream χ hχ).2, one_mul]

end Process

open Process

/-- Proposition 12.4 (iii), from existence and the densities. -/
theorem EnvironmentInvariant.proof_of (hE : DiffusionExists.Stmt) (hD : DiffusionDensity.Stmt) :
    EnvironmentInvariant.Stmt := by
  intro Ω _ Pr _ ν ψ Q G t hν hψ hsub hstat hdiff hG
  obtain ⟨K, hK⟩ := StreamKernelExists.proof_of hE ν hν
  have := hK.isMarkovKernel
  set μ : Measure C(Plane, ℝ) := Pr.map ψ with hμ
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 ‹_›
  have hrc : ∀ z : Plane, Measurable (recentre z) := fun z =>
    (continuous_recentre.comp (continuous_const.prodMk continuous_id)).measurable
  have hQK : ∀ᵐ ω ∂Pr, Q ω = streamLaw K (ψ ω) := by
    filter_upwards [hsub, hdiff] with ω h1 h2
    exact DiffusionUnique.proof ν _ _ _ hν (ψ ω).continuous h2 (hK.isDiffusion _ h1)
  have hsubμ : ∀ᵐ χ : C(Plane, ℝ) ∂μ, IsSublinear χ :=
    (ae_map_iff hψ.aemeasurable SublinearMeasurable.proof).2 hsub
  have hstatμ : ∀ x, μ.map (recentre x) = μ := by
    intro x
    rw [hμ, Measure.map_map (hrc x) hψ]
    exact hstat x
  have hH : Measurable fun χ => ∫⁻ X, G (recentre (X t) χ) ∂(K (χ, 0)) :=
    (measurable_environment (Q := K) hG).comp
      (measurable_id.prodMk measurable_const : Measurable fun χ : C(Plane, ℝ) => (χ, t))
  have hL : ∫⁻ ω, ∫⁻ X, G (recentre (X t) (ψ ω)) ∂(Q ω 0) ∂Pr =
      ∫⁻ χ, ∫⁻ X, G (recentre (X t) χ) ∂(K (χ, 0)) ∂μ := by
    rw [hμ, lintegral_map hH hψ]
    refine lintegral_congr_ae (hQK.mono fun ω h => ?_)
    simp only [h]
    rfl
  have hR : ∫⁻ ω, G (ψ ω) ∂Pr = ∫⁻ χ, G χ ∂μ := (lintegral_map hG hψ).symm
  rw [hL, hR]
  rcases eq_or_ne t 0 with rfl | ht
  swap
  · exact environment_kernel hν hK hD hsubμ hstatμ hG (bot_lt_iff_ne_bot.2 ht)
  -- at time zero the particle is at the origin, and `χ 0 = 0` almost surely
  have h0 : ∀ᵐ χ ∂μ, recentre 0 χ = χ := by
    have hm : MeasurableSet {χ : C(Plane, ℝ) | χ 0 = 0} :=
      (continuous_eval_const (0 : Plane)).measurable (measurableSet_singleton (0 : ℝ))
    have h1 : ∀ᵐ χ ∂μ, χ 0 = 0 := by
      rw [← hstatμ 0, ae_map_iff (hrc 0).aemeasurable hm]
      refine Filter.Eventually.of_forall fun χ => ?_
      change χ (0 + 0) - χ 0 = 0
      rw [add_zero, sub_self]
    filter_upwards [h1] with χ hχ
    ext w
    change χ (0 + w) - χ 0 = χ w
    rw [zero_add, hχ, sub_zero]
  refine lintegral_congr_ae ?_
  filter_upwards [h0, hsubμ] with χ h1 h2
  have h3 : ∀ᵐ X ∂(K (χ, 0)), G (recentre (X 0) χ) = G χ := by
    filter_upwards [(hK.isDiffusion χ h2).start 0] with X hX
    have hX' : X 0 = 0 := hX
    rw [hX', h1]
  rw [lintegral_congr_ae h3, lintegral_const, measure_univ, mul_one]

/-- The environment at an independent random time (§12.1). -/
theorem RandomEnvironment.proof_of (hE : DiffusionExists.Stmt) (hD : DiffusionDensity.Stmt) :
    RandomEnvironment.Stmt := by
  intro Ω _ Pr _ ν ψ Q G θ _ hν hψ hsub hstat hdiff hG
  obtain ⟨K, hK⟩ := StreamKernelExists.proof_of hE ν hν
  have := hK.isMarkovKernel
  have hQK : ∀ᵐ ω ∂Pr, Q ω = streamLaw K (ψ ω) := by
    filter_upwards [hsub, hdiff] with ω h1 h2
    exact DiffusionUnique.proof ν _ _ _ hν (ψ ω).continuous h2 (hK.isDiffusion _ h1)
  set H : Ω → ℝ≥0 → ℝ≥0∞ := fun ω t => ∫⁻ X, G (recentre (X t) (ψ ω)) ∂(K (ψ ω, 0)) with hH
  have hHm : Measurable (Function.uncurry H) :=
    (measurable_environment (Q := K) hG).comp
      ((hψ.comp measurable_fst).prodMk measurable_snd)
  have h1 : ∀ᵐ ω ∂Pr, ∫⁻ X, ∫⁻ t, G (recentre (X t) (ψ ω)) ∂θ ∂(Q ω 0) = ∫⁻ t, H ω t ∂θ := by
    filter_upwards [hQK] with ω h
    have hev : Measurable fun z : Path × ℝ≥0 => z.1 z.2 := by
      have h' : Continuous fun z : Path × ℝ≥0 => z.1 z.2 := continuous_eval
      exact h'.measurable
    have hF : Measurable fun z : Path × ℝ≥0 => G (recentre (z.1 z.2) (ψ ω)) :=
      hG.comp (continuous_recentre.measurable.comp (hev.prodMk measurable_const))
    rw [h]
    change ∫⁻ X, ∫⁻ t, G (recentre (X t) (ψ ω)) ∂θ ∂(K (ψ ω, 0)) = _
    exact lintegral_lintegral_swap hF.aemeasurable
  have h2 : ∀ t : ℝ≥0, ∫⁻ ω, H ω t ∂Pr = ∫⁻ ω, G (ψ ω) ∂Pr := fun t =>
    EnvironmentInvariant.proof_of hE hD Pr ν ψ (fun ω => streamLaw K (ψ ω)) G t hν hψ hsub
      hstat (hsub.mono fun ω h => hK.isDiffusion _ h) hG
  rw [lintegral_congr_ae h1, lintegral_lintegral_swap hHm.aemeasurable]
  simp only [h2, lintegral_const, measure_univ, mul_one]

end PlanarASD
