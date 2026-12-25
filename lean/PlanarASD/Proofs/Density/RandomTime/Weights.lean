module

public import PlanarASD.Statements.Density.RandomTime
import PlanarASD.Proofs.Barrier.AssemblyCost
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.AssemblyDiffusion
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.RandomTime.Moments
import PlanarASD.Proofs.Density.RandomTime.SquareStep
import PlanarASD.Proofs.Density.RandomTime.Tools
import PlanarASD.Proofs.Density.Squares.Bound
import PlanarASD.Proofs.Density.Squares.Moments
import PlanarASD.Proofs.Density.StreamTools
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Main.StartingPoints

/-! # The moments of the masses

(12.28), proof of Lemma 12.8: the measurability and the moments of
`Φ`, and the stationarity of the environment at a random time from every starting point. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD.RandomTime

theorem recentre_recentre (f : C(Plane, ℝ)) (x z : Plane) :
    recentre (z - x) (recentre x f) = recentre z f := by
  ext w
  change (f (x + (z - x + w)) - f x) - (f (x + (z - x)) - f x) = f (z + w) - f z
  rw [add_sub_cancel, ← add_assoc, add_sub_cancel]
  ring

theorem continuous_recentre_left (x : Plane) : Continuous (recentre x) :=
  continuous_recentre.comp (continuous_const.prodMk continuous_id)

/-- The environment at a random time, proof of Lemma 12.8, for every starting point. -/
theorem lintegral_environment {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type}
    [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsStream φ μ γ Pr ψ) {ν : ℝ} (hν : 0 < ν) {Q : Ω → Kernel Plane Path}
    {p : Ω → ℝ → Plane → Plane → ℝ} (hQ : IsParticleFamily Pr ν ψ Q p) {θ : Measure ℝ≥0}
    [IsProbabilityMeasure θ] (hθ : θ {0} = 0) (x : Plane) {G : C(Plane, ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ y, G (recentre y (ψ ω)) * timeDensity (p ω) θ x y ∂volume ∂Pr = ∫⁻ ω, G (ψ ω) ∂Pr := by
  have hS := StreamSublinear.proof φ μ hφ hμ γ hγ Ω Pr ψ hψ
  have hinv : ∀ x, Pr.map (fun ω => recentre x (ψ ω)) = Pr.map ψ := fun x => by
    simpa only [zpow_zero, rebase_one] using (StreamInvariance.proof φ μ hφ hμ γ hγ Ω Pr ψ hψ).1 x 0
  have hrm : ∀ x : Plane, Measurable (recentre x) :=
      fun x => (continuous_recentre_left x).measurable
  have h := RandomEnvironment.proof Pr ν (fun ω => recentre x (ψ ω)) (fun ω => translateLaw (Q ω) x)
    G θ hν ((hrm x).comp hψ.measurable) (hS.mono fun ω h => h.recentre x)
    (fun y => by
      rw [hinv x, ← hinv (y + x)]
      congr 1
      funext ω
      have := recentre_recentre (ψ ω) x (y + x)
      rwa [add_sub_cancel_right] at this)
    (by
      filter_upwards [hS, hQ] with ω h1 h2
      exact DiffusionTranslate.proof ν (ψ ω x) x (ψ ω) (Q ω) hν (ψ ω).continuous h2.1) hG
  have e1 : ∫⁻ ω, G (recentre x (ψ ω)) ∂Pr = ∫⁻ ω, G (ψ ω) ∂Pr := by
    rw [← lintegral_map (μ := Pr) (g := fun ω => recentre x (ψ ω)) hG
      ((hrm x).comp hψ.measurable), hinv x, lintegral_map hG hψ.measurable]
  rw [← e1, ← h]
  refine lintegral_congr_ae ?_
  filter_upwards [hQ] with ω h2
  have := h2.1.isMarkovKernel
  have hGr : Measurable fun y => G (recentre y (ψ ω)) :=
    hG.comp (continuous_recentre.comp (continuous_id.prodMk continuous_const)).measurable
  rw [lintegral_mul_timeDensity h2.2 hθ x hGr]
  have hF : Measurable fun a : ℝ≥0 × Path => G (recentre (a.2 a.1) (ψ ω)) :=
    hGr.comp measurable_eval_time
  rw [lintegral_lintegral_swap (f := fun (t : ℝ≥0) (X : Path) => G (recentre (X t) (ψ ω)))
    hF.aemeasurable]
  have hF2 : Measurable fun X : Path => ∫⁻ t, G (recentre (X t) (recentre x (ψ ω))) ∂θ := by
    refine Measurable.lintegral_prod_left' (f := fun a : ℝ≥0 × Path =>
      G (recentre (a.2 a.1) (recentre x (ψ ω)))) ?_
    exact (hG.comp (continuous_recentre.comp
      (continuous_id.prodMk continuous_const)).measurable).comp measurable_eval_time
  have htr : Measurable (translatePath x) := measurable_translatePath x
  rw [translateLaw, Kernel.map_apply _ htr, lintegral_map hF2 htr, Kernel.comap_apply, add_zero]
  refine lintegral_congr fun X => lintegral_congr fun t => ?_
  change _ = G (recentre (X t - x) (recentre x (ψ ω)))
  rw [recentre_recentre]

/-- (12.28) for a measurable function of the stream. -/
theorem lintegral_mass_rpow {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type}
    [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsStream φ μ γ Pr ψ) {ν : ℝ} (hν : 0 < ν) {Q : Ω → Kernel Plane Path}
    {p : Ω → ℝ → Plane → Plane → ℝ} (hQ : IsParticleFamily Pr ν ψ Q p) {θ : Measure ℝ≥0}
    [IsProbabilityMeasure θ] (hθ : θ {0} = 0) (x : Plane) {G : C(Plane, ℝ) → ℝ≥0∞}
    (hG : Measurable G) {q : ℝ} (hq : 1 ≤ q) :
    AEMeasurable (fun ω => ∫⁻ y, G (recentre y (ψ ω)) * timeDensity (p ω) θ x y) Pr ∧
    ∫⁻ ω, (∫⁻ y, G (recentre y (ψ ω)) * timeDensity (p ω) θ x y) ^ q ∂Pr ≤
      ∫⁻ ω, G (ψ ω) ^ q ∂Pr := by
  have hS := StreamSublinear.proof φ μ hφ hμ γ hγ Ω Pr ψ hψ
  constructor
  · obtain ⟨g, hg, hgd⟩ := exists_streamDensity (θ := θ) hν hθ
    refine ⟨fun ω => ∫⁻ y, G (recentre y (ψ ω)) * g (ψ ω, x, y), ?_, ?_⟩
    · refine Measurable.lintegral_prod_right' (f := fun a : Ω × Plane =>
        G (recentre a.2 (ψ a.1)) * g (ψ a.1, x, a.2)) ?_
      have h1 : Measurable fun a : Ω × Plane => ψ a.1 := hψ.measurable.comp measurable_fst
      exact (hG.comp (continuous_recentre.measurable.comp (measurable_snd.prodMk h1))).mul
        (hg.comp (h1.prodMk (measurable_const.prodMk measurable_snd)))
    · filter_upwards [hS, hQ] with ω h1 h2
      simp only [hgd _ _ _ h1 h2.1 h2.2]
  · rw [← lintegral_environment hφ hμ hγ hψ hν hQ hθ x (hG.pow_const q)]
    refine lintegral_mono_ae ?_
    filter_upwards [hQ] with ω h2
    have := h2.1.isMarkovKernel
    have hum : Measurable fun y => timeDensity (p ω) θ x y :=
      (measurable_timeDensity h2.2 hθ).comp (measurable_const.prodMk measurable_id)
    have hGr : Measurable fun y => G (recentre y (ψ ω)) :=
      hG.comp (continuous_recentre.comp (continuous_id.prodMk continuous_const)).measurable
    have hp : IsProbabilityMeasure (volume.withDensity fun y => timeDensity (p ω) θ x y) :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_timeDensity h2.2 hθ x]⟩
    have h3 := rpow_lintegral_le (μ := volume.withDensity fun y => timeDensity (p ω) θ x y)
      hGr.aemeasurable hq
    rw [lintegral_withDensity_eq_lintegral_mul _ hum hGr,
      lintegral_withDensity_eq_lintegral_mul _ hum (hGr.pow_const q)] at h3
    simp only [Pi.mul_apply, mul_comm (timeDensity (p ω) θ x _)] at h3
    exact h3

theorem measurable_originWeight {γ ν : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hν : 0 < ν) :
    Measurable fun f : C(Plane, ℝ) => originWeight γ ν f := by
  have hσ : 0 ≤ γ / 2 + localGap γ := by linarith [hγ.1, localGap_pos hγ]
  exact Measurable.lintegral_prod_left' (f := fun a : Plane × C(Plane, ℝ) =>
    localBound ν 1 γ (localGap γ) a.1 a.2 ^ (4 / cellPower γ))
    ((LocalBoundMeasurable.proof ν 1 γ (localGap γ) hν one_pos hσ).1.pow_const _)

/-- The moments of `Φ`, proof of Lemma 12.8. -/
theorem exists_weight_moment {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hb : EveryStream φ μ γ fun P ψ => BoundedMean P ψ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun Pr ψ => ∀ ν ∈ Ioc (0 : ℝ) 1,
      ∫⁻ ω, originWeight γ ν (ψ ω) ^ q ∂Pr ≤ ENNReal.ofReal C := by
  obtain ⟨K, hK⟩ := BoundedMoments.proof φ μ hφ hμ γ hγ hb
  have hθ := cellPower_pos hγ
  obtain ⟨C, hC, h⟩ := LocalInverse.proof φ μ hφ hμ γ hγ γ ⟨hγ.1, le_rfl⟩ K (4 / cellPower γ * q)
    (by positivity)
  refine ⟨C, hC, fun Ω _ Pr _ ψ hψ ν hν => ?_⟩
  have hσ : 0 ≤ γ / 2 + localGap γ := by linarith [hγ.1, localGap_pos hγ]
  have hm := (LocalBoundMeasurable.proof ν 1 γ (localGap γ) hν.1 one_pos hσ).1
  have h1 : IsProbabilityMeasure (volume.restrict (closedSquare 0 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, BarrierAsm.volume_closedSquare 0 zero_le_one]; simp⟩
  have hm1 : ∀ f : C(Plane, ℝ), Measurable fun z =>
      localBound ν 1 γ (localGap γ) z f ^ (4 / cellPower γ) := fun f =>
    (hm.comp (measurable_id.prodMk measurable_const)).pow_const _
  have hm2 : Measurable fun a : Ω × Plane =>
      localBound ν 1 γ (localGap γ) a.2 (ψ a.1) ^ (4 / cellPower γ * q) :=
    (hm.comp (measurable_snd.prodMk (hψ.measurable.comp measurable_fst))).pow_const _
  calc ∫⁻ ω, originWeight γ ν (ψ ω) ^ q ∂Pr
      ≤ ∫⁻ ω, (∫⁻ z in closedSquare 0 1,
          localBound ν 1 γ (localGap γ) z (ψ ω) ^ (4 / cellPower γ * q)) ∂Pr := by
        refine lintegral_mono fun ω => ?_
        refine (rpow_lintegral_le (hm1 (ψ ω)).aemeasurable hq).trans (le_of_eq ?_)
        exact lintegral_congr fun z => (ENNReal.rpow_mul _ _ _).symm
    _ = ∫⁻ z in closedSquare 0 1, ∫⁻ ω,
          localBound ν 1 γ (localGap γ) z (ψ ω) ^ (4 / cellPower γ * q) ∂Pr :=
        lintegral_lintegral_swap hm2.aemeasurable
    _ ≤ ∫⁻ _ in closedSquare 0 1, ENNReal.ofReal C :=
        lintegral_mono fun z => h Ω Pr ψ hψ ν hν 1 le_rfl (hK Ω Pr ψ hψ ν hν) z
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end PlanarASD.RandomTime
