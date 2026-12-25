module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Background.Process.Covariance
public import PlanarASD.Statements.Background.Process.DensityAndExit
public import PlanarASD.Statements.Background.Process.KilledProcess
public import PlanarASD.Statements.Background.Process.PathKernel
public import PlanarASD.Statements.Background.Process.TransitionKernels
public import PlanarASD.Statements.Background.Process.Uniqueness
public import PlanarASD.Statements.Density.Diffusion

/-! The assembly of Proposition 12.4, from the background statements on the process and two
statements of §4 (growth and stationarity of the stream). Every theorem here is
conditional: its hypotheses are statements by name. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PlanarASD

/-- §12.1: Lemma 4.2 with `ε = (1 - γ) / 2`. -/
theorem StreamSublinear.proof_of (h : StreamGrowth.Stmt) : StreamSublinear.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ
  obtain ⟨A, -, -, hA⟩ := h φ μ hφ hμ γ hγ Ω P ψ hψ ((1 - γ) / 2) (by linarith [hγ.2])
  filter_upwards [hA] with ω hω
  exact ⟨A ω, γ + (1 - γ) / 2, by linarith [hγ.1, hγ.2], by linarith [hγ.2],
    (ψ ω).continuous, hω⟩

/-- Existence of the diffusion, from the limit over large squares, Kolmogorov's construction, the
strong Markov property and the generator of the limit. -/
theorem DiffusionExists.proof_of (hT : TransitionKernelsExist.Stmt) (hP : PathKernelExists.Stmt)
    (hS : StrongMarkovOfFeller.Stmt) (hK : KilledGenerator.Stmt) : DiffusionExists.Stmt := by
  intro ν ψ hν hψ
  obtain ⟨T, hlim, hmk, h0, hadd, hfel, hmom⟩ := hT ν ψ hν hψ
  obtain ⟨P, hPmk, hmarg, hmarkov⟩ := hP T hmk h0 hadd hmom
  have hev : ∀ t : ℝ≥0, Measurable fun ω : Path => ω t := fun t => ContinuousMap.measurable_eval t
  have hstart : ∀ x, ∀ᵐ ω ∂(P x), ω 0 = x := by
    intro x
    have h : ∀ᵐ y ∂((P x).map fun ω => ω 0), y = x := by
      rw [hmarg x 0, h0, Kernel.id_apply]
      exact (ae_dirac_iff (measurableSet_singleton x)).2 rfl
    exact ae_of_ae_map (hev 0).aemeasurable h
  refine ⟨P, ⟨hPmk, hstart, hmarkov, hK ν ψ T P hν hψ hlim hPmk hstart hmarkov hmarg⟩,
    hS P hPmk hmarkov fun t f => ?_⟩
  have h : (fun x => ∫ ω, f (ω t) ∂(P x)) = fun x => ∫ y, f y ∂(T t x) := by
    funext x
    rw [← hmarg x t, integral_map (hev t).aemeasurable f.continuous.aestronglyMeasurable]
  rw [h]
  exact hfel t f

theorem IsSublinear.continuous {ψ : Plane → ℝ} (h : IsSublinear ψ) : Continuous ψ := by
  obtain ⟨M, β, -, -, h⟩ := h
  exact h.1

/-- Existence and uniqueness, Proposition 12.4, §12.1. -/
theorem DiffusionExistsUnique.proof_of (hE : DiffusionExists.Stmt) (hU : DiffusionUnique.Stmt) :
    DiffusionExistsUnique.Stmt := by
  intro ν ψ hν hψ
  obtain ⟨P, hP, hs⟩ := hE ν ψ hν hψ
  exact ⟨P, hP, hs, fun P' hP' => hU ν ψ P' P hν hψ.continuous hP' hP⟩

/-- Part (iv), proof of Proposition 12.4: `c = R^{2-γ}`, so that `c / R² = R^{-γ}`. -/
theorem DiffusionScaling.proof_of (hs : DiffusionScale.Stmt) (ht : DiffusionTranslate.Stmt) :
    DiffusionScaling.Stmt := by
  intro ν γ ψ P hν hψ hP
  refine ⟨fun R hR => ?_, fun a => ht ν (ψ a) a ψ P hν hψ hP⟩
  have hc : 0 < R ^ (2 - γ) := Real.rpow_pos_of_pos hR _
  have h := hs ν R (R ^ (2 - γ)).toNNReal ψ P hν hψ hP hR (Real.toNNReal_pos.2 hc)
  have he : R ^ (2 - γ) / R ^ 2 = R ^ (-γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hR]
    congr 1
    push_cast
    ring
  rw [Real.coe_toNNReal _ hc.le, he] at h
  rwa [mul_comm ν]

/-- The operation `ψ ↦ ψ_z` of Proposition 12.4 is that of (10.7) with `r = 1`. -/
theorem rebase_one (γ : ℝ) (z : Plane) (f : C(Plane, ℝ)) : rebase γ z 1 f = recentre z f := by
  ext x
  simp [rebase, recentre]

/-- Part (iii) for the streams of the model: they have stationary increments. -/
theorem DiffusionEnvironment.proof_of (hE : EnvironmentInvariant.Stmt) (hI : StreamInvariance.Stmt)
    (hS : StreamSublinear.Stmt) : DiffusionEnvironment.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ ν hν Q hQ t G hG
  have hm : Measurable ψ := by
    obtain ⟨W, -, h⟩ := hψ
    exact h.measurable
  refine hE P ν ψ Q G t hν hm (hS φ μ hφ hμ γ hγ Ω P ψ hψ) (fun x => ?_) hQ hG
  simpa only [zpow_zero, rebase_one] using (hI φ μ hφ hμ γ hγ Ω P ψ hψ).1 x 0

/-- **Proposition 12.4** from its parts. -/
theorem Diffusion.proof_of (hS : StreamSublinear.Stmt) (hE : DiffusionExistsUnique.Stmt)
    (hD : DiffusionDensity.Stmt) (hdual : DensityDuality.Stmt) (hkill : KilledDensity.Stmt)
    (hlap : ExitLaplace.Stmt) (hscale : DiffusionScaling.Stmt) (hQ : StreamKernelExists.Stmt)
    (hq : DensityMeasurable.Stmt) (henv : DiffusionEnvironment.Stmt) : Diffusion.Stmt := by
  obtain ⟨C, hC, hD⟩ := hD
  refine ⟨C, hC, ?_, fun ν hν => ?_, henv⟩
  · intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ
    filter_upwards [hS φ μ hφ hμ γ hγ Ω P ψ hψ] with ω hω ν hν
    obtain ⟨L, hL, hs, hu⟩ := hE ν (ψ ω) hν hω
    obtain ⟨p, hp, hb⟩ := hD ν (ψ ω) L hν hω hL
    refine ⟨L, p, ⟨hL, hs, hu⟩, ⟨hp, hb, fun P' p' hP' hp' =>
      hdual ν (ψ ω) L P' p p' hν hω hL hP' hp hp'⟩, fun z l hl => ⟨fun x hx =>
      hkill ν l (ψ ω) L p z x hν hω hL hp hl hx, fun lam hlam => ?_⟩,
      hscale ν γ (ψ ω) L hν hω.continuous hL⟩
    have h := hlap ν l lam (ψ ω) L z hν hω.continuous hL hl hlam
    exact ⟨h.1, h.2.2.2⟩
  · obtain ⟨Q, hQ⟩ := hQ ν hν
    obtain ⟨q, hqm, hq⟩ := hq ν Q hν hQ
    exact ⟨Q, q, hQ, hqm, hq⟩

end PlanarASD
