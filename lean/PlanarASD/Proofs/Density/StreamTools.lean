module

public import PlanarASD.Defs.RandomTime
public import PlanarASD.Defs.Units
public import PlanarASD.Statements.Background.Process.DensityAndExit
public import PlanarASD.Statements.Background.Process.Uniqueness
public import PlanarASD.Statements.Density.Diffusion
public import PlanarASD.Statements.Exits.Units

/-! Tools for the assemblies of §12 and §13: measurability in the stream through the kernel
of `StreamKernelExists` (proof of Proposition 12.4), and the units of scale `n` (§13.1). -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

theorem IsStream.measurable {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {ψ : Ω → C(Plane, ℝ)} (h : IsStream φ μ γ P ψ) :
    Measurable ψ := by
  obtain ⟨W, -, h⟩ := h
  exact h.measurable

theorem measurable_eval_path (t : ℝ≥0) : Measurable fun X : Path => X t :=
  ContinuousMap.measurable_eval t

section Family

variable {Ω : Type} [MeasurableSpace Ω] {Pr : Measure Ω} {ν : ℝ} {ψ : Ω → C(Plane, ℝ)}
  {Q : Ω → Kernel Plane Path}

/-- Every family which is almost surely the diffusion is almost surely a section of one kernel. -/
theorem exists_streamKernel (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hν : 0 < ν) (hs : ∀ᵐ ω ∂Pr, IsSublinear (ψ ω)) (hQ : ∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) :
    ∃ K : Kernel (C(Plane, ℝ) × Plane) Path, IsStreamKernel ν K ∧
      ∀ᵐ ω ∂Pr, ∀ x, Q ω x = K (ψ ω, x) := by
  obtain ⟨K, hK⟩ := hK ν hν
  refine ⟨K, hK, ?_⟩
  filter_upwards [hs, hQ] with ω h1 h2 x
  rw [hU ν _ _ _ hν (ψ ω).continuous h2 (hK.isDiffusion _ h1)]
  rfl

/-- Expectations over the path are measurable in the stream. -/
theorem aemeasurable_lintegral (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hν : 0 < ν) (hψ : Measurable ψ) (hs : ∀ᵐ ω ∂Pr, IsSublinear (ψ ω))
    (hQ : ∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) {F : Ω × Path → ℝ≥0∞} (hF : Measurable F)
    (y : Plane) : AEMeasurable (fun ω => ∫⁻ X, F (ω, X) ∂(Q ω y)) Pr := by
  obtain ⟨K, hK, hKQ⟩ := exists_streamKernel hK hU hν hs hQ
  have := hK.isMarkovKernel
  have hc : Measurable fun ω => (ψ ω, y) := hψ.prodMk measurable_const
  refine ⟨fun ω => ∫⁻ X, F (ω, X) ∂(K.comap _ hc ω), Measurable.lintegral_kernel_prod_right hF, ?_⟩
  filter_upwards [hKQ] with ω h
  simp only [Kernel.comap_apply, h y]

/-- Probabilities of events that may depend on the stream are measurable in the stream. -/
theorem aemeasurable_prob (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hν : 0 < ν) (hψ : Measurable ψ) (hs : ∀ᵐ ω ∂Pr, IsSublinear (ψ ω))
    (hQ : ∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) {E : Set (Ω × Path)} (hE : MeasurableSet E)
    (y : Plane) : AEMeasurable (fun ω => Q ω y {X | (ω, X) ∈ E}) Pr := by
  have h := aemeasurable_lintegral hK hU hν hψ hs hQ (measurable_const.indicator hE
    (f := fun _ => (1 : ℝ≥0∞))) y
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  have hm : MeasurableSet {X | (ω, X) ∈ E} := measurable_prodMk_left hE
  change ∫⁻ X, E.indicator (fun _ => (1 : ℝ≥0∞)) (ω, X) ∂(Q ω y) = Q ω y {X | (ω, X) ∈ E}
  rw [← lintegral_indicator_one hm]
  rfl

/-- The transition densities of a family of diffusions, Proposition 12.4. -/
theorem exists_particleFamily (hE : DiffusionDensity.Stmt) (hν : 0 < ν)
    (hs : ∀ᵐ ω ∂Pr, IsSublinear (ψ ω)) (hQ : ∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) :
    ∃ p, IsParticleFamily Pr ν ψ Q p := by
  classical
  obtain ⟨_, _, hE⟩ := hE
  have hex : ∀ ω, ∃ p, IsSublinear (ψ ω) → IsDiffusion ν (ψ ω) (Q ω) →
      IsTransitionDensity (Q ω) p := fun ω => by
    by_cases h : IsSublinear (ψ ω) ∧ IsDiffusion ν (ψ ω) (Q ω)
    · obtain ⟨p, hp, -⟩ := hE ν _ _ hν h.1 h.2
      exact ⟨p, fun _ _ => hp⟩
    · exact ⟨fun _ _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose p hp using hex
  refine ⟨p, ?_⟩
  filter_upwards [hs, hQ] with ω h1 h2 using ⟨h2, hp ω h1 h2⟩

/-- Joint measurability in the stream and the time. -/
theorem measurable_streamProb {K : Kernel (C(Plane, ℝ) × Plane) Path} [IsMarkovKernel K]
    (hψ : Measurable ψ) {B : Set Plane} (hB : MeasurableSet B) (y : Plane) :
    Measurable fun a : Ω × ℝ => K (ψ a.1, y) {X | X a.2.toNNReal ∈ B} := by
  have hev : Measurable fun q : (Ω × ℝ) × Path => q.2 q.1.2.toNNReal := by
    have h : Continuous fun a : Path × ℝ≥0 => a.1 a.2 := continuous_eval
    exact h.measurable.comp (measurable_snd.prodMk
      (measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)))
  have hc : Measurable fun a : Ω × ℝ => (ψ a.1, y) :=
    (hψ.comp measurable_fst).prodMk measurable_const
  exact Kernel.measurable_kernel_prodMk_left (κ := K.comap _ hc) (hev hB)

/-- Occupation times are measurable in the stream. -/
theorem aemeasurable_occupation (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hν : 0 < ν) (hψ : Measurable ψ) (hs : ∀ᵐ ω ∂Pr, IsSublinear (ψ ω))
    (hQ : ∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) {B : Set Plane} (hB : MeasurableSet B)
    (I : Set ℝ) (y : Plane) :
    AEMeasurable (fun ω => ∫⁻ s in I, Q ω y {X | X s.toNNReal ∈ B}) Pr := by
  obtain ⟨K, hK, hKQ⟩ := exists_streamKernel hK hU hν hs hQ
  have := hK.isMarkovKernel
  refine ⟨fun ω => ∫⁻ s in I, K (ψ ω, y) {X | X s.toNNReal ∈ B},
    (measurable_streamProb hψ hB y).lintegral_prod_right', ?_⟩
  filter_upwards [hKQ] with ω h
  simp only [h y]

end Family

/-- The event `sup_{s ≤ T} |X_s - y| ≥ ρ` is closed. -/
theorem isClosed_reaches (y : Plane) (ρ : ℝ) (T : ℝ≥0) : IsClosed (reaches y ρ T) := by
  have hc : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
  have : (reaches y ρ T)ᶜ = {X : Path | MapsTo X (Iic T) (Metric.ball y ρ)} := by
    ext X
    simp only [reaches, mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_le, MapsTo, mem_Iic,
      Metric.mem_ball, dist_eq_norm]
  rw [← isOpen_compl_iff, this]
  exact ContinuousMap.isOpen_setOfPred_mapsTo hc Metric.isOpen_ball

theorem measurableSet_reaches (y : Plane) (ρ : ℝ) (T : ℝ≥0) : MeasurableSet (reaches y ρ T) :=
  (isClosed_reaches y ρ T).measurableSet

/-! ## The units of scale `n` -/

/-- The path in the units of §13.1: `t ↦ R⁻¹ (X_{R^{2-γ} t} - z)`. -/
@[expose] noncomputable def rebasePath (γ : ℝ) (z : Plane) (R : ℝ) (X : Path) : Path :=
  scalePath R (R ^ (2 - γ)).toNNReal (translatePath z X)

theorem rebasePath_apply (γ : ℝ) (z : Plane) (R : ℝ) (X : Path) (t : ℝ≥0) :
    rebasePath γ z R X t = R⁻¹ • (X ((R ^ (2 - γ)).toNNReal * t) - z) := rfl

theorem measurable_rebasePath (γ : ℝ) (z : Plane) (R : ℝ) : Measurable (rebasePath γ z R) :=
  (measurable_scalePath _ _).comp (measurable_translatePath z)

theorem rebaseLaw_apply (γ : ℝ) (z : Plane) (R : ℝ) (P : Kernel Plane Path) (x : Plane) :
    rebaseLaw γ z R P x = (P (z + R • x)).map (rebasePath γ z R) := by
  rw [rebaseLaw, scaleLaw, translateLaw, Kernel.map_apply _ (measurable_scalePath _ _),
    Kernel.comap_apply, Kernel.map_apply _ (measurable_translatePath z), Kernel.comap_apply,
    Measure.map_map (measurable_scalePath _ _) (measurable_translatePath z)]
  rfl

/-- The particle in the units of scale `n` is a diffusion, proof of Proposition 12.4 and §13.1. -/
theorem IsDiffusion.rebase (h : DiffusionScaling.Stmt) {ν γ R : ℝ} {f : C(Plane, ℝ)}
    {P : Kernel Plane Path} (hν : 0 < ν) (hR : 0 < R) (z : Plane) (hP : IsDiffusion ν f P) :
    IsDiffusion (ν * R ^ (-γ)) (rebase γ z R f) (rebaseLaw γ z R P) := by
  have h1 := (h ν γ f P hν f.continuous hP).2 z
  have hc : Continuous fun x => f (z + x) - f z := by fun_prop
  exact (h ν γ _ _ hν hc h1).1 R hR

/-- A probability in the units of scale `n` is a probability for the original particle. -/
theorem rebaseLaw_zero {γ : ℝ} (z : Plane) (R : ℝ) (P : Kernel Plane Path) {E : Set Path}
    (hE : MeasurableSet E) : rebaseLaw γ z R P 0 E = P z (rebasePath γ z R ⁻¹' E) := by
  rw [rebaseLaw_apply, smul_zero, add_zero, Measure.map_apply (measurable_rebasePath γ z R) hE]

/-- The bound of an averaged probability in the units of scale `n`, for the original particle. -/
theorem MeanProbLE.of_rebase (h : DiffusionScaling.Stmt) {Ω : Type} [MeasurableSpace Ω]
    {Pr : Measure Ω} {ν γ R : ℝ} {ψ : Ω → C(Plane, ℝ)} {b : ℝ≥0∞} {E E' : Set Path}
    (hν : 0 < ν) (hR : 0 < R) (z : Plane) (hE' : MeasurableSet E')
    (hE : E = rebasePath γ z R ⁻¹' E')
    (H : MeanProbLE Pr (ν * R ^ (-γ)) (fun ω => PlanarASD.rebase γ z R (ψ ω)) 0 (fun _ => E') b) :
    MeanProbLE Pr ν ψ z (fun _ => E) b := by
  intro Q hQ
  have h1 := H (fun ω => rebaseLaw γ z R (Q ω)) (by
    filter_upwards [hQ] with ω hω using hω.rebase h hν hR z)
  simpa only [rebaseLaw_zero z R _ hE', ← hE] using h1

end PlanarASD
