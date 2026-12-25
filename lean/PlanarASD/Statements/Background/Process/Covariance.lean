module

public import PlanarASD.Defs.Exit
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! Scaling and translation of the laws, the environment seen from the particle, independent random
times, and the agreement with the stochastic differential equation for smooth streams. Paper:
Proposition 12.4, §12.1, §1.1. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD

/-- Scaling, Proposition 12.4: the laws of `R⁻¹ X_{ct}` under `𝐏^{ψ,Rx}` are the diffusion of the
stream `(c/R²) ψ(R ·)` with the molecular diffusivity `(c/R²) ν`, for all starting points at once.
The paper has `c = R^{2-γ}`. -/
def DiffusionScale.Stmt : Prop :=
  ∀ (ν R : ℝ) (c : ℝ≥0) (ψ : Plane → ℝ) (P : Kernel Plane Path), 0 < ν → Continuous ψ →
    IsDiffusion ν ψ P → 0 < R → 0 < c →
    IsDiffusion (c / R ^ 2 * ν) (fun x => c / R ^ 2 * ψ (R • x)) (scaleLaw P R c)

/-- Translation (12.12), proof of Proposition 12.4: the laws of `X - a` under `𝐏^{ψ,a+x}` are the
diffusion of the stream `ψ(a + ·) - b`, for every constant `b`. The paper has `b = ψ(a)`. -/
def DiffusionTranslate.Stmt : Prop :=
  ∀ (ν b : ℝ) (a : Plane) (ψ : Plane → ℝ) (P : Kernel Plane Path), 0 < ν → Continuous ψ →
    IsDiffusion ν ψ P → IsDiffusion ν (fun x => ψ (a + x) - b) (translateLaw P a)

/-- **Proposition 12.4 (iii)**, for a random stream with stationary increments: the law of `ψ_x`
does not depend on `x`. (For `x = 0` this contains `ψ(0) = 0`.) The inner integral is measurable in
`ω` up to a null set, because `Q ω` is almost surely a section of the kernel of
`StreamKernelExists.Stmt`. -/
def EnvironmentInvariant.Stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ν : ℝ)
    (ψ : Ω → C(Plane, ℝ)) (Q : Ω → Kernel Plane Path) (G : C(Plane, ℝ) → ℝ≥0∞) (t : ℝ≥0), 0 < ν →
    Measurable ψ → (∀ᵐ ω ∂Pr, IsSublinear (ψ ω)) →
    (∀ x, Pr.map (fun ω => recentre x (ψ ω)) = Pr.map ψ) →
    (∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) → Measurable G →
    ∫⁻ ω, ∫⁻ X, G (recentre (X t) (ψ ω)) ∂(Q ω 0) ∂Pr = ∫⁻ ω, G (ψ ω) ∂Pr

/-- `EnvironmentInvariant.Stmt` at a random time with the law `θ`, independent of the stream and the
particle (§12.1). -/
def RandomEnvironment.Stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (ν : ℝ)
    (ψ : Ω → C(Plane, ℝ)) (Q : Ω → Kernel Plane Path) (G : C(Plane, ℝ) → ℝ≥0∞) (θ : Measure ℝ≥0)
    [IsProbabilityMeasure θ], 0 < ν →
    Measurable ψ → (∀ᵐ ω ∂Pr, IsSublinear (ψ ω)) →
    (∀ x, Pr.map (fun ω => recentre x (ψ ω)) = Pr.map ψ) →
    (∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) → Measurable G →
    ∫⁻ ω, ∫⁻ X, ∫⁻ t, G (recentre (X t) (ψ ω)) ∂θ ∂(Q ω 0) ∂Pr = ∫⁻ ω, G (ψ ω) ∂Pr

/-- Occupation times and independent random times (§12.1, §12.3, proof of Lemma 12.9, §13.6):
Tonelli's theorem on the path space. -/
def OccupationSwap.Stmt : Prop :=
  ∀ (P : Kernel Plane Path), IsMarkovKernel P → ∀ (x : Plane) (θ : Measure ℝ≥0) [SFinite θ]
    (F : ℝ≥0 × Plane → ℝ≥0∞), Measurable F →
    Measurable (fun q : ℝ≥0 × Path => F (q.1, q.2 q.1)) ∧
    ∫⁻ ω, ∫⁻ t, F (t, ω t) ∂θ ∂(P x) = ∫⁻ t, ∫⁻ ω, F (t, ω t) ∂(P x) ∂θ

/-- Agreement with the stochastic differential equation (1.1), §1.1: if `ψ` is `C¹`, then
`∂_t 𝐄 φ(X_t) = 𝐄 (ν Δφ + 𝐟·∇φ)(X_t)` with `𝐟 = -J∇ψ`. With the Markov property this is the
martingale problem of (1.1). No proof of the paper uses it; it shows that `IsDiffusion` is the
particle of (1.1). -/
def DiffusionSmooth.Stmt : Prop :=
  ∀ (ν : ℝ) (ψ φ : Plane → ℝ) (P : Kernel Plane Path) (x : Plane) (t : ℝ≥0), 0 < ν →
    IsSublinear ψ → ContDiff ℝ 1 ψ → IsDiffusion ν ψ P → IsTest univ φ →
    ∫ ω, φ (ω t) ∂(P x) = φ x + ∫ s in Ioc (0 : ℝ) t,
      ∫ ω, (ν * Laplacian.laplacian φ (ω s.toNNReal) +
        ⟪-rot (∇ ψ (ω s.toNNReal)), ∇ φ (ω s.toNNReal)⟫) ∂(P x)

end PlanarASD
