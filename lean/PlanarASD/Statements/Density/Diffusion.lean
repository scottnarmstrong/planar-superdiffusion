module

public import PlanarASD.Defs.Exit
public import PlanarASD.Defs.Parameters

/-! Proposition 12.4 (§12.1). The parts for a fixed stream hold for every stream of the class `𝒮`;
that almost every stream belongs to `𝒮` is the statement `StreamSublinear`. The parts
(i) and (ii) are `DiffusionDensity`, `DensityDuality`, `KilledDensity` and `ExitLaplace` in
`Statements/Background/Process/DensityAndExit`. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- Almost every stream belongs to `𝒮`, §12.1; from Lemma 4.2 with `ε < 1 - γ`. -/
def StreamSublinear.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun Pr ψ => ∀ᵐ ω ∂Pr, IsSublinear (ψ ω)

/-- **Proposition 12.4, existence and uniqueness**, for every stream of `𝒮` and every
`ν > 0`. The processes do not explode, because they are laws on `C([0,∞), ℝ²)`. Uniqueness is among
all families of such laws with the Markov property at fixed times. -/
def DiffusionExistsUnique.Stmt : Prop :=
  ∀ (ν : ℝ) (ψ : Plane → ℝ), 0 < ν → IsSublinear ψ →
    ∃ P, IsDiffusion ν ψ P ∧ IsStrongMarkov P ∧ ∀ P', IsDiffusion ν ψ P' → P' = P

/-- **Proposition 12.4 (iv)**. First, for `R > 0` the laws of
`R⁻¹ X_{R^{2-γ}t}` under `𝐏^{ψ,Rx}` are the diffusion of the stream `R^{-γ} ψ(R ·)` with the
diffusivity `ν R^{-γ}`. Second, the laws of `X - a` under `𝐏^{ψ,a+x}` are the diffusion of
`ψ_a`. Both hold for all `x` at once. -/
def DiffusionScaling.Stmt : Prop :=
  ∀ (ν γ : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path), 0 < ν → Continuous ψ → IsDiffusion ν ψ P →
    (∀ R : ℝ, 0 < R → IsDiffusion (ν * R ^ (-γ)) (fun x => R ^ (-γ) * ψ (R • x))
      (scaleLaw P R (R ^ (2 - γ)).toNNReal)) ∧
    ∀ a : Plane, IsDiffusion ν (fun x => ψ (a + x) - ψ a) (translateLaw P a)

/-- **Proposition 12.4 (iii)**, for the streams of the model and every
family of laws which is almost surely the diffusion. -/
def DiffusionEnvironment.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun {Ω} _ Pr ψ => ∀ ν : ℝ, 0 < ν →
    ∀ Q : Ω → Kernel Plane Path, (∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) →
      ∀ (t : ℝ≥0) (G : C(Plane, ℝ) → ℝ≥0∞), Measurable G →
        ∫⁻ ω, ∫⁻ X, G (recentre (X t) (ψ ω)) ∂(Q ω 0) ∂Pr = ∫⁻ ω, G (ψ ω) ∂Pr

/-- The assertions of Proposition 12.4 about one stream `ψ` and one `ν`: existence, uniqueness, and
the parts (i), (ii), (iv); `C` is the constant in the bound of Nash. -/
def IsParticle (C γ ν : ℝ) (ψ : Plane → ℝ) : Prop :=
  ∃ (P : Kernel Plane Path) (p : ℝ → Plane → Plane → ℝ),
    (IsDiffusion ν ψ P ∧ IsStrongMarkov P ∧ ∀ P', IsDiffusion ν ψ P' → P' = P) ∧
    (IsTransitionDensity P p ∧ (∀ t, 0 < t → (∀ x y, p t x y ≤ C / (ν * t)) ∧
        (∀ x, ∫⁻ y, ENNReal.ofReal (p t x y) = 1) ∧ ∀ y, ∫⁻ x, ENNReal.ofReal (p t x y) = 1) ∧
      ∀ P' p', IsDiffusion ν (fun x => -ψ x) P' → IsTransitionDensity P' p' →
        ∀ t, 0 < t → ∀ x y, p t x y = p' t y x) ∧
    (∀ (z : Plane) (l : ℝ), 0 < l →
      (∀ x ∈ openSquare z l, ∃ q, IsKilledDensity ν ψ P (openSquare z l) x q ∧
        ∀ t, 0 < t → ∀ y, q t y ≤ p t x y) ∧
      ∀ lam : ℝ, 0 < lam → ContinuousOn (exitLaplace P (openSquare z l) lam) (openSquare z l) ∧
        IsDirichletSolution ν ψ (openSquare z l) lam (fun _ => lam)
          (fun x => 1 - exitLaplace P (openSquare z l) lam x)) ∧
    (∀ R : ℝ, 0 < R → IsDiffusion (ν * R ^ (-γ)) (fun x => R ^ (-γ) * ψ (R • x))
      (scaleLaw P R (R ^ (2 - γ)).toNNReal)) ∧
    ∀ a : Plane, IsDiffusion ν (fun x => ψ (a + x) - ψ a) (translateLaw P a)

/-- **Proposition 12.4**, as it stands in the paper: one null set of
streams for all `ν`, an absolute constant `C`, and measurable dependence of laws and densities on
the stream and the starting point (through one kernel for all streams of `𝒮`). -/
def Diffusion.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ (ForModels fun φ μ γ => EveryStream φ μ γ fun Pr ψ =>
    ∀ᵐ ω ∂Pr, ∀ ν : ℝ, 0 < ν → IsParticle C γ ν (ψ ω)) ∧
    (∀ ν : ℝ, 0 < ν → ∃ (Q : Kernel (C(Plane, ℝ) × Plane) Path)
      (q : C(Plane, ℝ) × ℝ × Plane × Plane → ℝ), IsStreamKernel ν Q ∧ Measurable q ∧
      ∀ ψ : C(Plane, ℝ), IsSublinear ψ →
        IsTransitionDensity (streamLaw Q ψ) fun t x y => q (ψ, t, x, y)) ∧
    DiffusionEnvironment.Stmt

end PlanarASD
