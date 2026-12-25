module

public import PlanarASD.Defs.Exit
public import Mathlib.Probability.Kernel.Invariance

/-! Densities, conservation, duality, the bound of Nash, the killed particle and the Laplace
transform of the exit time. Paper: §12.1, Proposition 12.4. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- **Proposition 12.4 (i)**, without the duality: a continuous density, conservation
in both variables, and the bound of Nash (12.9), §12.1, with an absolute constant. -/
def DiffusionDensity.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ν : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path), 0 < ν → IsSublinear ψ →
    IsDiffusion ν ψ P → ∃ p, IsTransitionDensity P p ∧ ∀ t, 0 < t →
      (∀ x y, p t x y ≤ C / (ν * t)) ∧ (∀ x, ∫⁻ y, ENNReal.ofReal (p t x y) = 1) ∧
      ∀ y, ∫⁻ x, ENNReal.ofReal (p t x y) = 1

/-- Duality (12.8), §12.1, Proposition 12.4: `p_t^ψ(x,y) = p_t^{-ψ}(y,x)`. -/
def DensityDuality.Stmt : Prop :=
  ∀ (ν : ℝ) (ψ : Plane → ℝ) (P P' : Kernel Plane Path) (p p' : ℝ → Plane → Plane → ℝ), 0 < ν →
    IsSublinear ψ → IsDiffusion ν ψ P → IsDiffusion ν (fun x => -ψ x) P' →
    IsTransitionDensity P p → IsTransitionDensity P' p' →
    ∀ t, 0 < t → ∀ x y, p t x y = p' t y x

/-- The equation of Chapman and Kolmogorov at every point (used in §12.1, in the proof of
Lemma 12.9 and in §13.6). The integrand is a bounded function times a probability density. -/
def DensityChapmanKolmogorov.Stmt : Prop :=
  ∀ (ν : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) (p : ℝ → Plane → Plane → ℝ), 0 < ν →
    IsSublinear ψ → IsDiffusion ν ψ P → IsTransitionDensity P p →
    ∀ s t, 0 < s → 0 < t → ∀ x y, p (s + t) x y = ∫ v, p s x v * p t v y

/-- Lebesgue measure is invariant, §1.1. -/
def DiffusionInvariant.Stmt : Prop :=
  ∀ (ν : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path), 0 < ν → IsSublinear ψ → IsDiffusion ν ψ P →
    ∀ t : ℝ≥0, Kernel.Invariant (P.map (fun ω : Path => ω t)) (volume : Measure Plane)

/-- **Proposition 12.4 (ii)**: the density of the killed particle is at most `p_t(x, ·)` and solves
the equation of the stream `-ψ`. -/
def KilledDensity.Stmt : Prop :=
  ∀ (ν l : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) (p : ℝ → Plane → Plane → ℝ) (z x : Plane),
    0 < ν → IsSublinear ψ → IsDiffusion ν ψ P → IsTransitionDensity P p → 0 < l →
    x ∈ openSquare z l → ∃ q, IsKilledDensity ν ψ P (openSquare z l) x q ∧
      ∀ t, 0 < t → ∀ y, q t y ≤ p t x y

/-- (12.6), §12.1, and the last sentence of Proposition 12.4: `w(x) = 𝐄^x[e^{-λτ}]` is continuous
in the square, `0 ≤ w ≤ 1`, `w = 1 - λ R_λ 1`, and `𝓛_ν w = λ w` with `1 - w ∈ H¹₀`; the equation is
written for `1 - w`. -/
def ExitLaplace.Stmt : Prop :=
  ∀ (ν l lam : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) (z : Plane), 0 < ν → Continuous ψ →
    IsDiffusion ν ψ P → 0 < l → 0 < lam →
    ContinuousOn (exitLaplace P (openSquare z l) lam) (openSquare z l) ∧
    (∀ x, 0 ≤ exitLaplace P (openSquare z l) lam x ∧ exitLaplace P (openSquare z l) lam x ≤ 1) ∧
    (∀ x, exitLaplace P (openSquare z l) lam x =
      1 - lam * killedResolvent P (openSquare z l) lam (fun _ => 1) x) ∧
    IsDirichletSolution ν ψ (openSquare z l) lam (fun _ => lam)
      (fun x => 1 - exitLaplace P (openSquare z l) lam x)

/-- (12.7), §12.1: `𝐏^x[τ_U ≤ t] ≤ e 𝐄^x[e^{-τ_U/t}]`. No equation is used. -/
def ExitChebyshev.Stmt : Prop :=
  ∀ (P : Kernel Plane Path), IsMarkovKernel P → ∀ U : Set Plane, IsOpen U → ∀ t : ℝ≥0, 0 < t →
    ∀ x, P x {ω | exitTime U ω ≤ t} ≤ ENNReal.ofReal (Real.exp 1 * exitLaplace P U (t : ℝ)⁻¹ x)

end PlanarASD
