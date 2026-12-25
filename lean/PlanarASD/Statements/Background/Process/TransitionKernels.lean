module

public import PlanarASD.Defs.Exit
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! The limit over large squares, and the existence of the diffusion. Paper: §12.1, proof of
Lemma 12.3, Proposition 12.4. The route here does not use smooth streams. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PlanarASD

/-- The kernels `T_t = lim 𝖳_t^{(-m,m)²}`, (12.5), for a stream of the class `𝒮`: total mass
one (no explosion, §12.1), semigroup, Feller property, and the fourth moments that
`PathKernelExists.Stmt` asks for. The mass and the moments come from `ExitDecayAtCentre.Stmt`, the
monotone limit from `EvolutionComparison.Stmt`, the continuity from `InteriorHolder.Stmt`. -/
def TransitionKernelsExist.Stmt : Prop :=
  ∀ (ν : ℝ) (ψ : Plane → ℝ), 0 < ν → IsSublinear ψ →
    ∃ T : ℝ≥0 → Kernel Plane Plane, IsSquareLimit ν ψ T ∧ (∀ t, IsMarkovKernel (T t)) ∧
      T 0 = Kernel.id ∧ (∀ s t, T (s + t) = T t ∘ₖ T s) ∧
      (∀ (t : ℝ≥0) (f : Plane →ᵇ ℝ), Continuous fun x => ∫ y, f y ∂(T t x)) ∧
      ∀ (x : Plane) (N : ℕ), ∃ M : ℝ≥0, ∀ s h : ℝ≥0, s + h ≤ N →
        ∫⁻ y, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(T h y) ∂(T s x) ≤ M * (h : ℝ≥0∞) ^ (2 : ℝ)

/-- Existence, Proposition 12.4, for every stream of the class `𝒮`, with the strong Markov property.
That there is no explosion is part of the path space. The statement follows from
`TransitionKernelsExist.Stmt`, `PathKernelExists.Stmt`, `StrongMarkovOfFeller.Stmt` and
`KilledGenerator.Stmt`. -/
def DiffusionExists.Stmt : Prop :=
  ∀ (ν : ℝ) (ψ : Plane → ℝ), 0 < ν → IsSublinear ψ →
    ∃ P, IsDiffusion ν ψ P ∧ IsStrongMarkov P

end PlanarASD
