module

public import PlanarASD.Defs.Evolution

/-! The process killed at the exit from a square has the Dirichlet semigroup of the square. Paper:
§12.1, Definition 12.1, proof of Proposition 12.4. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace PlanarASD

/-- A continuous Markov family whose transition kernels are the limits over large squares has the
generator `𝓛_ν` (proof of Proposition 12.4). The paper uses potentials outside the square;
the proof here does not. -/
def KilledGenerator.Stmt : Prop :=
  ∀ (ν : ℝ) (ψ : Plane → ℝ) (T : ℝ≥0 → Kernel Plane Plane) (P : Kernel Plane Path), 0 < ν →
    IsSublinear ψ → IsSquareLimit ν ψ T → IsMarkovKernel P → (∀ x, ∀ᵐ ω ∂(P x), ω 0 = x) →
    (∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
      MeasurableSet B → P x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, P (ω s) B ∂(P x)) →
    (∀ x t, (P x).map (fun ω => ω t) = T t x) → HasGenerator ν ψ P

/-- The Laplace form of Definition 12.1 in `IsDiffusion` and the time form of the paper agree. The
Markov property is not needed. -/
def GeneratorTimeForm.Stmt : Prop :=
  ∀ (ν : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path), 0 < ν → Continuous ψ → IsMarkovKernel P →
    (∀ x, ∀ᵐ ω ∂(P x), ω 0 = x) → (HasGenerator ν ψ P ↔ HasGeneratorTime ν ψ P)

end PlanarASD
