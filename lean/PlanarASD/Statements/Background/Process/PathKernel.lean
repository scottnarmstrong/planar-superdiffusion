module

public import PlanarASD.Defs.Exit
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! From transition kernels to laws on continuous paths, and the strong Markov property. Nothing
here concerns the equation. These facts replace the tightness argument of the proof of
Proposition 12.4. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PlanarASD

/-- Kolmogorov's construction with fourth moments that are bounded only locally in time and
depend on the starting point. The conclusion determines `P`: Markov property and one-dimensional
laws. -/
def PathKernelExists.Stmt : Prop :=
  ∀ T : ℝ≥0 → Kernel Plane Plane, (∀ t, IsMarkovKernel (T t)) → T 0 = Kernel.id →
    (∀ s t, T (s + t) = T t ∘ₖ T s) →
    (∀ (x : Plane) (N : ℕ), ∃ M : ℝ≥0, ∀ s h : ℝ≥0, s + h ≤ N →
      ∫⁻ y, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(T h y) ∂(T s x) ≤ M * (h : ℝ≥0∞) ^ (2 : ℝ)) →
    ∃ P : Kernel Plane Path, IsMarkovKernel P ∧ (∀ x t, (P x).map (fun ω => ω t) = T t x) ∧
      ∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
        MeasurableSet B → P x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, P (ω s) B ∂(P x)

/-- The strong Markov property follows from the Markov property at fixed times if
`x ↦ 𝐄^x[f(X_t)]` is continuous for bounded continuous `f` (proof of Proposition 12.4, last
sentence). -/
def StrongMarkovOfFeller.Stmt : Prop :=
  ∀ P : Kernel Plane Path, IsMarkovKernel P →
    (∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
      MeasurableSet B → P x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, P (ω s) B ∂(P x)) →
    (∀ (t : ℝ≥0) (f : Plane →ᵇ ℝ), Continuous fun x => ∫ ω, f (ω t) ∂(P x)) →
    IsStrongMarkov P

end PlanarASD
