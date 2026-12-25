module

public import PlanarASD.Defs.Exit

/-! Uniqueness and measurable dependence on the stream and the starting point. Paper: §12.1,
Proposition 12.4. The space `C(ℝ²)` has the compact-open topology and its Borel σ-algebra. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory

namespace PlanarASD

/-- Uniqueness, §12.1, among all families of laws on continuous paths. The growth of `ψ` is
not used, and only the Markov property at fixed times is. -/
def DiffusionUnique.Stmt : Prop :=
  ∀ (ν : ℝ) (ψ : Plane → ℝ) (P P' : Kernel Plane Path), 0 < ν → Continuous ψ →
    IsDiffusion ν ψ P → IsDiffusion ν ψ P' → P = P'

/-- The class `𝒮` is a Borel set of `C(ℝ²)`. -/
def SublinearMeasurable.Stmt : Prop :=
  MeasurableSet {ψ : C(Plane, ℝ) | IsSublinear ψ}

/-- The laws depend measurably on the stream and the starting point, Proposition 12.4: one kernel
for all streams of the class `𝒮`. By `DiffusionUnique.Stmt` every family of diffusions is a section
of it, which gives the measurability of all expectations over the stream. -/
def StreamKernelExists.Stmt : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ Q, IsStreamKernel ν Q

/-- The densities depend measurably on `(ψ, t, x, y)`, Proposition 12.4. -/
def DensityMeasurable.Stmt : Prop :=
  ∀ (ν : ℝ) (Q : Kernel (C(Plane, ℝ) × Plane) Path), 0 < ν → IsStreamKernel ν Q →
    ∃ q : C(Plane, ℝ) × ℝ × Plane × Plane → ℝ, Measurable q ∧
      ∀ ψ : C(Plane, ℝ), IsSublinear ψ →
        IsTransitionDensity (streamLaw Q ψ) fun t x y => q (ψ, t, x, y)

end PlanarASD
