module

public import PlanarASD.Defs.Evolution

/-! Lemma 12.3: exits up to a fixed time, uniformly in the stream. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- **Lemma 12.3**, for every stream of `𝒮_{M,β}`; the paper states it for those in
`C_c^∞`, but its proof does not use this. `R` and `h` depend neither on the stream nor on the
starting point. `sup_{s ≤ T} |X_s| ≥ R` is written as `∃ s ≤ T, R ≤ |X_s|`: paths are continuous,
and the set is closed. Inputs: `ExitDecayAtCentre.Stmt`, `ExitLaplace.Stmt`, `ExitChebyshev.Stmt`,
`ResolventComparison.Stmt`. -/
def FixedExit.Stmt : Prop :=
  ∀ (ν M β : ℝ), 0 < ν → 0 ≤ β → β < 1 → ∀ (T : ℝ≥0) (ρ δ η : ℝ), 0 < δ → 0 < η →
    ∃ (R : ℝ) (h : ℝ≥0), 0 < h ∧ ∀ (ψ : Plane → ℝ) (P : Kernel Plane Path), IsSublinearWith M β ψ →
      IsDiffusion ν ψ P → ∀ x : Plane, ‖x‖ ≤ ρ →
        P x {ω | ∃ s ≤ T, R ≤ ‖ω s‖} ≤ ENNReal.ofReal η ∧
        P x {ω | ∃ s ≤ h, δ ≤ ‖ω s - x‖} ≤ ENNReal.ofReal η

end PlanarASD
