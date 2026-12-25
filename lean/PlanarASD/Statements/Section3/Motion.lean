module

public import PlanarASD.Defs.Motion
public import PlanarASD.Defs.Parameters

/-! Proposition 3.7 (motion), with `z = walkExponent γ α`. Every statement is about every
family of laws which is the diffusion; that there is exactly one is Proposition 12.4. Times are in
`[0,∞)`, real lengths and times are written as powers of `t`. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- The conclusion of Theorem D, for the parameters `φ`, `μ`, `γ`. That it is word for
word the conclusion of `TheoremD.Stmt` is checked by Lean in the deduction of Theorem D. -/
def SharpLaw (φ : Plane → ℝ) (μ : Measure ℝ) (γ : ℝ) : Prop :=
  (EveryStream φ μ γ fun Pr ψ => ∀ᵐ ω ∂Pr, ∀ ν : ℝ, 0 < ν → ∃! P, IsDiffusion ν (ψ ω) P) ∧
  (∀ p q : ℝ, 0 < p → 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ =>
    ∀ (ν : ℝ) (t : ℝ≥0), 0 < ν → ν ^ ((2 - γ) / γ) ≤ t →
      ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 1 ≤ A ω) ∧
        ∫⁻ ω, ENNReal.ofReal (A ω ^ q) ∂Pr ≤ ENNReal.ofReal C ∧
        ∀ᵐ ω ∂Pr, ∀ P, IsDiffusion ν (ψ ω) P →
          ENNReal.ofReal ((A ω)⁻¹ * (t : ℝ) ^ (1 / (2 - γ))) ≤ spread P p t ∧
          spread P p t ≤ maximal P p t ∧
          maximal P p t ≤ ENNReal.ofReal (A ω * (t : ℝ) ^ (1 / (2 - γ)))) ∧
  ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ =>
    ∀ (ν : ℝ) (t : ℝ≥0), 0 < ν → ν ^ ((2 - γ) / γ) ≤ t →
      ∀ P : Ω → Kernel Plane Path, (∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (P ω)) →
        AEMeasurable (fun ω => ∫⁻ path, ‖path t‖ₑ ^ 2 ∂(P ω 0)) Pr ∧
        ENNReal.ofReal (C⁻¹ * (t : ℝ) ^ (2 / (2 - γ))) ≤
          ∫⁻ ω, ∫⁻ path, ‖path t‖ₑ ^ 2 ∂(P ω 0) ∂Pr ∧
        ∫⁻ ω, ∫⁻ path, ‖path t‖ₑ ^ 2 ∂(P ω 0) ∂Pr ≤
          ENNReal.ofReal (C * (t : ℝ) ^ (2 / (2 - γ)))

/-- **Proposition 3.7 (i)**: the sharp law if `c` is bounded. The function `c` depends only on the
parameters, and so the hypothesis is about every stream; the constants of the conclusion may depend
on its bound. -/
def MotionSharp.Stmt : Prop :=
  ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) → SharpLaw φ μ γ

/-- **Proposition 3.7 (ii)**, (3.12). One null set serves all `p`, and the threshold of the first
bound does not depend on `p`. The event `sup_{s ≤ t} |X_s - y| ≥ d` is written as
`∃ s ≤ t, d ≤ |X_s - y|` (paths are continuous); it is closed. -/
def MotionExit.Stmt : Prop :=
  ForExponents fun φ μ γ α => EveryStream φ μ γ fun P ψ => ∀ ν ε : ℝ, 0 < ν → 0 < ε →
    ∀ᵐ ω ∂P, ∀ L, IsDiffusion ν (ψ ω) L →
      (∀ᶠ t : ℝ≥0 in atTop, ∀ y : Plane, ‖y‖ ≤ (t : ℝ) ^ (1 / walkExponent γ α) →
        L y {x | ∃ s ≤ t, (t : ℝ) ^ (1 / walkExponent γ α + ε) ≤ ‖x s - y‖} ≤
          ENNReal.ofReal (t : ℝ)⁻¹) ∧
      ∀ p : ℝ, 0 < p → ∀ᶠ t : ℝ≥0 in atTop,
        maximal L p t ≤ ENNReal.ofReal ((t : ℝ) ^ (1 / walkExponent γ α + ε))

/-- **Proposition 3.7 (iii)**, (3.13). The proof gives a deterministic `κ`, which stands before the
stream (`docs/constants.md`, point 11). -/
def MotionSpread.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ν ε : ℝ, 0 < ν → 0 < ε → ∃ κ : ℝ, 0 < κ ∧
    EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P, ∀ L, IsDiffusion ν (ψ ω) L →
      ∀ᶠ t : ℝ≥0 in atTop, ∀ y : Plane,
        L 0 {x | ‖x t - y‖ ≤ (t : ℝ) ^ (1 / walkExponent γ α - ε)} ≤
          ENNReal.ofReal ((t : ℝ) ^ (-κ))

/-- **Proposition 3.7, the occupation time**, (3.14). The expectation over the stream is that of a
measurable upper bound `G`: almost surely `G` bounds the occupation time of every family which is
the diffusion. In `(s, x)` the event is closed. -/
def MotionOccupation.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ν ε : ℝ, 0 < ν → 0 < ε → ∃ C : ℝ, 0 < C ∧
    EveryStream φ μ γ fun {Ω} _ P ψ => ∀ T ρ : ℝ, 1 ≤ T → 1 ≤ ρ →
      ρ ≤ T ^ (1 / walkExponent γ α) → ∃ G : Ω → ℝ≥0∞, Measurable G ∧
        (∀ᵐ ω ∂P, ∀ L, IsDiffusion ν (ψ ω) L →
          ∫⁻ s in Icc T (4 * T), L 0 {x | ‖x s.toNNReal‖ ≤ ρ} ≤ G ω) ∧
        ∫⁻ ω, G ω ∂P ≤ ENNReal.ofReal (C * ρ ^ 2 * T ^ (1 - 2 / walkExponent γ α + ε))

end PlanarASD
