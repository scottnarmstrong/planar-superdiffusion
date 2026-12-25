module

public import PlanarASD.Defs.Parameters

/-! The two lower bounds for `c` that the proof of Theorem B (§3.3) cites from Section 8:
Proposition 8.1 and Lemma 8.2. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- **Proposition 8.1**, (3.17): `c(ν) ≥ c₀ ν^{-F/γ}` for `ν ∈ (0,1]`. -/
def LowerBound.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∃ c₀ : ℝ, 0 < c₀ ∧ EveryStream φ μ γ fun P ψ =>
    ∀ ν ∈ Ioc (0 : ℝ) 1, c₀ * ν ^ (-(excess γ α / γ)) ≤ meanInv P (fun ω => ψ ω) ν

/-- **Lemma 8.2**: if `c` is bounded on `(0,1]`, then it is bounded below by a positive constant. -/
def BoundedBelow.Stmt : Prop :=
  ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
    ∃ c : ℝ, 0 < c ∧ EveryStream φ μ γ fun P ψ =>
      ∀ ν ∈ Ioc (0 : ℝ) 1, c ≤ meanInv P (fun ω => ψ ω) ν

end PlanarASD
