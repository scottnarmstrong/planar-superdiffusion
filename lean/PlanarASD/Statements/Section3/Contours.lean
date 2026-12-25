module

public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.Carried

/-! Propositions 3.4 (scalar), 3.5 (insertion) and 3.6 (equality). -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- Step `u.carried`, §3.1: a carried function is continuous on `B`, and constant on every
connected set in `B` on which the stream is constant, in particular on the components of the level
sets. Deterministic. -/
def CarriedConstant.Stmt : Prop :=
  ∀ (f : C(Plane, ℝ)) (a b : Plane) (U : Plane → ℝ), (∀ i, a i < b i) →
    IsCarried f (closedRect a b) U → ContinuousOn U (closedRect a b) ∧
      ∀ E ⊆ closedRect a b, IsConnected E → (∀ x ∈ E, ∀ y ∈ E, f x = f y) →
        ∀ x ∈ E, ∀ y ∈ E, U x = U y

/-- **Proposition 3.4**: if `ν^b c(ν)` is not bounded, then with positive probability there is a
carried function in `H^s`. The realizations contain a measurable event of positive probability; no
measurable choice of `B` and `U` is claimed (§3.1). One function `U` serves all
`s < s_b = 1 - γ(1-b)/2`. -/
def Scalar.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ b ∈ Ico (0 : ℝ) 1, EveryStream φ μ γ fun {Ω} _ P ψ =>
    (¬ ∃ M : ℝ, ∀ ν ∈ Ioc (0 : ℝ) 1, ν ^ b * meanInv P (fun ω => ψ ω) ν ≤ M) →
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ ∀ ω ∈ E, ∃ a a' U, IsCarriedOn (ψ ω) a a' U ∧
      ∀ s : ℝ, 0 < s → s < 1 - γ * (1 - b) / 2 → MemHs s (closedRect a a') U

/-- **Proposition 3.5**: if there is a carried function in `H^s` with positive probability, then
`D - γ ≤ 2 - 2s`. "With positive probability" is the negation of "almost surely there is no carried
function". The proof uses only this, and no measurability of the event is needed
(`docs/constants.md`, point 10). -/
def Insertion.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ s ∈ Ioo (1 / 2 : ℝ) 1, EveryStream φ μ γ fun P ψ =>
    (¬ ∀ᵐ ω ∂P, ¬ HasCarried s (ψ ω)) → 2 - γ - α - γ ≤ 2 - 2 * s

/-- **Proposition 3.6**: if `F = 0`, then `c` is not bounded on `(0,1]`. -/
def Equality.Stmt : Prop :=
  ForExponents fun φ μ γ α => excess γ α = 0 → EveryStream φ μ γ fun P ψ => ¬ BoundedMean P ψ

end PlanarASD
