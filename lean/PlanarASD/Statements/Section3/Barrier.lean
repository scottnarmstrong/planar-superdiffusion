module

public import PlanarASD.Defs.Trial
public import PlanarASD.Defs.Shells

/-! Proposition 3.3 (barrier), §3.1, with the proof in §8.2 and §8.3. The four parts are about one
explicit pair, that of `PlanarASD.Defs.Trial` with any mollifier `η`. `Barrier.Stmt` is the
proposition as printed, "there are `V` and `q`", and follows from the parts (`Barrier.proof_of`);
Sections 8.4, 11 and 13 use it. `V` and `q` depend on `r` and on the stream, and not on
`ν`, `β`, `ξ`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD

/-- Step `u.ringpos`, §3.1: `ℛ` has positive probability, by Lemma 4.3. The bound does not depend
on the stream. The event is closed in `C(ℝ²)`, hence measurable. -/
def RingPositive.Stmt : Prop :=
  ForModels fun φ μ γ => ∃ p : ℝ, 0 < p ∧ EveryStream φ μ γ fun P ψ =>
    ENNReal.ofReal p ≤ P {ω | ψ ω ∈ ringEvent}

/-- The expected cost (3.8), Proposition 3.3, for the functions `V r f`, `q r f`. The integral
over the ring event is that of a measurable upper bound `G` (`docs/constants.md`, point 4). -/
def HasExpectedCost (φ : Plane → ℝ) (μ : Measure ℝ) (γ α : ℝ) (V : ℝ → C(Plane, ℝ) → Plane → ℝ)
    (q : ℝ → C(Plane, ℝ) → Plane → Plane) : Prop :=
  ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun P ψ => ∀ r : ℝ, IsTriadic r → r ≤ 1 / 27 →
    ∀ ν ∈ band γ r, ∃ G : C(Plane, ℝ) → ℝ≥0∞, Measurable G ∧
      (∀ f ∈ ringEvent, ∫⁻ x, ENNReal.ofReal (costDensity ν f (∇ (V r f)) (q r f) x) ≤ G f) ∧
      ∫⁻ ω in {ω | ψ ω ∈ ringEvent}, G (ψ ω) ∂P ≤ ENNReal.ofReal (C * r ^ excess γ α)

/-- Proposition 3.3(ii), for the functions `V r f`, `q r f`. The event `ℛ'`
is a set `R` of functions, chosen before the stream, `r` and `ν`. It is Borel and depends only on
the increments in `{1/2 ≤ |x| ≤ 3/2}`; the centre `z` of the increments may be any point. -/
def HasLocalBounds (φ : Plane → ℝ) (μ : Measure ℝ) (γ α : ℝ) (V : ℝ → C(Plane, ℝ) → Plane → ℝ)
    (q : ℝ → C(Plane, ℝ) → Plane → Plane) : Prop :=
  ∀ β ∈ Ioo 0 γ, ∀ ξ : ℝ, 0 < ξ → ∃ (C r₀ : ℝ) (R : Set C(Plane, ℝ)), 0 < C ∧ 0 < r₀ ∧
    r₀ ≤ 1 / 27 ∧ R ⊆ ringEvent ∧ MeasurableSet R ∧
    (∀ z, DependsOnInc z {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2} (· ∈ R)) ∧
    (EveryStream φ μ γ fun P ψ => 2⁻¹ * P {ω | ψ ω ∈ ringEvent} ≤ P {ω | ψ ω ∈ R}) ∧
    ∀ f ∈ R, ∀ r : ℝ, IsTriadic r → r ≤ r₀ →
      HasLocalCost γ (excess γ α) β ξ C f r (V r f) (q r f)

/-- The first part of Proposition 3.3: `(V, q)` is a barrier pair. Deterministic. -/
def BarrierValues.Stmt : Prop :=
  ∀ η, IsMollifier η → ∀ r : ℝ, 0 < r → r ≤ 1 / 27 → ∀ f ∈ ringEvent,
    IsBarrierPair (trialV η r f) (trialQ η r f)

/-- The place of the cost in Proposition 3.3: near connected level sets of the stream.
Deterministic. -/
def BarrierPlace.Stmt : Prop :=
  ∀ η, IsMollifier η → ∀ r : ℝ, 0 < r → r ≤ 1 / 27 → ∀ f ∈ ringEvent,
    CostNearContours f r (trialV η r f) (trialQ η r f)

/-- The expected cost (3.8) in Proposition 3.3. -/
def BarrierCost.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ η, IsMollifier η → HasExpectedCost φ μ γ α (trialV η) (trialQ η)

/-- Proposition 3.3(ii): the local bounds on an event `ℛ'`. -/
def BarrierLocal.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ η, IsMollifier η → HasLocalBounds φ μ γ α (trialV η) (trialQ η)

/-- **Proposition 3.3**, §3.1, for one pair of functions `V`, `q` of `(r, ψ)`. -/
def Barrier.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∃ (V : ℝ → C(Plane, ℝ) → Plane → ℝ)
    (q : ℝ → C(Plane, ℝ) → Plane → Plane),
    (∀ r : ℝ, IsTriadic r → r ≤ 1 / 27 → ∀ f ∈ ringEvent,
      IsBarrierPair (V r f) (q r f) ∧ CostNearContours f r (V r f) (q r f)) ∧
    HasExpectedCost φ μ γ α V q ∧ HasLocalBounds φ μ γ α V q

end PlanarASD
