module

public import PlanarASD.Defs.Groups

/-! The steps of Proposition 7.1, §7.2. The proposition is in
`Statements/Crossings/Quasi.lean`. The steps `u.ergodic` and `u.unicoherent` need no statement here:
Corollary 1.1 is assembled from `StreamInvariance`, `SeparatingComponent` and the counts. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace PlanarASD

/-- Step `u.onescale`, proof of Proposition 7.1: `θ(δ) → 0`. The condition on `k` says that some
`β < γ` has `(k-1)β > 1`. The event is closed in `C(ℝ²)`. By the law of the stream the bound holds
for all `y` and all triadic `s`. Inputs: `StreamHolder`, `StreamInvariance`, `StreamSupport`. -/
def OneScale.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ k : ℕ, 1 < (k - 1) * γ → ∀ ε : ℝ, 0 < ε →
    ∃ δ ∈ Ioo (0 : ℝ) (1 / (k + 1)), EveryStream φ μ γ fun P ψ =>
      ∀ (y : Plane) (s : ℝ), IsTriadic s →
        MeasurableSet (alignedLevel k δ y s) ∧ P {ω | ψ ω ∈ alignedLevel k δ y s} ≤ ENNReal.ofReal ε

/-- "Many scales", proof of Proposition 7.1: almost surely, for all large `n`, no point
`y = 3^{-n} m` of the grid in the disk of radius `R` has the property `ℒ_δ(y, 3^{-j})` for all
`j ∈ [n/3, 2n/3]`. Inputs: `OneScale`, `ProductAnnuli` with `a = 1`; the lemma of Borel and
Cantelli. -/
def ManyScales.Stmt : Prop :=
  ForModels fun φ μ γ => ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ 2 ≤ k ∧ EveryStream φ μ γ fun P ψ =>
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : Fin 2 → ℤ,
      ‖((3 : ℝ) ^ n)⁻¹ • (WithLp.toLp 2 fun i => (m i : ℝ) : Plane)‖ ≤ R →
      ∃ j : ℕ, n ≤ 3 * j ∧ 3 * j ≤ 2 * n ∧
        ψ ω ∉ alignedLevel k δ (((3 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 fun i => (m i : ℝ)) ((3 : ℝ) ^ j)⁻¹

/-- "A long contour at many heights", proof of Proposition 7.1: every height in `(1/2, 3/2)` has a
connected level set of diameter at least `1/2`. Deterministic. Inputs: step `u.unicoherent`, which
is `SeparatingComponent` in the space `↥(closedSquare 0 2)`, with `RegionSpaces`. -/
def HeightContours.Stmt : Prop :=
  ∀ f : C(Plane, ℝ), (∀ x, ‖x‖ ≤ 1 / 4 → f x < 1 / 2) →
    (∀ x, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 2 → 3 / 2 < f x) → ∀ h ∈ Ioo (1 / 2 : ℝ) (3 / 2),
    ∃ Γ ⊆ closedSquare 0 2, IsCompact Γ ∧ IsConnected Γ ∧ (∀ x ∈ Γ, f x = h) ∧
      1 / 2 ≤ Metric.diam Γ

end PlanarASD
