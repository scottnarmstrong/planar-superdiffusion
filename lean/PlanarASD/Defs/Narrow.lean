module

public import PlanarASD.Defs.Square
public import PlanarASD.Defs.SquareNorms
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic

/-! The squares `Q(a)`, the two hypotheses of Proposition 9.2 and the numbers `N`, `Σ` of its proof:
§9, §9.4. The square `Q` is `openSquare z 1`; the paper has `Q = [0,1]²`, and
nothing depends on the position. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- `Q(a)`, §9, for the square `Q` of side one with centre `z`: the points of the closed square
whose distance to the sides is at least `a`. -/
def innerSquare (z : Plane) (a : ℝ) : Set Plane := closedSquare z (1 - 2 * a)

/-- Hypothesis (i), Proposition 9.2: the bound of Hölder with the exponent `β` and the constant `A`
on the
closed square. -/
def IsHolderOnSquare (β A : ℝ) (z : Plane) (f : Plane → ℝ) : Prop :=
  ∀ x ∈ closedSquare z 1, ∀ y ∈ closedSquare z 1, |f x - f y| ≤ A * ‖x - y‖ ^ β

/-- Hypothesis (ii), Proposition 9.2. Each counted mesh square may have its own connected set `E`:
the proof
counts the squares that meet the union of these sets (proof of Proposition 9.2; `docs/constants.md`,
point 5). -/
def HasFewLongLevels (γ a lam A : ℝ) (z : Plane) (f : Plane → ℝ) : Prop :=
  ∀ r : ℝ, IsTriadic r → r ≤ 1 → ∀ h : ℝ,
    ({k : Fin 2 → ℤ | ∃ E ⊆ innerSquare z a, IsConnected E ∧ (meshSquare r k ∩ E).Nonempty ∧
      a ≤ Metric.diam E ∧ ∀ x ∈ E, |f x - h| ≤ r ^ γ}.encard : ℝ≥0∞) ≤
    ENNReal.ofReal (A * r ^ (lam - 2))

/-- The number `η = min(1, (2s - 2 + λ) / (2γ))` of Proposition 9.2. -/
noncomputable def bandExponent (γ s lam : ℝ) : ℝ := min 1 ((2 * s - 2 + lam) / (2 * γ))

/-- `N = [u]_{H^s(Q)}`, §9.4, with values in `[0,∞]`. -/
noncomputable def hsSize (s : ℝ) (z : Plane) (u : Plane → ℝ) : ℝ≥0∞ :=
  hsSeminormSq s (openSquare z 1) u ^ (1 / 2 : ℝ)

/-- `Σ^{1/2}` with `Σ = ν ∫_Q |∇u|²`, §9.4, with values in `[0,∞]`; `p` is the gradient of `u`. -/
noncomputable def dissipationRoot (ν : ℝ) (z : Plane) (p : Plane → Plane) : ℝ≥0∞ :=
  (ENNReal.ofReal ν * ∫⁻ x in openSquare z 1, ‖p x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

end PlanarASD
