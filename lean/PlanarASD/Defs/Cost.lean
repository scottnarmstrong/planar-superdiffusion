module

public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.Square
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-! The cost density (3.5), the ring event (3.6), and what Proposition 3.3 says about a pair
`(V,q)` (§3.1), as predicates for one function `f`, one length `r` and one pair. `Q₀ =
closedSquare 0 1`, and the interior of `3Q₀` is `openSquare 0 3`. -/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarASD

/-- `ℰ_ν(V,q) = ν|∇V|² + ν⁻¹|q - f J∇V|²` at the point `x`, (3.5), where `p` is the gradient of
`V`. -/
noncomputable def costDensity (ν : ℝ) (f : Plane → ℝ) (p q : Plane → Plane) (x : Plane) : ℝ :=
  ν * ‖p x‖ ^ 2 + ν⁻¹ * ‖q x - f x • rot (p x)‖ ^ 2

/-- The ring event `ℛ` of (3.6): `min_{|x| = 5/4} f - max_{|y| = 3/4} f ≥ 2`. -/
def ringEvent : Set C(Plane, ℝ) :=
  {f | ∀ x y : Plane, ‖x‖ = 5 / 4 → ‖y‖ = 3 / 4 → f y + 2 ≤ f x}

/-- The first part of Proposition 3.3 for one pair: `V` is smooth, `q` is bounded, both
have compact support in the interior of `3Q₀`, `0 ≤ V ≤ 1`, `V = 1` on `Q₀`, and (3.7).
The divergence is taken in the sense of distributions. -/
structure IsBarrierPair (V : Plane → ℝ) (q : Plane → Plane) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) V
  measurable_flux : Measurable q
  bounded_flux : ∃ C, ∀ x, ‖q x‖ ≤ C
  support : tsupport V ⊆ openSquare 0 3
  support_flux : tsupport q ⊆ openSquare 0 3
  mem_Icc : ∀ x, V x ∈ Icc (0 : ℝ) 1
  eq_one : ∀ x ∈ closedSquare 0 1, V x = 1
  orthogonal : ∀ x, ⟪q x, ∇ V x⟫ = 0
  divergence_free : ∀ g : ℝ → ℝ, (∃ K, LipschitzWith K g) → ∀ φ, IsTest univ φ →
    ∫ x, g (V x) * ⟪q x, ∇ φ x⟫ = 0

/-- The place of the cost, Proposition 3.3: if `∇V(x) ≠ 0` or `q(x) ≠ 0`, then `B_r(x)` meets a
connected set of diameter at least `3/2` in `{3/4 ≤ |y| ≤ 5/4}` on which `f` is constant. -/
def CostNearContours (f : Plane → ℝ) (r : ℝ) (V : Plane → ℝ) (q : Plane → Plane) : Prop :=
  ∀ x, ∇ V x ≠ 0 ∨ q x ≠ 0 → ∃ E : Set Plane, IsConnected E ∧ (Metric.ball x r ∩ E).Nonempty ∧
    3 / 2 ≤ Metric.diam E ∧ (∀ y ∈ E, 3 / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 4) ∧ ∃ h, ∀ y ∈ E, f y = h

/-- The local bounds of Proposition 3.3 with the constant `C`, for all `ν` in the band at once: the
Hölder bound of `V` and (3.9). Here `F` is the number (1.7). -/
structure HasLocalCost (γ F β ξ C : ℝ) (f : Plane → ℝ) (r : ℝ) (V : Plane → ℝ)
    (q : Plane → Plane) : Prop where
  holder : ∀ x y, |V x - V y| ≤ C * ‖x - y‖ ^ β
  square : ∀ ν ∈ band γ r, ∀ (z : Plane) (l : ℝ), r ≤ l → l ≤ 1 →
    ∫ x in closedSquare z l, costDensity ν f (∇ V) q x ≤ C * r ^ (F - ξ) * l ^ β
  sup : ∀ ν ∈ band γ r, ∀ x, costDensity ν f (∇ V) q x ≤ C * r ^ (3 * γ - 2 - ξ)

end PlanarASD
