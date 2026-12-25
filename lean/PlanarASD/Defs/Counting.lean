module

public import PlanarASD.Defs.Square
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic

/-! Mesh squares that see two signs: `I_Q(h)`, `ω_Q`, `N_r(S,h)` (§3.1), the variants of §7.1,
and squares joined to two points (Proposition 3.2, §10.1). Everything is for one function
`f: ℝ² → ℝ`. A mesh
square of side `r` is given by its index `k`, see `meshSquare`. -/

@[expose] public section

open Set
open scoped ENNReal

namespace PlanarASD

/-- A path in `U` starts in the closed disk of radius `s` around `z` and reaches the circle of
radius `ρ`. -/
def Escapes (U : Set Plane) (z : Plane) (s ρ : ℝ) : Prop :=
  ∃ c : C(unitInterval, Plane),
    c 0 ∈ Metric.closedBall z s ∧ c 1 ∈ Metric.sphere z ρ ∧ ∀ t, c t ∈ U

/-- For the mesh square with index `k`: a path in `{f > a}` and one in `{f < b}` lead from
`B̄_{2r}(z_Q)` to `∂B_ρ(z_Q)`. The event `I_Q(h)` of §3.1 is `a = b = h`; the event `I*_Q(h)` of
§7.1 is `a = h - 3r^γ`, `b = h + 3r^γ`. -/
def HasArms (f : Plane → ℝ) (r ρ : ℝ) (k : Fin 2 → ℤ) (a b : ℝ) : Prop :=
  Escapes {x | a < f x} (meshCentre r k) (2 * r) ρ ∧
    Escapes {x | f x < b} (meshCentre r k) (2 * r) ρ

/-- `ω_Q = 1 + r^{-γ} osc ψ` on `B̄_{2r}(z_Q)`, (3.2). -/
noncomputable def roughness (γ : ℝ) (f : Plane → ℝ) (r : ℝ) (k : Fin 2 → ℤ) : ℝ :=
  1 + r ^ (-γ) * osc f (Metric.closedBall (meshCentre r k) (2 * r))

/-- The number of mesh squares of side `r` in `S` with arms at the heights `a`, `b`. `N_r(S,h)` of
(3.2) is `armCount f r ρ S h h`; `N*_r(S,h)` of §7.1 is `armCount f r ρ S (h - 3r^γ) (h +
3r^γ)`. -/
noncomputable def armCount (f : Plane → ℝ) (r ρ : ℝ) (S : Set Plane) (a b : ℝ) : ℕ∞ :=
  {k : Fin 2 → ℤ | meshSquare r k ⊆ S ∧ HasArms f r ρ k a b}.encard

/-- The set `Q` contains a point that is joined to `p` in `B ∩ {f > b + w}` and a point that is
joined to `q` in `B ∩ {f < b - w}`: "accessible at the height `b`", §10.1, and the property in
Proposition 3.2. -/
def IsAccessible (f : Plane → ℝ) (B : Set Plane) (p q : Plane) (w b : ℝ) (Q : Set Plane) : Prop :=
  (∃ x ∈ Q, JoinedIn (B ∩ {y | b + w < f y}) x p) ∧ ∃ x ∈ Q, JoinedIn (B ∩ {y | f y < b - w}) x q

/-- `Q` meets a connected set of diameter at least `δ` on which `|f - h| ≤ t` (Proposition 3.2).
Each square
may have its own connected set; the set may be unbounded. -/
def MeetsLongLevel (f : Plane → ℝ) (h t δ : ℝ) (Q : Set Plane) : Prop :=
  ∃ E : Set Plane, IsConnected E ∧ (Q ∩ E).Nonempty ∧ ENNReal.ofReal δ ≤ Metric.ediam E ∧
    ∀ x ∈ E, |f x - h| ≤ t

end PlanarASD
