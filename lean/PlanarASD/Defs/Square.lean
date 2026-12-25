module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Bounded

/-! Squares, rectangles and oscillation: the shared notions of Section 3 (§3.1, Proposition 3.2) and
of the partitions of a square in Section 5. The open square is in
`PlanarASD.Defs.Basic`. -/

@[expose] public section

open Set

namespace PlanarASD

/-- `r` is a power of `3`, with an exponent of any sign (§3). -/
def IsTriadic (r : ℝ) : Prop := ∃ n : ℤ, r = (3 : ℝ) ^ n

/-- The closed square with centre `z` and side `l`. -/
def closedSquare (z : Plane) (l : ℝ) : Set Plane := {x | ∀ i, |x i - z i| ≤ l / 2}

/-- The closed rectangle with opposite corners `a` and `b`. -/
def closedRect (a b : Plane) : Set Plane := {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

/-- The centre of the mesh square `r (k + [0,1]²)`, `z_Q` in §3.1. -/
noncomputable def meshCentre (r : ℝ) (k : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun i => r * (k i + 1 / 2)

/-- The mesh square `r (k + [0,1]²)` of side `r` (§3.1). -/
def meshSquare (r : ℝ) (k : Fin 2 → ℤ) : Set Plane := closedSquare (meshCentre r k) r

/-- The centres of the `N²` squares of side `l / N` into which the square with centre `z` and side
`l` is divided. -/
noncomputable def subCentre (z : Plane) (l : ℝ) (N : ℕ) (k : Fin 2 → Fin N) : Plane :=
  WithLp.toLp 2 fun i => z i - l / 2 + l / N * ((k i : ℝ) + 1 / 2)

/-- The oscillation of `f` on `E`. It is the difference of the supremum and the infimum if `f` is
bounded on `E`; it is read only there, for example for continuous `f` and bounded `E`. -/
noncomputable def osc (f : Plane → ℝ) (E : Set Plane) : ℝ := Metric.diam (f '' E)

/-- The mesh square is `r (k + [0,1]²)`. -/
theorem mem_meshSquare {r : ℝ} {k : Fin 2 → ℤ} {x : Plane} :
    x ∈ meshSquare r k ↔ ∀ i, r * k i ≤ x i ∧ x i ≤ r * (k i + 1) := by
  refine forall_congr' fun i => ?_
  rw [abs_le]
  simp only [meshCentre]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end PlanarASD
