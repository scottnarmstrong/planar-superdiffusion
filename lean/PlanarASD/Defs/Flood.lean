module

public import PlanarASD.Defs.Separation
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.ContinuousOn

/-! The flood of a ring from outside, §8.1, and the function `P`, (8.2). The stream is one
function `f`, of which only the values in the ring `E = {3/4 ≤ |x| ≤ 5/4}` matter. The paper works
in the sphere; here `K_h` is a closed connected set in the plane, without the point at infinity.
This changes neither `U_h` nor `Γ_h`. -/

@[expose] public section

open Set

namespace PlanarASD

/-- The ring `E = {3/4 ≤ |x| ≤ 5/4}`, §8.1. -/
def floodRing : Set Plane := {x | 3 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 4}

/-- The property (8.1), §8.1. -/
structure IsLowHigh (f : Plane → ℝ) : Prop where
  continuousOn : ContinuousOn f floodRing
  low : ∀ x, ‖x‖ = 3 / 4 → f x ≤ -1
  high : ∀ x, ‖x‖ = 5 / 4 → 1 ≤ f x

/-- The closed set `{|x| ≥ 5/4} ∪ {x ∈ E: f x ≥ h}` of §8.1. -/
def floodable (f : Plane → ℝ) (h : ℝ) : Set Plane := {x | 5 / 4 ≤ ‖x‖} ∪ {x ∈ floodRing | h ≤ f x}

/-- `K_h`, §8.1, without the point at infinity: the component of `floodable f h` that contains
the exterior `{|x| ≥ 5/4}`. -/
def floodSea (f : Plane → ℝ) (h : ℝ) : Set Plane := componentOf (floodable f h) {x | 5 / 4 ≤ ‖x‖}

/-- `U_h`, §8.1: the component of the complement of `K_h` that contains the disk `{|x| ≤ 3/4}`. -/
def floodIsland (f : Plane → ℝ) (h : ℝ) : Set Plane :=
  farSide (floodable f h) {x | 5 / 4 ≤ ‖x‖} {x | ‖x‖ ≤ 3 / 4}

/-- `Γ_h = ∂U_h`, §8.1. -/
def floodShore (f : Plane → ℝ) (h : ℝ) : Set Plane :=
  shore (floodable f h) {x | 5 / 4 ≤ ‖x‖} {x | ‖x‖ ≤ 3 / 4}

/-- The function `P` of (8.2): the supremum of the `h ∈ (-1/2, 1/2)` with `x ∉ U_h`, and `-1/2` if
there is no such `h`. The number `-1/2` is put into the set, which is then bounded and not empty
for every `f`. -/
noncomputable def floodHeight (f : Plane → ℝ) (x : Plane) : ℝ :=
  sSup (insert (-(1 / 2)) {h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) | x ∉ floodIsland f h})

end PlanarASD
