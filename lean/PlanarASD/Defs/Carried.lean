module

public import PlanarASD.Defs.Square
public import PlanarASD.Defs.SquareNorms

/-! The pseudometric `d_ψ` and functions carried by the contours (§3.1, §10.7). -/

@[expose] public section

open Set

namespace PlanarASD

/-- `d_ψ(x,y)` in `B`, (3.10). It is read for `x, y` in a closed rectangle `B` and continuous `f`.
Then the set is not empty (`E = B`), and all its elements are nonnegative. -/
noncomputable def contourDist (f : Plane → ℝ) (B : Set Plane) (x y : Plane) : ℝ :=
  sInf {m | ∃ E ⊆ B, IsCompact E ∧ IsConnected E ∧ x ∈ E ∧ y ∈ E ∧ m = osc f E}

/-- `U` is carried by the contours of `f` in `B`, (3.11). -/
def IsCarried (f : Plane → ℝ) (B : Set Plane) (U : Plane → ℝ) : Prop :=
  ∃ η C : ℝ, 0 < η ∧ ∀ x ∈ B, ∀ y ∈ B, |U x - U y| ≤ C * contourDist f B x y ^ η

/-- `U` is a nonconstant function which is carried by the contours of `f` in the closed rectangle
with the corners `a`, `b`, whose sides have positive length. -/
structure IsCarriedOn (f : Plane → ℝ) (a b : Plane) (U : Plane → ℝ) : Prop where
  lt : ∀ i, a i < b i
  carried : IsCarried f (closedRect a b) U
  nonconstant : ∃ x ∈ closedRect a b, ∃ y ∈ closedRect a b, U x ≠ U y

/-- "There is a carried function", §10.7. -/
def HasCarried (s : ℝ) (f : Plane → ℝ) : Prop :=
  ∃ a b U, IsCarriedOn f a b U ∧ MemHs s (closedRect a b) U

end PlanarASD
