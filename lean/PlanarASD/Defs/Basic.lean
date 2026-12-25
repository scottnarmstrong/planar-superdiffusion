module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The plane, the rotation `J` and squares with sides parallel to the axes (§1.1, §3). Places such
as §1.1, (1.4) or Lemma 4.1 in comments are those of the paper. -/

@[expose] public section

namespace PlanarASD

/-- The plane with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The rotation `J (x₁, x₂) = (-x₂, x₁)`, §1.1. -/
noncomputable def rot (x : Plane) : Plane := WithLp.toLp 2 ![-x 1, x 0]

/-- The open square with centre `z` and side `l`, sides parallel to the axes (§3). -/
def openSquare (z : Plane) (l : ℝ) : Set Plane := {x | ∀ i, |x i - z i| < l / 2}

end PlanarASD
