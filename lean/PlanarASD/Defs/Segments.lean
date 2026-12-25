module

public import PlanarASD.Defs.Square
public import PlanarASD.Defs.SquareNorms

/-! Compact horizontal and vertical segments (§9, proof of Proposition 9.2), and neighbours on the
boundary of a square (§9.3). -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- The segment `{x: x axis ∈ [lo, hi], the other coordinate of x is level}`. It is horizontal for
`axis = 0` and vertical for `axis = 1`. It is one point if `lo = hi`. -/
structure AxisSegment where
  /-- The direction of the segment. -/
  axis : Fin 2
  /-- The value of the other coordinate. -/
  level : ℝ
  /-- The first end. -/
  lo : ℝ
  /-- The second end. -/
  hi : ℝ

namespace AxisSegment

/-- The point of the line with the coordinate `t` in the direction of the segment. -/
noncomputable def point (I : AxisSegment) (t : ℝ) : Plane :=
  WithLp.toLp 2 fun i => if i = I.axis then t else I.level

/-- The segment as a subset of the plane. -/
def carrier (I : AxisSegment) : Set Plane := I.point '' Icc I.lo I.hi

/-- The segment without its ends. -/
def inner (I : AxisSegment) : Set Plane := I.point '' Ioo I.lo I.hi

end AxisSegment

/-- The points `x`, `y` are neighbours in the subset `X` of the closed curve `B` (§9.3): one of
the two arcs of `B` between them contains no other point of `X`. An arc is a connected subset of `B`
that contains `x` and `y`, and every such subset contains one of the two arcs. -/
def AreNeighbours (B X : Set Plane) (x y : Plane) : Prop :=
  ∃ A ⊆ B, IsConnected A ∧ x ∈ A ∧ y ∈ A ∧ A ∩ X ⊆ {x, y}

end PlanarASD
