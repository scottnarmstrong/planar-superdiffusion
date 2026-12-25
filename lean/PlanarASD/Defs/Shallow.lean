module

public import PlanarASD.Defs.Separation

/-! Notions of Section 6.2, "long excursions are deep": the admissible sets `B`,
components that contain a deep point, shallow functions and the strips. A function on `B` is a
function on the space `↥B`; components are components in `↥B`. -/

@[expose] public section

open Set

namespace PlanarASD

/-- `B` is a closed rectangle, a closed disk or a closed circular annulus (Proposition 6.2), with
sides of positive length and positive radii. -/
def IsRegion (B : Set Plane) : Prop :=
  (∃ a b : Plane, (∀ i, a i < b i) ∧ B = closedRect a b) ∨
  (∃ (z : Plane) (r : ℝ), 0 < r ∧ B = Metric.closedBall z r) ∨
  ∃ (z : Plane) (r R : ℝ), 0 < r ∧ r < R ∧ B = {x | r ≤ dist x z ∧ dist x z ≤ R}

/-- For every height `b`, every component of `{f > b}` and of `{f < b}` with a diameter of at
least `d` contains a point with `|f - b| > δ` (Proposition 6.2). For `d > 0` the empty component is
no exception. -/
def HasDeepComponents {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (d δ : ℝ) : Prop :=
  ∀ (b : ℝ) (x : X),
    (d ≤ Metric.diam (connectedComponentIn {y | b < f y} x) →
      ∃ y ∈ connectedComponentIn {y | b < f y} x, δ < |f y - b|) ∧
    (d ≤ Metric.diam (connectedComponentIn {y | f y < b} x) →
      ∃ y ∈ connectedComponentIn {y | f y < b} x, δ < |f y - b|)

/-- The function `f` is shallow in `V` between `u` and `v`: for some height `b` the points `u`,
`v` lie in the same component `G` of `{f > b}`, and `f ≤ b + θ` on `G ∩ V`. This is (6.2),
where `V` is the union of the strips and `f = g_t`. -/
def IsShallow {X : Type*} [TopologicalSpace X] (V : Set X) (u v : X) (θ : ℝ) (f : X → ℝ) : Prop :=
  ∃ b : ℝ, v ∈ connectedComponentIn {y | b < f y} u ∧
    ∀ x ∈ connectedComponentIn {y | b < f y} u ∩ V, f x ≤ b + θ

/-- The open strip of width `w` in the middle between `u` and `v`, orthogonal to the axis `k`. It
contains the strips `S_1, …, S_{2n}` of the proof of Proposition 6.2 for every `n`. -/
def middleStrip (k : Fin 2) (u v : Plane) (w : ℝ) : Set Plane :=
  {x | |x k - (u k + v k) / 2| < w / 2}

end PlanarASD
