module

public import PlanarASD.Defs.Separation
public import PlanarASD.Defs.Shallow
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Separation.Regular

/-! Separation in simply connected spaces and paths in components: the topological inputs of §6.2,
§10.2 and the proofs of Lemmas 8.3 and 10.2. The theorems are applied to the plane and to the
space `↥B` of a closed rectangle; `RegionSpaces.Stmt` supplies the instances. -/

@[expose] public section

open Set

namespace PlanarASD

/-- Step `u.pathcomp`, §6.2. A closed rectangle, disk or annulus is locally connected by paths,
and so the components of its relatively open subsets are connected by paths. A closed rectangle
is simply connected (for §10.2 and the proof of Lemma 10.2). Used in the proofs of Lemmas 6.3, 6.5,
8.5 and 10.3. -/
def RegionSpaces.Stmt : Prop :=
  (∀ B : Set Plane, IsRegion B → LocallyPathConnectedSpace B ∧
    ∀ (O : Set B), IsOpen O → ∀ x, ∀ y ∈ connectedComponentIn O x,
      JoinedIn (connectedComponentIn O x) x y) ∧
  ∀ a b : Plane, (∀ i, a i ≤ b i) → SimplyConnectedSpace (closedRect a b)

/-- Step `u.boundary`, proof of Lemma 8.3 and the proof of Lemma 10.2: the boundary of a
component of the complement of a closed connected set is connected. The set need not be bounded,
and so the sphere of §8.1 is not needed. -/
def FrontierConnected.Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [NormalSpace X] (C : Set X), IsClosed C → IsPreconnected C → ∀ y : X,
    IsPreconnected (frontier (connectedComponentIn Cᶜ y))

/-- Step `u.sep.one`, §10.2: if a closed set separates two points outside it, then one of its
components does. In a closed rectangle "closed" is the same as "compact". -/
def SeparatingComponent.Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [NormalSpace X] (E : Set X), IsClosed E → ∀ x y : X, x ∉ E → y ∉ E →
    Separates univ E {x} {y} → ∃ z ∈ E, Separates univ (connectedComponentIn E z) {x} {y}

/-- Step `u.sep.two`, §10.2: two different components of a compact set `E` are separated by a
closed connected set that does not meet `E`. Connected subsets of the two components are then also
separated. -/
def SeparatingContinuum.Stmt : Prop :=
  ∀ (X : Type) [MetricSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (E : Set X), IsCompact E → ∀ x ∈ E, ∀ y ∈ E, y ∉ connectedComponentIn E x →
    ∃ K : Set X, IsClosed K ∧ IsConnected K ∧ Disjoint K E ∧
      Separates univ K (connectedComponentIn E x) (connectedComponentIn E y)

/-- First and last visits, proof of Lemma 10.3: a path in `F` leads from a point `p` outside the
disk of radius `R` to a point of a closed set `D` in the disk of radius `r < R`. Then a part of it
leads from `p` to the circle of radius `R` without meeting `D`, the next part crosses the annulus,
and the last part leads to `D` inside the disk of radius `R`. (Take the first point in `D`, before
it the last point on the outer circle, and after that the first point on the inner circle.) -/
def EntranceCut.Stmt : Prop :=
  ∀ (F D : Set Plane) (z p q : Plane) (r R : ℝ), 0 < r → r < R → IsClosed D →
    D ⊆ Metric.closedBall z r → R < dist p z → q ∈ D → JoinedIn F p q →
    ∃ y x x₁ : Plane, dist y z = R ∧ dist x z = r ∧ x₁ ∈ D ∧ JoinedIn (F \ D) p y ∧
      JoinedIn (F ∩ {w | r ≤ dist w z ∧ dist w z ≤ R}) y x ∧
      JoinedIn (F ∩ Metric.closedBall z R) x x₁

/-- §6.1: if a path in `F` leads from the disk of radius `r` to the outside of the disk
of radius `R`, then a part of it crosses the annulus between the two circles. -/
def CrossingPart.Stmt : Prop :=
  ∀ (F : Set Plane) (z p q : Plane) (r R : ℝ), r ≤ R → dist p z ≤ r → R ≤ dist q z →
    JoinedIn F p q → ∃ x y : Plane, dist x z = r ∧ dist y z = R ∧ JoinedIn F p x ∧
      JoinedIn (F ∩ {w | r ≤ dist w z ∧ dist w z ≤ R}) x y ∧ JoinedIn F y q

end PlanarASD
