module

public import PlanarASD.Defs.Segments
public import Mathlib.Topology.Compactness.Compact

/-! Lemma 9.4 and the groups of curves, §9.3 and the proof of Proposition 9.2. Curves are compact
connected sets: they do not meet the interiors of the two squares, but they may touch the boundaries
at several points. The tool is `order_of_disjoint_curves` in
`PlanarASD.Proofs.Topology.CyclicOrder`. -/

@[expose] public section

open Set

namespace PlanarASD

/-- The curves `γ i` lead from the closed square `S = closedSquare z l` to the closed square
`S' = closedSquare z' l'`, with chosen points `x i ∈ γ i ∩ ∂S` and `y i ∈ γ i ∩ ∂S'`, and are
pairwise disjoint. For the simple paths of Lemma 9.4 these are the end points. -/
structure IsCurveFamily (z z' : Plane) (l l' : ℝ) {ι : Type} (γ : ι → Set Plane)
    (x y : ι → Plane) : Prop where
  compact : ∀ i, IsCompact (γ i)
  connected : ∀ i, IsPreconnected (γ i)
  disjoint : Pairwise fun i j => Disjoint (γ i) (γ j)
  outside : ∀ i, Disjoint (γ i) (openSquare z l ∪ openSquare z' l')
  start_mem : ∀ i, x i ∈ γ i ∩ frontier (closedSquare z l)
  end_mem : ∀ i, y i ∈ γ i ∩ frontier (closedSquare z' l')

/-- **Lemma 9.4**, §9.3: if two curves start at neighbouring points of the first square, they end at
neighbouring points of the second one. -/
def CyclicNeighbours.Stmt : Prop :=
  ∀ (z z' : Plane) (l l' : ℝ), 0 < l → 0 < l' → Disjoint (closedSquare z l) (closedSquare z' l') →
    ∀ (ι : Type) [Finite ι] (γ : ι → Set Plane) (x y : ι → Plane),
      IsCurveFamily z z' l l' γ x y → ∀ i k : ι,
        AreNeighbours (frontier (closedSquare z l)) (range x) (x i) (x k) →
        AreNeighbours (frontier (closedSquare z' l')) (range y) (y i) (y k)

/-- The segments `I g`, one for each group, are compact intervals of length at most `θ` on the
boundary of the square, they have disjoint interiors, and `I (g i)` contains `x i`. -/
structure IsGrouping (z : Plane) (l θ : ℝ) {ι : Type} {n : ℕ} (x : ι → Plane) (g : ι → Fin n)
    (I : Fin n → AxisSegment) : Prop where
  le : ∀ m, (I m).lo ≤ (I m).hi
  short : ∀ m, (I m).hi - (I m).lo ≤ θ
  subset : ∀ m, (I m).carrier ⊆ frontier (closedSquare z l)
  disjoint : Pairwise fun m m' => Disjoint (I m).inner (I m').inner
  mem : ∀ i, x i ∈ (I (g i)).carrier

/-- Proof of Proposition 9.2, "groups of levels": the curves fall into at most `C l / θ` groups,
such that the points `x i` of one group lie in one interval of length at most `θ` on a side of `S`,
the points `y i` in one such interval on a side of `S'`, and the intervals of different groups have
disjoint interiors on both squares. Both squares have the side `l`. `C` is absolute. Input:
Lemma 9.4 in the form `order_of_disjoint_curves`. -/
def CurveGroups.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z z' : Plane) (l θ : ℝ), 0 < θ → θ ≤ l →
    Disjoint (closedSquare z l) (closedSquare z' l) →
    ∀ (ι : Type) [Finite ι] (γ : ι → Set Plane) (x y : ι → Plane), IsCurveFamily z z' l l γ x y →
      ∃ (n : ℕ) (g : ι → Fin n) (I I' : Fin n → AxisSegment), (n : ℝ) ≤ C * (l / θ) ∧
        IsGrouping z l θ x g I ∧ IsGrouping z' l θ y g I'

end PlanarASD
