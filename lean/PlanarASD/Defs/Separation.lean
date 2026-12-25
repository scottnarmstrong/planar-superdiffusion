module

public import PlanarASD.Defs.Square
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UnitInterval
public import Mathlib.Data.Set.Card

/-! Components, separation, shores and thresholds, for subsets of a topological space `X`: §6.3,
§8.1, §10.2, §10.3. Section 8 uses them in the plane, Section 10.2 in the space
`↥B` of a closed rectangle `B`. -/

@[expose] public section

open Set

namespace PlanarASD

variable {X : Type*} [TopologicalSpace X]

/-- The union of the connected components of `F` that contain a point of `S`. If `S` is a connected
subset of `F` and not empty, this is the component of `F` that contains `S`
(`componentOf_eq_connectedComponentIn`), and it is read only there. -/
def componentOf (F S : Set X) : Set X := ⋃ s ∈ S, connectedComponentIn F s

/-- The component that contains `T` of the complement of the component of `F` that contains `S`: the
sets `U_h` of §8.1 and `G_v` of the proof of Lemma 10.2. -/
def farSide (F S T : Set X) : Set X := componentOf (componentOf F S)ᶜ T

/-- The boundary of `farSide F S T`: the sets `Γ_h` of §8.1 and `Γ_v` of the proof of Lemma 10.2. -/
def shore (F S T : Set X) : Set X := frontier (farSide F S T)

/-- In the space `B`, the set `E` separates `A` from `A'` (§10.2): every connected subset of `B`
that meets both of them meets `E`. The paper says it for compact `E`; a statement that needs this
says it. -/
def Separates (B E A A' : Set X) : Prop :=
  ∀ S ⊆ B, IsPreconnected S → (S ∩ A).Nonempty → (S ∩ A').Nonempty → (S ∩ E).Nonempty

/-- The numbers `min g` over the paths in `K` from `E` to `E'`. -/
def thresholdValues (K E E' : Set X) (g : X → ℝ) : Set ℝ :=
  {m | ∃ c : C(unitInterval, X), c 0 ∈ E ∧ c 1 ∈ E' ∧ (∀ t, c t ∈ K) ∧ m = ⨅ t, g (c t)}

/-- `T(g;E,E')` of §6.3, the supremum of `min g` over the paths in `K` from `E` to `E'`;
`T_S^+(x,y)` of §10.3 is `threshold (20S) {x} {y} ψ`. It is read for compact `K`, for `g`
continuous on `K`, and if there is a path in `K` from `E` to `E'`. -/
noncomputable def threshold (K E E' : Set X) (g : X → ℝ) : ℝ := sSup (thresholdValues K E E' g)

/-- The infimum of `max g` over the paths in `K` from `E` to `E'`; `T_S^-(x,y)` of §10.3 is
`thresholdBelow (20S) {x} {y} ψ`. -/
noncomputable def thresholdBelow (K E E' : Set X) (g : X → ℝ) : ℝ :=
  sInf {m | ∃ c : C(unitInterval, X), c 0 ∈ E ∧ c 1 ∈ E' ∧ (∀ t, c t ∈ K) ∧ m = ⨆ t, g (c t)}

/-- The connected components of `{f ≠ b}` with a diameter of at least `d` (Lemma 10.2, §10.2). For
`d > 0` the empty set is not among them. -/
def largeComponents {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (b d : ℝ) : Set (Set X) :=
  {C | (∃ x, C = connectedComponentIn {y | f y ≠ b} x) ∧ d ≤ Metric.diam C}

/-- The side `{x i = a i}` of the closed rectangle with the corners `a`, `b`, as a subset of the
space `↥(closedRect a b)`: the left side for `i = 0`, the lower side for `i = 1`. -/
def sideLo (a b : Plane) (i : Fin 2) : Set (closedRect a b) := {x | x.1 i = a i}

/-- The side `{x i = b i}`: the right side for `i = 0`, the upper side for `i = 1`. -/
def sideHi (a b : Plane) (i : Fin 2) : Set (closedRect a b) := {x | x.1 i = b i}

/-- `K_v`, proof of Lemma 10.2: the component of `{U ≤ v}` that contains the lower side. -/
def lowRegion (a b : Plane) (U : Plane → ℝ) (v : ℝ) : Set (closedRect a b) :=
  componentOf {x | U x.1 ≤ v} (sideLo a b 1)

/-- `G_v`, proof of Lemma 10.2: the component of the complement of `K_v` that contains the upper
side. -/
def highRegion (a b : Plane) (U : Plane → ℝ) (v : ℝ) : Set (closedRect a b) :=
  farSide {x | U x.1 ≤ v} (sideLo a b 1) (sideHi a b 1)

/-- `Γ_v`, proof of Lemma 10.2: the boundary of `G_v` in the space `↥(closedRect a b)`. -/
def rectShore (a b : Plane) (U : Plane → ℝ) (v : ℝ) : Set (closedRect a b) :=
  shore {x | U x.1 ≤ v} (sideLo a b 1) (sideHi a b 1)

/-- The interval `(v₋, v₊)` of the proof of Lemma 10.2: `v` lies above the values of `U` on the
lower side and below those on the upper side. For continuous `U` this is `max U < v`
and `v < min U` on these sides. -/
def shoreValues (a b : Plane) (U : Plane → ℝ) : Set ℝ :=
  {v | (∀ x ∈ sideLo a b 1, U x.1 < v) ∧ ∀ x ∈ sideHi a b 1, v < U x.1}

theorem componentOf_eq_connectedComponentIn {F S : Set X} (hS : IsPreconnected S) (hSF : S ⊆ F)
    {s : X} (hs : s ∈ S) : componentOf F S = connectedComponentIn F s := by
  refine Subset.antisymm (iUnion₂_subset fun t ht => ?_) (subset_biUnion_of_mem hs)
  rw [connectedComponentIn_eq (hS.subset_connectedComponentIn hs hSF ht)]

theorem thresholdBelow_eq (K E E' : Set X) (g : X → ℝ) :
    thresholdBelow K E E' g = -threshold K E E' (fun x => -g x) := by
  have key : ∀ c : C(unitInterval, X), ⨅ t, -g (c t) = -⨆ t, g (c t) := fun c => by
    rw [iInf, Real.sInf_def, iSup]
    congr 2
    ext m
    simp [neg_eq_iff_eq_neg]
  rw [thresholdBelow, threshold, Real.sInf_def]
  congr 2
  ext m
  simp only [mem_neg, thresholdValues, mem_ofPred_eq, key]
  exact exists_congr fun c => by rw [neg_eq_iff_eq_neg]

end PlanarASD
