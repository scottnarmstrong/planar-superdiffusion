module

public import PlanarASD.Defs.Annulus
public import PlanarASD.Defs.Counting
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max

/-! Groups of centres and their annuli, for the bound of several squares at one height (§7.3,
proof of Lemma 7.4), and points of a level near a segment (proof of Proposition 7.1). -/

@[expose] public section

open Set

namespace PlanarASD

open scoped Classical in
/-- The product of `w i j` over the edges `(i,j)`, `i < j`, of a graph on `1, …, m`: the products in
(7.6), Lemma 7.4. For `m = 1` it is `1`. -/
noncomputable def treeWeight {m : ℕ} (τ : SimpleGraph (Fin m)) (w : Fin m → Fin m → ℝ) : ℝ :=
  ∏ e : Fin m × Fin m with e.1 < e.2 ∧ τ.Adj e.1 e.2, w e.1 e.2

/-- The groups of the proof of Lemma 7.4 for the centres `z i`: a set `𝒰` of groups, for every group
`U` the number `d U` and the number `D U = d_Û`, and for a group with at least two
elements the two groups `L U = U_1` and `R U = U_2` of which it is the union. The numbers outside
`𝒰` do not matter. -/
structure IsTreeGrouping {m : ℕ} (z : Fin m → Plane) (r : ℝ) (𝒰 : Finset (Finset (Fin m)))
    (d D : Finset (Fin m) → ℝ) (L R : Finset (Fin m) → Finset (Fin m)) : Prop where
  nonempty : ∀ U ∈ 𝒰, U.Nonempty
  singleton_mem : ∀ i, {i} ∈ 𝒰
  univ_mem : Finset.univ ∈ 𝒰
  nested : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, Disjoint U V ∨ U ⊆ V ∨ V ⊆ U
  /-- `U` is the union of the groups `L U`, `R U`, and its smallest index lies in `L U`. -/
  split : ∀ U ∈ 𝒰, 2 ≤ U.card → L U ∈ 𝒰 ∧ R U ∈ 𝒰 ∧ Disjoint (L U) (R U) ∧ L U ∪ R U = U ∧
    ∃ i ∈ L U, ∀ j ∈ U, i ≤ j
  /-- Every group except the last one is united with another group exactly once. -/
  parent : ∀ U ∈ 𝒰, U ≠ Finset.univ → ∃! V, V ∈ 𝒰 ∧ 2 ≤ V.card ∧ (U = L V ∨ U = R V)
  inner_singleton : ∀ i, d {i} = r
  outer_univ : D Finset.univ = 1
  outer_split : ∀ U ∈ 𝒰, 2 ≤ U.card → D (L U) = d U ∧ D (R U) = d U
  /-- The first part of (7.7), proof of Lemma 7.4. -/
  inner_le_outer : ∀ U ∈ 𝒰, U ≠ Finset.univ → d U ≤ D U
  /-- The second part of (7.7), proof of Lemma 7.4. -/
  outer_le_dist : ∀ U ∈ 𝒰, ∀ i ∈ U, ∀ j ∉ U, D U ≤ ‖z i - z j‖
  /-- (7.8), proof of Lemma 7.4. -/
  dist_le_inner : ∀ U ∈ 𝒰, ∀ i ∈ U, ∀ j ∈ U, ‖z i - z j‖ ≤ (m - 1) * d U

/-- The radii `s_U`, `t_U` of the proof of Lemma 7.4: `s U` is the smallest triadic number with
`s_U ≥ K b^{1/γ} d_U`, and `t U` the largest one with `t_U ≤ K⁻¹ d_Û`, or
`t_U ≤ ρ` for the last group. -/
structure IsGroupRadii {m : ℕ} (γ ρ K b : ℝ) (𝒰 : Finset (Finset (Fin m)))
    (d D s t : Finset (Fin m) → ℝ) : Prop where
  inner : ∀ U ∈ 𝒰, IsTriadic (s U) ∧ K * b ^ (1 / γ) * d U ≤ s U ∧ s U < 3 * (K * b ^ (1 / γ) * d U)
  outer : ∀ U ∈ 𝒰, U ≠ Finset.univ → IsTriadic (t U) ∧ t U ≤ K⁻¹ * D U ∧ K⁻¹ * D U < 3 * t U
  outer_univ : IsTriadic (t Finset.univ) ∧ t Finset.univ ≤ ρ ∧ ρ < 3 * t Finset.univ

/-- The event `ℱ` of the proof of Lemma 7.4 for the mesh squares `k i` of side `r`: `ω_{Q_a} ≥ b`,
and for every group `U` that has an annulus (`s U < t U`) the event `𝒜_U` occurs. The centre
`z_U` is that of the smallest index of `U`. -/
def groupCross {m : ℕ} (γ r b : ℝ) (k : Fin m → Fin 2 → ℤ) (𝒰 : Finset (Finset (Fin m)))
    (s t : Finset (Fin m) → ℝ) (a : Fin m) : Set C(Plane, ℝ) :=
  {f | b ≤ roughness γ f r (k a) ∧ ∀ U ∈ 𝒰, ∀ i ∈ U, (∀ j ∈ U, i ≤ j) → s U < t U →
    f ∈ crossingAt (meshCentre r (k i)) (s U) (t U) (-(12 * b * r ^ γ))}

/-- The second part of (7.9), proof of Lemma 7.4: `|ψ(z_{U_2}) - ψ(z_{U_1})| ≤ 12 b r^γ` for all
groups with at least two elements. -/
def groupHeights {m : ℕ} (γ r b : ℝ) (k : Fin m → Fin 2 → ℤ) (𝒰 : Finset (Finset (Fin m)))
    (L R : Finset (Fin m) → Finset (Fin m)) : Set C(Plane, ℝ) :=
  {f | ∀ U ∈ 𝒰, 2 ≤ U.card → ∀ i ∈ L U, (∀ i' ∈ L U, i ≤ i') → ∀ j ∈ R U, (∀ j' ∈ R U, j ≤ j') →
    |f (meshCentre r (k j)) - f (meshCentre r (k i))| ≤ 12 * b * r ^ γ}

/-- The event `ℒ_δ(y,s)` of the proof of Proposition 7.1: for some unit vector `e` there are points
`x_i` within the distance `δ s` of `y + a_i s e` at which `f` takes the same value. Here
`a_i = 1 + i/(k+1)` for `i = 1, …, k`, and the index in `Fin k` is `i - 1`. -/
def alignedLevel (k : ℕ) (δ : ℝ) (y : Plane) (s : ℝ) : Set C(Plane, ℝ) :=
  {f | ∃ (e : Plane) (x : Fin k → Plane), ‖e‖ = 1 ∧
    (∀ i, ‖x i - (y + ((1 + (i + 1) / (k + 1) : ℝ) * s) • e)‖ ≤ δ * s) ∧ ∀ i j, f (x i) = f (x j)}

end PlanarASD
