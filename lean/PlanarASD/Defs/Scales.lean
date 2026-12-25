module

public import PlanarASD.Defs.Separation
public import Mathlib.Data.Int.Log
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! The scales of Section 10, (10.1), and stable squares, §10.3. The net `Λ_S` is an
argument of "stable", since the paper chooses it. -/

@[expose] public section

open Set

namespace PlanarASD

/-- The largest power of `3` that is at most `x`, for `x > 0`. -/
noncomputable def triadicFloor (x : ℝ) : ℝ := (3 : ℝ) ^ Int.log 3 x

/-- `L`, §10.1: the largest triadic number with `L ≤ a^{ω/4}`. -/
noncomputable def siteScale (ω a : ℝ) : ℝ := triadicFloor (a ^ (ω / 4))

/-- `Θ_L`, (10.1). -/
def siteRadii (L : ℝ) : Set ℝ := {R | IsTriadic R ∧ L ^ (6 / 5 : ℝ) ≤ R ∧ R ≤ L ^ (11 / 10 : ℝ)}

/-- `τ = L^{21γ/20}`, (10.1). The number `w = c₁ a^γ` is written out. -/
noncomputable def saddleGap (γ L : ℝ) : ℝ := L ^ (21 * γ / 20)

/-- Two different mesh squares of the same side touch each other, in terms of their indices
(§10.3). A family of mesh squares is "connected" if this graph is connected on it. -/
def touchGraph : SimpleGraph (Fin 2 → ℤ) where
  Adj k l := k ≠ l ∧ ∀ i, |k i - l i| ≤ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => by rw [abs_sub_comm]; exact h.2 i⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The mesh squares `S_k` of side `L` with `k ∈ T` are separated: the squares `40 S_k` are pairwise
disjoint (§10.3). -/
def IsSeparatedFamily (L : ℝ) (T : Set (Fin 2 → ℤ)) : Prop :=
  T.Pairwise fun k l =>
    Disjoint (closedSquare (meshCentre L k) (40 * L)) (closedSquare (meshCentre L l) (40 * L))

/-- The annulus `A_S = {3L ≤ |x - x_S| ≤ 5L}` of the square with centre `z` and side `L`, §10.3. -/
def siteAnnulus (z : Plane) (L : ℝ) : Set Plane := {x | 3 * L ≤ dist x z ∧ dist x z ≤ 5 * L}

/-- Property (i) of a stable square, §10.3, for the sets `{f > b'}`: every component of
`A_S ∩ {f > b'}` that meets both boundary circles of `A_S` contains a point of `Λ`. -/
def NetMeetsCrossings (Λ : Set Plane) (z : Plane) (L : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ b' : ℝ, ∀ x ∈ siteAnnulus z L ∩ {y | b' < f y}, ∀ y ∈ siteAnnulus z L ∩ {y | b' < f y},
    dist x z = 3 * L → dist y z = 5 * L →
    y ∈ connectedComponentIn (siteAnnulus z L ∩ {y | b' < f y}) x →
    (connectedComponentIn (siteAnnulus z L ∩ {y | b' < f y}) x ∩ Λ).Nonempty

/-- The square `S` with centre `z` and side `L` is stable at the height `b`, §10.3, for the net
`Λ` (the paper's `Λ_S`). Then `20S = closedSquare z (20 * L)`. Only the values of `f` in `20S`
matter. The first three fields make the thresholds the numbers `T_S^±(x,y)` of §10.3:
two points of `Λ ⊆ A_S` are joined by a path in the compact set `20S`, and `f` is bounded on it. -/
structure IsStableAt (Λ : Set Plane) (z : Plane) (L τ b : ℝ) (f : Plane → ℝ) : Prop where
  scale_pos : 0 < L
  net_subset : Λ ⊆ siteAnnulus z L
  continuousOn : ContinuousOn f (closedSquare z (20 * L))
  net_above : NetMeetsCrossings Λ z L f
  net_below : NetMeetsCrossings Λ z L fun x => -f x
  saddle_above : ∀ x ∈ Λ, ∀ y ∈ Λ, τ < |threshold (closedSquare z (20 * L)) {x} {y} f - b|
  saddle_below : ∀ x ∈ Λ, ∀ y ∈ Λ, τ < |thresholdBelow (closedSquare z (20 * L)) {x} {y} f - b|

/-- `triadicFloor x` is the largest power of `3` that is at most `x`. -/
theorem triadicFloor_spec {x : ℝ} (hx : 0 < x) :
    IsTriadic (triadicFloor x) ∧ triadicFloor x ≤ x ∧ x < 3 * triadicFloor x := by
  refine ⟨⟨_, rfl⟩, by exact_mod_cast Int.zpow_log_le_self (b := 3) (by norm_num) hx, ?_⟩
  have h := Int.lt_zpow_succ_log_self (b := 3) (by norm_num) x
  rw [zpow_add₀ (by norm_num), zpow_one, mul_comm] at h
  exact_mod_cast h

end PlanarASD
