module

public import PlanarASD.Defs.Carried
public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.Separation

/-! Section 10.2, the contours that carry the function: the steps of Lemma 10.2. Everything but the
last statement is deterministic. `B` is the closed rectangle with the corners `a`, `b`, and the sets
`K_v`, `G_v`, `Γ_v` are subsets of the space `↥B`. The hypotheses of Lemma 10.2 are
packaged in `CarriedData`; each statement lists which of them it uses. "All but countably many
`v`" says that the set of the other `v` in `shoreValues a b U = (v₋, v₊)` is countable. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PlanarASD

/-- The hypotheses of Lemma 10.2, for the rectangle with the corners `a`, `b`, the stream
`f`, and the function `U` with the constants `A`, `η`. `components` is the hypothesis on the
number of large components of `{f ≠ h}`; `FiniteComponents.Stmt` proves it for the stream. `gap`
says that the maximum of `U` on the lower side is less than its minimum on the upper side. -/
structure CarriedData (a b : Plane) (f U : Plane → ℝ) (A η : ℝ) : Prop where
  lt : ∀ i, a i < b i
  continuousOn : ContinuousOn f (closedRect a b)
  pos_const : 0 < A
  pos_exp : 0 < η
  carried : ∀ x ∈ closedRect a b, ∀ y ∈ closedRect a b,
    |U x - U y| ≤ A * contourDist f (closedRect a b) x y ^ η
  components : ∀ d : ℝ, 0 < d → ∃ n : ℕ, ∀ h : ℝ,
    (largeComponents (fun x : closedRect a b => f x.1) h d).encard ≤ n
  gap : ∀ x ∈ sideLo a b 1, ∀ y ∈ sideHi a b 1, U x.1 < U y.1

/-- `x.shore`, proof of Lemma 10.2: the sets `K_v`, `G_v`, `Γ_v` are what the paper says, and first
properties. For a continuous function `U` only. Inputs: `RegionSpaces`, `FrontierConnected`. -/
def ShoreSets.Stmt : Prop :=
  ∀ (a b : Plane) (U : Plane → ℝ), (∀ i, a i < b i) → ContinuousOn U (closedRect a b) →
    ∀ v ∈ shoreValues a b U,
      (IsClosed (lowRegion a b U v) ∧ IsConnected (lowRegion a b U v) ∧
        sideLo a b 1 ⊆ lowRegion a b U v ∧ ∀ x ∈ lowRegion a b U v, U x.1 ≤ v) ∧
      (IsOpen (highRegion a b U v) ∧ IsConnected (highRegion a b U v) ∧
        sideHi a b 1 ⊆ highRegion a b U v ∧
        Disjoint (highRegion a b U v) (lowRegion a b U v)) ∧
      rectShore a b U v ⊆ lowRegion a b U v ∧ IsCompact (rectShore a b U v) ∧
      IsConnected (rectShore a b U v) ∧ (∀ x ∈ rectShore a b U v, U x.1 = v) ∧
      Separates univ (rectShore a b U v) (sideLo a b 1) (sideHi a b 1) ∧
      (rectShore a b U v ∩ sideLo a b 0).Nonempty ∧
      (rectShore a b U v ∩ sideHi a b 0).Nonempty ∧ b 0 - a 0 ≤ Metric.diam (rectShore a b U v)

/-- Step `u.shore.order`, (10.3), proof of Lemma 10.2: the order of the sets `G_v` and `Γ_v`, and
`Γ_{v'}` separates `Γ_v` from `Γ_{v''}` for `v < v' < v''`. Input: `ShoreSets`. -/
def ShoreOrder.Stmt : Prop :=
  ∀ (a b : Plane) (U : Plane → ℝ), (∀ i, a i < b i) → ContinuousOn U (closedRect a b) →
    ∀ v ∈ shoreValues a b U, ∀ v' ∈ shoreValues a b U, v < v' →
      highRegion a b U v' ⊆ highRegion a b U v ∧
      rectShore a b U v' ⊆ highRegion a b U v ∧
      rectShore a b U v ⊆ (closure (highRegion a b U v'))ᶜ ∧
      ∀ v'' ∈ shoreValues a b U, v' < v'' →
        Separates univ (rectShore a b U v') (rectShore a b U v) (rectShore a b U v'')

/-- Step `u.shore.constant`, proof of Lemma 10.2: the stream is constant on `Γ_v` for all but
countably many `v`. Uses `lt`, `continuousOn`, `carried` of `CarriedData`. Inputs: `ShoreSets`,
`SeparatingComponent`, `ContourDistance`. -/
def ShoreConstant.Stmt : Prop :=
  ∀ (a b : Plane) (f U : Plane → ℝ) (A η : ℝ), CarriedData a b f U A η →
    {v ∈ shoreValues a b U | ¬ ∃ h : ℝ, ∀ x ∈ rectShore a b U v, f x.1 = h}.Countable

/-- Step `u.shore.finite`, proof of Lemma 10.2: every height `h` occurs for at most `n + 1` values
`v`, where `n` bounds the number of components of `{f ≠ h}` whose diameter is at least the width of
`B`. Inputs: `ShoreSets`, `ShoreOrder`, `SeparatingContinuum`. -/
def ShoreFinite.Stmt : Prop :=
  ∀ (a b : Plane) (f U : Plane → ℝ) (A η : ℝ), CarriedData a b f U A η → ∀ (h : ℝ) (n : ℕ),
    (largeComponents (fun x : closedRect a b => f x.1) h (b 0 - a 0)).encard ≤ n →
    {v ∈ shoreValues a b U | ∀ x ∈ rectShore a b U v, f x.1 = h}.encard ≤ n + 1

/-- Step `u.shore.near`, proof of Lemma 10.2: for all but countably many `v`, every neighbourhood of
every point of `Γ_v` meets `Γ_{v'}` for all `v'` close to `v`. For continuous `U` only. Input:
`ShoreSets`. -/
def ShoreNear.Stmt : Prop :=
  ∀ (a b : Plane) (U : Plane → ℝ), (∀ i, a i < b i) → ContinuousOn U (closedRect a b) →
    {v ∈ shoreValues a b U | ¬ ∀ x ∈ rectShore a b U v, ∀ Δ ∈ 𝓝 x,
      ∀ᶠ v' in 𝓝 v, (rectShore a b U v' ∩ Δ).Nonempty}.Countable

/-- `O` is a connected component of `{f ≠ h}`, on the side `G_v` of `Γ_v` if `up` holds and on the
other side if not, and `Γ_v` lies in its closure: one half of (10.4), proof of Lemma 10.2. -/
structure IsShoreSide (a b : Plane) (f U : Plane → ℝ) (v h : ℝ) (up : Prop)
    (O : Set (closedRect a b)) : Prop where
  component : ∃ x : closedRect a b, f x.1 ≠ h ∧ O = connectedComponentIn {y | f y.1 ≠ h} x
  above : up → O ⊆ highRegion a b U v
  below : ¬ up → O ⊆ (closure (highRegion a b U v))ᶜ
  closure : rectShore a b U v ⊆ closure O

/-- Step `u.shore.sides`, (10.4), proof of Lemma 10.2: for all but countably many `v` there is a
component of `{f ≠ h}` on each side of `Γ_v`. The height `h` is `h(v)`. Inputs: `ShoreOrder`,
`ShoreConstant`, `ShoreFinite`, `ShoreNear`. -/
def ShoreSides.Stmt : Prop :=
  ∀ (a b : Plane) (f U : Plane → ℝ) (A η : ℝ), CarriedData a b f U A η →
    {v ∈ shoreValues a b U | ¬ ∃ h : ℝ, (∀ x ∈ rectShore a b U v, f x.1 = h) ∧
      (∃ O, IsShoreSide a b f U v h True O) ∧ ∃ O, IsShoreSide a b f U v h False O}.Countable

/-- Step `u.shore.signs`, proof of Lemma 10.2: for all but countably many `v` the stream is larger
than `h(v)` near `Γ_v` on one side and smaller on the other side. `up` says that it is larger
on the side `G_v`. Inputs: `ShoreSides`, `ShoreFinite`, `Thresholds`. -/
def ShoreSigns.Stmt : Prop :=
  ∀ (a b : Plane) (f U : Plane → ℝ) (A η : ℝ), CarriedData a b f U A η →
    {v ∈ shoreValues a b U | ¬ ∃ (h : ℝ) (up : Prop) (O O' : Set (closedRect a b)),
      (∀ x ∈ rectShore a b U v, f x.1 = h) ∧
      IsShoreSide a b f U v h up O ∧ (∀ x ∈ O, h < f x.1) ∧
      IsShoreSide a b f U v h (¬ up) O' ∧ ∀ x ∈ O', f x.1 < h}.Countable

/-- **Lemma 10.2**, the contours that carry the function. The sets `Γ v` are subsets of the plane,
for the use with Proposition 10.1. `𝒱` need not be measurable; `volume 𝒱` is its outer
measure. The heights are the values of one function `h`. Inputs: `ShoreSets`, `ShoreOrder`,
`ShoreSigns`, `SeparatingContinuum`, `ContourDistance`. -/
def CarryingContours.Stmt : Prop :=
  ∀ (a b : Plane) (f U : Plane → ℝ) (A η : ℝ), CarriedData a b f U A η →
    ∃ (p q : Plane) (ρ : ℝ) (𝒱 : Set ℝ) (h : ℝ → ℝ) (Γ : ℝ → Set Plane),
      (∀ i, (∃ s : ℚ, p i = s) ∧ (∃ s : ℚ, q i = s) ∧
        a i < p i ∧ p i < b i ∧ a i < q i ∧ q i < b i) ∧
      0 < ρ ∧ 0 < volume 𝒱 ∧
      (∀ v ∈ 𝒱, Γ v ⊆ closedRect a b ∧ IsCompact (Γ v) ∧ IsConnected (Γ v) ∧
        (∀ x ∈ Γ v, f x = h v ∧ U x = v) ∧
        (∃ x ∈ Γ v, x 0 = a 0) ∧ (∃ x ∈ Γ v, x 0 = b 0) ∧
        (∀ x ∈ Γ v, ρ ≤ dist x p ∧ ρ ≤ dist x q ∧ a 1 + ρ ≤ x 1 ∧ x 1 ≤ b 1 - ρ) ∧
        Separates (closedRect a b) (Γ v) {p} {q} ∧
        ∀ x ∈ Γ v, ∀ Δ ∈ 𝓝 x,
          (∃ y ∈ Δ, JoinedIn (closedRect a b ∩ {z | h v < f z}) y p) ∧
          ∃ y ∈ Δ, JoinedIn (closedRect a b ∩ {z | f z < h v}) y q) ∧
      (StrictMonoOn h 𝒱 ∨ StrictAntiOn h 𝒱) ∧
      ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, |v - v'| ≤ A * |h v - h v'| ^ η

/-- Step `u.components`, §10.2: almost surely, in every rectangle with rational corners, the
number of components of `{ψ ≠ h}` with a diameter of at least `d` is bounded uniformly in `h`. One
null set serves all rectangles and all `d`. Inputs: `LongExcursions`, `FinitelyManyComponents`. -/
def FiniteComponents.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P, ∀ a b : Plane,
    (∀ i, (∃ s : ℚ, a i = s) ∧ (∃ s : ℚ, b i = s) ∧ a i < b i) → ∀ d : ℝ, 0 < d →
      ∃ n : ℕ, ∀ h : ℝ, (largeComponents (fun x : closedRect a b => ψ ω x.1) h d).encard ≤ n

end PlanarASD
