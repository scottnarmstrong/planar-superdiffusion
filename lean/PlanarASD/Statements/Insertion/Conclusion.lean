module

public import PlanarASD.Statements.Insertion.Sites
public import PlanarASD.Defs.Carried

/-! Section 10.7, the conclusion for `U` (proof of Proposition 3.5). Everything here is
deterministic, for one continuous function `f`, the realization of the stream (1.4). The assembly of
Proposition 3.5 is `Insertion.proof_of`.

Step `u.carried.event` has no statement: `Insertion.Stmt` assumes that it is not almost
sure that there is no carried function, and then one realization outside a null set is
enough. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- Step `u.rational`, proof of Proposition 3.5. In one of the two directions `i` the function `U`
separates two opposite sides of a rational rectangle. The paper interchanges the coordinates and
the sign of `U` such that `i = 1`; here the sign is chosen and `i` is kept. The exponent `η` may
be larger than one. Input: `CarriedConstant`. -/
def RationalRectangle.Stmt : Prop :=
  ∀ (f : C(Plane, ℝ)) (s : ℝ), HasCarried s f →
    ∃ (a b : Plane) (U : Plane → ℝ) (A η : ℝ) (i : Fin 2),
      (∀ j, (∃ t : ℚ, a j = t) ∧ (∃ t : ℚ, b j = t) ∧ a j < b j) ∧ 0 < A ∧ 0 < η ∧
      (∀ x ∈ closedRect a b, ∀ y ∈ closedRect a b,
        |U x - U y| ≤ A * contourDist f (closedRect a b) x y ^ η) ∧
      ContinuousOn U (closedRect a b) ∧ MemHs s (closedRect a b) U ∧
      ∀ x ∈ closedRect a b, ∀ y ∈ closedRect a b, x i = a i → y i = b i → U x < U y

/-- The contours that the count uses, proof of Proposition 3.5. For `v ∈ 𝒱` the set `Γ v` is the
contour of Lemma 10.2, and `Γ' v` is a piece of it in `V`, to which Proposition 10.1 applies. -/
structure IsContourFamily (D : RareData) (f U : Plane → ℝ) (A η d₀ : ℝ) (𝒱 : Set ℝ) (h : ℝ → ℝ)
    (Γ Γ' : ℝ → Set Plane) : Prop where
  volume_pos : 0 < volume 𝒱
  mono : StrictMonoOn h 𝒱 ∨ StrictAntiOn h 𝒱
  holder : ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, |v - v'| ≤ A * |h v - h v'| ^ η
  subset : ∀ v ∈ 𝒱, Γ v ⊆ D.B
  values : ∀ v ∈ 𝒱, ∀ x ∈ Γ v, f x = h v ∧ U x = v
  separates : ∀ v ∈ 𝒱, Separates D.B (Γ v) {D.p} {D.q}
  piece : ∀ v ∈ 𝒱, Γ' v ⊆ Γ v ∧ IsAccessibleContour D f (h v) (Γ' v) ∧ d₀ ≤ Metric.diam (Γ' v)

/-- Step `u.inner.contours`, proof of Proposition 3.5, with Lemma 10.2: the data for Proposition
10.1 are rational points, a finite union `V` of mesh squares, and rational numbers `c_*` and `d₀`.
The hypothesis on the components is the conclusion of `FiniteComponents` for this rectangle. Input:
`CarryingContours`; for `i = 0` apply it after the reflection that interchanges the coordinates. -/
def InnerContours.Stmt : Prop :=
  ∀ (f : C(Plane, ℝ)) (a b : Plane) (U : Plane → ℝ) (A η : ℝ) (i : Fin 2), (∀ j, a j < b j) →
    0 < A → 0 < η →
    (∀ x ∈ closedRect a b, ∀ y ∈ closedRect a b,
      |U x - U y| ≤ A * contourDist f (closedRect a b) x y ^ η) →
    (∀ d : ℝ, 0 < d → ∃ n : ℕ, ∀ h : ℝ,
      (largeComponents (fun x : closedRect a b => f x.1) h d).encard ≤ n) →
    (∀ x ∈ closedRect a b, ∀ y ∈ closedRect a b, x i = a i → y i = b i → U x < U y) →
    ∃ (p q : Plane) (n : ℕ) (T : Finset (Fin 2 → ℤ)) (c d₀ : ℚ) (𝒱 : Set ℝ) (h : ℝ → ℝ)
      (Γ Γ' : ℝ → Set Plane),
      let D : RareData := ⟨a, b, p, q, ⋃ k ∈ T, meshSquare ((3 : ℝ) ^ (-(n : ℤ))) k, c⟩
      (∀ j, (∃ t : ℚ, p j = t) ∧ ∃ t : ℚ, q j = t) ∧ D.Valid ∧ (d₀ : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      IsContourFamily D f U A η d₀ 𝒱 h Γ Γ'

/-- The band `I_j`, proof of Proposition 3.5, a half-open interval of length `w / 2`. -/
def heightBand (w : ℝ) (j : ℤ) : Set ℝ := Ico (j * (w / 2)) ((j + 1) * (w / 2))

/-- The set `𝒱_j` of the proof of Proposition 3.5. -/
def bandValues (𝒱 : Set ℝ) (h : ℝ → ℝ) (w : ℝ) (j : ℤ) : Set ℝ := {v ∈ 𝒱 | h v ∈ heightBand w j}

/-- Step `u.bands`, (10.16), proof of Proposition 3.5. `E` contains the centres of the exceptional
intervals, and `J` is a finite set of bands which contain a height that is not exceptional.
`volume 𝒱` is the outer measure. The constants do not depend on `a` or `E`. -/
def BandSum.Stmt : Prop :=
  ∀ (γ ω A η M c₁ : ℝ) (𝒱 : Set ℝ) (h : ℝ → ℝ), 0 < γ → 0 < A → 0 < η → 0 < c₁ → 0 < ω →
    ω < γ * η → 0 < volume 𝒱 → (∀ v ∈ 𝒱, |h v| ≤ M) →
    (∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, |v - v'| ≤ A * |h v - h v'| ^ η) →
    ∃ c a₀ : ℝ, 0 < c ∧ 0 < a₀ ∧ ∀ a ∈ Ioc 0 a₀, ∀ E : Finset ℝ, (E.card : ℝ) ≤ a ^ (-ω) →
      ∃ J : Finset ℤ,
        (∀ j ∈ J, ∃ v ∈ bandValues 𝒱 h (c₁ * a ^ γ) j, ∀ t ∈ E, 4 * (c₁ * a ^ γ) < |h v - t|) ∧
        c * a ^ γ ≤ ∑ j ∈ J, Metric.diam (bandValues 𝒱 h (c₁ * a ^ γ) j) ^ 2

/-- Step `u.osc.EQ`, (10.18), proof of Proposition 3.5. The curve `E_Q` is the boundary of a square
that contains `Q`, but neither `p₊` nor `p₋`; `b j` is a height at which `Q` is accessible, and
`|h - b j| ≤ w` on the band. -/
def OscAround.Stmt : Prop :=
  ∀ (D : RareData) (f U : Plane → ℝ) (A η d₀ : ℝ) (𝒱 : Set ℝ) (h : ℝ → ℝ) (Γ Γ' : ℝ → Set Plane),
    D.Valid → ContinuousOn f D.B → ContinuousOn U D.B →
    IsContourFamily D f U A η d₀ 𝒱 h Γ Γ' → ∀ (z : Plane) (l w : ℝ) (Q : Set Plane), 0 < l → 0 < w →
    closedSquare z l ⊆ D.B → Q ⊆ closedSquare z l → D.p ∉ closedSquare z l →
    D.q ∉ closedSquare z l → ∀ (J : Finset ℤ) (b : ℤ → ℝ),
    (∀ j ∈ J, IsAccessible f D.B D.p D.q w (b j) Q ∧ ∀ v ∈ bandValues 𝒱 h w j, |h v - b j| ≤ w) →
    ∑ j ∈ J, Metric.diam (bandValues 𝒱 h w j) ^ 2 ≤ osc U (frontier (closedSquare z l)) ^ 2

/-- Step `u.slices`, (10.19), proof of Proposition 3.5. The curve is `E_Q = ∂(3Q + θ)`. The squares
`Q` are those of a finite family with `5Q ⊆ B`; so `3Q + θ ⊆ B` for all `θ ∈ [0,a)²`. The constant
depends on `s` and `B` only. Inputs: `LineSlices` and `LineOsc` of Section 9. -/
def GridSum.Stmt : Prop :=
  ∀ s ∈ Ioo (1 / 2 : ℝ) 1, ∀ lo hi : Plane, (∀ i, lo i < hi i) → ∃ C : ℝ, 0 < C ∧
    ∀ U : Plane → ℝ, ContinuousOn U (closedRect lo hi) → MemHs s (closedRect lo hi) U →
      ∀ a : ℝ, 0 < a → ∀ T : Finset (Fin 2 → ℤ),
        (∀ k ∈ T, closedSquare (meshCentre a k) (5 * a) ⊆ closedRect lo hi) →
        ∃ θ : Plane, (∀ i, θ i ∈ Ico 0 a) ∧
          ∑ k ∈ T, osc U (frontier (closedSquare (meshCentre a k + θ) (3 * a))) ^ 2 ≤
            C * a ^ (2 * s - 2) * (hsNormSq s (closedRect lo hi) U).toReal

end PlanarASD
