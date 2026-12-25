module

public import PlanarASD.Defs.Carried
public import PlanarASD.Defs.Contour
public import PlanarASD.Defs.Separation
public import PlanarASD.Defs.Shallow

/-! The pseudometric `d_ψ`, large components with a deep point, and box dimension by
mesh squares. -/

@[expose] public section

open Set Filter Topology
open scoped ENNReal Pointwise

namespace PlanarASD

/-- §3.1, proof of Lemma 10.2, proof of Proposition 3.5. In a closed rectangle `B`, `d_f` is a
pseudometric; it is bounded by the oscillation on every compact connected set that contains the
two points; it is not smaller than the difference of the values; it vanishes on connected parts of
level sets; it changes by at most `2 sup |f - g|`; and it increases if the rectangle decreases. -/
def ContourDistance.Stmt : Prop :=
  ∀ (a b : Plane) (f : Plane → ℝ), (∀ i, a i ≤ b i) → ContinuousOn f (closedRect a b) →
    (∀ x ∈ closedRect a b, contourDist f (closedRect a b) x x = 0) ∧
    (∀ x ∈ closedRect a b, ∀ y ∈ closedRect a b,
      contourDist f (closedRect a b) x y = contourDist f (closedRect a b) y x ∧
      |f x - f y| ≤ contourDist f (closedRect a b) x y ∧
      (∀ E ⊆ closedRect a b, IsCompact E → IsConnected E → x ∈ E → y ∈ E →
        contourDist f (closedRect a b) x y ≤ osc f E) ∧
      (∀ E ⊆ closedRect a b, IsConnected E → x ∈ E → y ∈ E → (∀ z ∈ E, f z = f x) →
        contourDist f (closedRect a b) x y = 0) ∧
      (∀ z ∈ closedRect a b, contourDist f (closedRect a b) x z ≤
        contourDist f (closedRect a b) x y + contourDist f (closedRect a b) y z) ∧
      (∀ (g : Plane → ℝ) (ε : ℝ), ContinuousOn g (closedRect a b) →
        (∀ z ∈ closedRect a b, |f z - g z| ≤ ε) →
        |contourDist f (closedRect a b) x y - contourDist g (closedRect a b) x y| ≤ 2 * ε)) ∧
    ∀ a' b' : Plane, closedRect a' b' ⊆ closedRect a b →
      ∀ x ∈ closedRect a' b', ∀ y ∈ closedRect a' b',
        contourDist f (closedRect a b) x y ≤ contourDist f (closedRect a' b') x y

/-- §10.2: if every large component contains a point with `|f - b| > δ`, then the number
of large components is bounded uniformly in the height `b`. -/
def FinitelyManyComponents.Stmt : Prop :=
  ∀ (B : Set Plane), IsRegion B → ∀ (f : B → ℝ) (d δ : ℝ), Continuous f → 0 < d → 0 < δ →
    HasDeepComponents f d δ → ∃ n : ℕ, ∀ b : ℝ, (largeComponents f b d).encard ≤ n

/-- Corollary 1.1: the box dimensions can be computed with the mesh squares
of side `3^{-n}`, and they do not change under translations and dilations. -/
def BoxDimension.Stmt : Prop :=
  ∀ (K : Set Plane) (D : ℝ),
    (UpperBoxDimLE K D ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ({k | (K ∩ meshSquare ((3 : ℝ) ^ (-(n : ℤ))) k).Nonempty}.encard : ℝ≥0∞) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (n * (D + ε)))) ∧
    (LowerBoxDimGE K D ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((3 : ℝ) ^ (n * (D - ε))) ≤
        ({k | (K ∩ meshSquare ((3 : ℝ) ^ (-(n : ℤ))) k).Nonempty}.encard : ℝ≥0∞)) ∧
    ∀ (z : Plane) (c : ℝ), c ≠ 0 →
      (UpperBoxDimLE ((fun x => z + c • x) '' K) D ↔ UpperBoxDimLE K D) ∧
      (LowerBoxDimGE ((fun x => z + c • x) '' K) D ↔ LowerBoxDimGE K D)

end PlanarASD
