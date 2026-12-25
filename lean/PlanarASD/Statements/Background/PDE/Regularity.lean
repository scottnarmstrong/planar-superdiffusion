module

public import PlanarASD.Defs.Sobolev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Background on interior regularity in the plane. The proofs use the Courant-Lebesgue argument
(§9.2, proof of Proposition 9.2, §12.1, proof of Lemma 12.2). No theorem of the literature on
elliptic equations is needed. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

/-- Solutions have a continuous version in the interior, with a modulus of continuity that does not
depend on `ν` and `ψ`. It replaces [GT, Theorem 8.24] in §9.2 and in the proof of Proposition 9.2.
For `x = y` the left side is zero. -/
def InteriorModulus.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (U : Set Plane), IsOpen U → Bornology.IsBounded U →
    ∀ (ν : ℝ) (ψ u : Plane → ℝ) (p : Plane → Plane), 0 < ν → MemLp ψ ∞ (volume.restrict U) →
      IsWeakSolution U ν ψ 0 u p → ∃ v : Plane → ℝ, ContinuousOn v U ∧
        v =ᵐ[volume.restrict U] u ∧ ∀ (a : ℝ) (x y : Plane), 0 < a → Metric.closedBall x a ⊆ U →
          ‖x - y‖ ≤ a / 2 →
          (v x - v y) ^ 2 * Real.log (a / ‖x - y‖) ≤ C * ∫ x in U, ‖p x‖ ^ 2

/-- The local maximum of a nonnegative subsolution in the unit disk, for a stream of
oscillation at most `D`: Lemma 12.2 (§12.1) with the constant `C (1 + D/ν)`. -/
def LocalMaximum.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x : Plane) (ν D : ℝ) (ψ w : Plane → ℝ) (p : Plane → Plane), 0 < ν →
    ContinuousOn ψ (Metric.ball x 1) →
    (∀ y ∈ Metric.ball x 1, ∀ y' ∈ Metric.ball x 1, |ψ y - ψ y'| ≤ D) →
    IsH1 (Metric.ball x 1) w p → ContinuousOn w (Metric.ball x 1) →
    (∀ y ∈ Metric.ball x 1, 0 ≤ w y) →
    (∀ η r, IsH10 (Metric.ball x 1) η r → 0 ≤ᵐ[volume.restrict (Metric.ball x 1)] η →
      ∫ y in Metric.ball x 1, ⟪flux ν ψ p y, r y⟫ ≤ 0) →
    w x ≤ C * (1 + D / ν) * √(∫ y in Metric.ball x 1, w y ^ 2)

/-- Interior smoothness for a smooth stream (proof of Proposition 9.2). -/
def InteriorSmooth.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (ν : ℝ), 0 < ν → ∀ (ψ : Plane → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → MemLp ψ ∞ (volume.restrict U) →
    ∀ (u : Plane → ℝ) (p : Plane → Plane), IsWeakSolution U ν ψ 0 u p →
      ∃ v : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ v =ᵐ[volume.restrict U] u

/-- The potential of a curl free field in a convex open set (proof of Proposition 9.2). The proof is
`exists_potential`. -/
def CurlFreePotential.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → Convex ℝ U → ∀ F : Plane → Plane, ContDiffOn ℝ 1 F U →
    (∀ x ∈ U, (fderiv ℝ F x (EuclideanSpace.single 0 1)) 1 =
      (fderiv ℝ F x (EuclideanSpace.single 1 1)) 0) →
    ∃ v : Plane → ℝ, ∀ x ∈ U, HasGradientAt v (F x) x

end PlanarASD
