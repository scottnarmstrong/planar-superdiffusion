module

public import PlanarASD.Defs.Sobolev
public import Mathlib.MeasureTheory.Integral.Average

/-! Background on `H¹(U)` and `H¹₀(U)`. The paper uses these facts without a proof (§5.1, proof of
Proposition 3.3, §12.1, proof of Lemma 12.3, proof of Lemma 12.7). `IsH1 U u p` speaks about the
pair of `u` and its gradient `p`; both are determined almost everywhere in `U` only. -/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarASD

/-- The weak gradient is unique. -/
def WeakGradUnique.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u : Plane → ℝ) (p q : Plane → Plane),
    IsH1 U u p → IsH1 U u q → p =ᵐ[volume.restrict U] q

/-- Restriction to a smaller open set. -/
def H1Restrict.Stmt : Prop :=
  ∀ (U V : Set Plane), IsOpen V → V ⊆ U → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    IsH1 U u p → IsH1 V u p

/-- Extension by zero (proof of Lemma 11.3, proof of Lemma 11.4). -/
def H10Extend.Stmt : Prop :=
  ∀ (U V : Set Plane), IsOpen U → IsOpen V → U ⊆ V → ∀ (w : Plane → ℝ) (r : Plane → Plane),
    IsH10 U w r → IsH10 V (U.indicator w) (U.indicator r)

/-- Multiplication by a test function maps `H¹(U)` into `H¹₀(U)` (proof of Proposition 3.3,
proof of Lemma 12.3, proof of Lemma 13.4). -/
def H1Cutoff.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u : Plane → ℝ) (p : Plane → Plane) (χ : Plane → ℝ),
    IsH1 U u p → IsTest U χ →
      IsH10 U (fun x => χ x * u x) (fun x => χ x • p x + u x • ∇ χ x)

/-- The positive part, in `H¹(U)` and in `H¹₀(U)` (§12.1; used with `WeakMaximum.Stmt`). -/
def PositivePart.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    (IsH1 U u p → IsH1 U (fun x => max (u x) 0) ({x | 0 < u x}.indicator p)) ∧
    (IsH10 U u p → IsH10 U (fun x => max (u x) 0) ({x | 0 < u x}.indicator p))

/-- The Poincaré inequalities on a square, for `H¹₀` and for the difference to the mean
(§5.1, proof of Lemma 5.7, proof of Lemma 13.3). `C` is absolute. -/
def Poincare.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    (IsH10 (openSquare z l) u p →
      ∫ x in openSquare z l, u x ^ 2 ≤ C * l ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2) ∧
    (IsH1 (openSquare z l) u p →
      ∫ x in openSquare z l, (u x - ⨍ y in openSquare z l, u y) ^ 2 ≤
        C * l ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2)

/-- The gradient of a function in `H¹₀` has mean zero (proof of Lemma 5.2). -/
def H10MeanGrad.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → Bornology.IsBounded U → ∀ (w : Plane → ℝ) (r : Plane → Plane),
    IsH10 U w r → ∫ x in U, r x = 0

/-- A constant in the stream does not change the equation (proof of Lemma 5.3). -/
def ConstantSkew.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u w : Plane → ℝ) (p r : Plane → Plane),
    IsH1 U u p → IsH10 U w r → ∫ x in U, ⟪rot (p x), r x⟫ = 0

/-- Integration by parts for the smooth part `k` of the stream (proof of Lemma 12.7). -/
def SkewParts.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u k η : Plane → ℝ) (p : Plane → Plane),
    IsH1 U u p → ContDiff ℝ 1 k → IsTest U η →
      ∫ x in U, k x * u x * ⟪rot (p x), ∇ η x⟫ =
        2⁻¹ * ∫ x in U, u x ^ 2 * ⟪∇ k x, rot (∇ η x)⟫

end PlanarASD
