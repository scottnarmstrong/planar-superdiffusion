module

public import PlanarASD.Defs.CellsRing

/-! Section 11.2, mean gradients on small squares: Lemmas 11.2 and 11.3. `B` is the
square with centre `z` and side `s`. The paper has `σ = (1+γ)/4`; the statements hold for every `σ`
in the stated range. -/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace PlanarASD

/-- **Lemma 11.2(i)**; `p` is the gradient of `w`. Input: `MultiscalePoincare` on the
squares of `𝒟_i(B)`; its weights are `(j+1) 3^{-j}`, and the series still converges. -/
def CellNormPoincare.Stmt : Prop :=
  ∀ σ ∈ Ioo (0 : ℝ) (1 / 2), ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (s : ℝ), 0 < s →
    ∀ (w : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z s) w p → ∀ i : ℕ,
      √(∫ x in openSquare z s, (w x - cellMean z s i w x) ^ 2) ≤
        C * s * (3 : ℝ) ^ (-((1 - σ) * i)) * cellNorm σ z s p

/-- **Lemma 11.2(ii)**, (11.6) with (11.7). The
number `A` bounds `s |∇H|` and `s² |∇²H|` on the closed square. `p`, `q` are the gradients of `w`,
`v`. The derivatives of `H ∈ C²(B̄)` are those within the closed square; it is convex with interior
points, so they are unique up to the boundary, and for a function that is `C²` in the plane they are
the usual ones. Either `H = 0` on `∂B`, or `v ∈ H¹₀(B)`. Input: `CellNormPoincare`. -/
def CellNormSkew.Stmt : Prop :=
  ∀ σ ∈ Ioo (0 : ℝ) (1 / 2), ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (s : ℝ), 0 < s →
    ∀ (w v : Plane → ℝ) (p q : Plane → Plane), IsH1 (openSquare z s) w p →
      IsH1 (openSquare z s) v q → ∀ (H : Plane → ℝ) (A : ℝ),
      ContDiffOn ℝ 2 H (closedSquare z s) →
      (∀ x ∈ closedSquare z s,
        s * ‖iteratedFDerivWithin ℝ 1 H (closedSquare z s) x‖ ≤ A ∧
          s ^ 2 * ‖iteratedFDerivWithin ℝ 2 H (closedSquare z s) x‖ ≤ A) →
      ((∀ x ∈ closedSquare z s, x ∉ openSquare z s → H x = 0) ∨ IsH10 (openSquare z s) v q) →
      |∫ x in openSquare z s, H x * ⟪rot (p x), q x⟫| ≤
        C * A * cellNorm σ z s p * cellNorm σ z s q

/-- **Lemma 11.3**. The equation of `v` has the
stream `-ψ`, and the bounds of `C_ν` are for `ψ`, which has the same matrices. No constant. Inputs:
`DirichletProblem`, `CellMeans`, `H10MeanGrad`, `H10Extend`, `H1Restrict`. -/
def RoughSource.Stmt : Prop :=
  ∀ σ : ℝ, 0 ≤ σ → ∀ (z : Plane) (s ν a b : ℝ), 0 < s → 0 < ν → 0 ≤ a → 0 ≤ b →
    ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z s) →
    (∀ (i : ℕ) (k : Fin 2 → Fin (3 ^ i)),
      coarseNorm (cell z s i k) ν ψ ≤ a ^ 2 * (3 : ℝ) ^ (2 * σ * i)) →
    ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z s) v p →
      (∀ w r, IsH10 (openSquare z s) w r →
        |∫ x in openSquare z s, ⟪flux ν (fun y => -ψ y) p x, r x⟫| ≤ b * cellNorm σ z s r) →
      cellNorm σ z s p ≤ a * √(ν * ∫ x in openSquare z s, ‖p x‖ ^ 2) + 2 * a ^ 2 * b

end PlanarASD
