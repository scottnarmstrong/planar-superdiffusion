module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.Cost
public import Mathlib.Topology.ContinuousMap.Basic

/-! The deterministic parts of the two lower bounds for `c` in §8.4 and §8.5 (proofs of
Proposition 8.1 and Lemma 8.2). The products are written in `[0,∞]`, so that no quotient occurs. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD

/-- Proof of Proposition 8.1, with Lemma 5.1: on the square `S` of side one with centre `(1,0)` a
barrier pair gives `e₁·C_ν(S)e₁ ≥ Σ⁻¹`, and `Σ` is at most the cost of the pair. The solution `u`
does not occur (its dependence on the stream is not needed). The proof uses `V = 1` on the left side
of `S`, `V = 0` on the right side, and `∇·q = 0`. Inputs:
`DirichletProblem`, `Replacement`, `H10MeanGrad`, `ResponseAttained`. -/
def BarrierResponse.Stmt : Prop :=
  ∀ (V : Plane → ℝ) (q : Plane → Plane), IsBarrierPair V q → ∀ (f : C(Plane, ℝ)) (ν : ℝ), 0 < ν →
    1 ≤ ENNReal.ofReal (responseForm (openSquare (EuclideanSpace.single 0 1) 1) ν f
        (EuclideanSpace.single 0 1)) *
      ∫⁻ x, ENNReal.ofReal (costDensity ν f (∇ V) q x)

/-- The number `Z` of the proof of Lemma 8.2, for the square of side one with centre `z`: the sum
over the scales `l = 3^{-(j+1)}` of `(∑_S |S| (osc_Ŝ f)² |C_ν(S)|)^{1/2}`. The square `Ŝ` of the
preceding division is replaced by the square of side `5l` with the centre of `S`, which contains
it. -/
noncomputable def scaleSum (z : Plane) (ν : ℝ) (f : Plane → ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, (∑ k : Fin 2 → Fin (3 ^ (j + 1)), ENNReal.ofReal (((9 : ℝ) ^ (j + 1))⁻¹ *
    osc f (closedSquare (subCentre z 1 (3 ^ (j + 1)) k) (5 / 3 ^ (j + 1))) ^ 2 *
    coarseNorm (cell z 1 (j + 1) k) ν f)) ^ (1 / 2 : ℝ)

/-- Proof of Lemma 8.2: the solution with the boundary values `x₁` has the energy `Σ ≤ 2ν + Z²`,
and `e₁·C_ν(Q)e₁ ≥ Σ⁻¹`. If `Z = ∞`, the statement says that the form is positive. Inputs:
`DirichletProblem`, `MeanResponse`, `H1Restrict`, `H10MeanGrad`, `ResponseAttained`. -/
def AffineResponse.Stmt : Prop :=
  ∀ (z : Plane) (f : C(Plane, ℝ)) (ν : ℝ), 0 < ν →
    1 ≤ ENNReal.ofReal (responseForm (openSquare z 1) ν f (EuclideanSpace.single 0 1)) *
      (ENNReal.ofReal (2 * ν) + scaleSum z ν f ^ 2)

end PlanarASD
