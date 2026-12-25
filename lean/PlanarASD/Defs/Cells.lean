module

public import PlanarASD.Defs.Inverse
public import PlanarASD.Defs.Square
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The partitions `𝒟_j(S)`, the means `Π_j g` on their squares, the norm `|C_ν(S)|` and the numbers
`B_ν(S)`, `K_ν(S)` of (5.11): §5.1, Lemma 5.3, §5.3. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarASD

/-- The squares of `𝒟_j(S)` for the square `S` with centre `z` and side `l`: `3^{2j}` open squares
of side `3^{-j} l` (§5.1). The lines between them are a null set. -/
noncomputable def cell (z : Plane) (l : ℝ) (j : ℕ) (k : Fin 2 → Fin (3 ^ j)) : Set Plane :=
  openSquare (subCentre z l (3 ^ j) k) (l / 3 ^ j)

/-- `Π_j g` (§5.3): on each square of `𝒟_j(S)` it is the mean of `g` there. It is zero outside `S`
and on the lines between the squares. -/
noncomputable def cellMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Plane) (l : ℝ)
    (j : ℕ) (g : Plane → E) (x : Plane) : E :=
  ∑ k, (cell z l j k).indicator (fun _ => ⨍ y in cell z l j k, g y) x

/-- The operator norm `|C_ν(U)|` for the Euclidean norm of the plane (Lemma 5.3). -/
noncomputable def coarseNorm (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (coarseInv U ν ψ)‖

/-- The weights `(j + 1) 3^{-j}` in the sums over the scales. The paper has `3^{-j}` in
(5.8) and (5.11); see `docs/differences.md`. Their sum is `9/4`. -/
noncomputable def scaleWeight (j : ℕ) : ℝ := (j + 1) * (3 : ℝ)⁻¹ ^ j

/-- The number `B_ν(S)` of (5.11), §5.3, with the weights `scaleWeight`; `S` is the square with
centre `z` and side `l`. The series converges for a stream which is continuous on the closed
square (`BKBounds.Stmt`). -/
noncomputable def cellSumB (z : Plane) (l ν : ℝ) (ψ : Plane → ℝ) : ℝ :=
  ∑' j : ℕ, scaleWeight j * ⨆ k, √(coarseNorm (cell z l j k) ν ψ)

/-- The number `K_ν(S)` of (5.11), §5.3, with the weights `scaleWeight`. -/
noncomputable def cellSumK (z : Plane) (l ν : ℝ) (ψ : Plane → ℝ) : ℝ :=
  ∑' j : ℕ, scaleWeight j * ⨆ k, cellSumB (subCentre z l (3 ^ j) k) (l / 3 ^ j) ν ψ

end PlanarASD
