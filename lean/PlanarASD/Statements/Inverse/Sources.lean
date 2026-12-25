module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.SquareNorms

/-! Section 5.3, from squares to solutions: (5.6), Lemma 5.6, the numbers `B_ν(S)` and `K_ν(S)`, and
Lemma 5.7. Lemma 5.5(ii) is `MultiscalePoincare.Stmt`. Lemma 5.5(i) has no
statement of its own: its only use is Lemma 5.6, which follows from `CellsToLines.Stmt` and
`LinesToSquare.Stmt`. The stream is one continuous function. No constant depends on it or on `ν`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- **(5.6)**, §5.3: the means of the gradient of a solution on the squares of `𝒟_j(S)`.
Inputs: `MeanResponse`, `H1Restrict`, `H10Extend`. -/
def CellMeans.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z l) →
    ∀ (u : Plane → ℝ) (p : Plane → Plane), IsWeakSolution (openSquare z l) ν ψ 0 u p → ∀ j : ℕ,
      ⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2 ≤
        (⨆ k, coarseNorm (cell z l j k) ν ψ) * (ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2)

/-- **Lemma 5.6**, with the squares of the norms. The constant depends on
`σ` and `s` only. Inputs: `CellMeans`, `MultiscalePoincare`, `CellsToLines`, `LinesToSquare`. -/
def SquaresToSobolev.Stmt : Prop :=
  ∀ σ s : ℝ, 0 ≤ σ → σ < 1 → 0 < s → s < 1 - σ → ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (ν M : ℝ), 0 < ν → 0 ≤ M → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z 1) →
      (∀ (j : ℕ) (k : Fin 2 → Fin (3 ^ j)),
        coarseNorm (cell z 1 j k) ν ψ ≤ M ^ 2 * (3 : ℝ) ^ (2 * σ * j)) →
      ∀ (u : Plane → ℝ) (p : Plane → Plane), IsWeakSolution (openSquare z 1) ν ψ 0 u p →
        hsNormSq s (openSquare z 1) (fun x => u x - ⨍ y in openSquare z 1, u y) ≤
          ENNReal.ofReal (C * M ^ 2 * (ν * ∫ x in openSquare z 1, ‖p x‖ ^ 2))

/-- Step `u.BK`, §5.3: the series in (5.11) converge, `|C_ν(S)|^{1/2} ≤ B_ν(S) ≤ K_ν(S)`, all are
at most a constant times `ν^{-1/2}`, and they are the same for `ψ` and `-ψ`. With the weights
`(j+1) 3^{-j}` the constant `9/4` of the paper becomes `(9/4)²`. Inputs: `CoarseNormBounds`,
`SignSymmetry`. -/
def BKBounds.Stmt : Prop :=
  ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ, ContinuousOn ψ (closedSquare z l) →
    Summable (fun j : ℕ => scaleWeight j * ⨆ k, √(coarseNorm (cell z l j k) ν ψ)) ∧
    Summable (fun j : ℕ => scaleWeight j *
      ⨆ k, cellSumB (subCentre z l (3 ^ j) k) (l / 3 ^ j) ν ψ) ∧
    √(coarseNorm (openSquare z l) ν ψ) ≤ cellSumB z l ν ψ ∧
    cellSumB z l ν ψ ≤ cellSumK z l ν ψ ∧
    cellSumB z l ν ψ ≤ 9 / 4 * √ν⁻¹ ∧ cellSumK z l ν ψ ≤ (9 / 4) ^ 2 * √ν⁻¹ ∧
    cellSumB z l ν (fun x => -ψ x) = cellSumB z l ν ψ ∧
    cellSumK z l ν (fun x => -ψ x) = cellSumK z l ν ψ

/-- **(5.15)** with the dual potential of the proof of Lemma 5.7: for every unit vector `e` there
are `V` and `w` as in (5.14) with energy `κ ≤ |C_ν(S)|`, and `w` is small. Inputs: `DualPotential`,
`Unconstrained`, `CellMeans`, `SignSymmetry`, `MultiscalePoincare`. `C` is absolute. -/
def DualSize.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ : Plane → ℝ,
    ContinuousOn ψ (closedSquare z l) → ∀ e : Plane, ‖e‖ = 1 →
    ∃ V pV w r, IsH1 (openSquare z l) V pV ∧ IsH10 (openSquare z l) w r ∧
      (∀ ζ q, IsH1 (openSquare z l) ζ q →
        ∫ x in openSquare z l, inner ℝ (ν • pV x + ψ x • rot (r x)) (q x) =
          ∫ x in openSquare z l, inner ℝ e (q x)) ∧
      ν * ⨍ x in openSquare z l, ‖pV x + r x‖ ^ 2 ≤ coarseNorm (openSquare z l) ν ψ ∧
      √(⨍ x in openSquare z l, w x ^ 2) ≤
        C * l * cellSumB z l ν ψ * √(coarseNorm (openSquare z l) ν ψ)

/-- **Lemma 5.7**, (5.12). There is no condition
on the boundary values of `u`. The same holds for `-ψ` with the same numbers, by `SignSymmetry` and
`BKBounds`: apply the statement to `-ψ`. Input: `DualSize`. -/
def SourceGrad.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ f : Plane → ℝ,
    ContinuousOn ψ (closedSquare z l) → MemLp f 2 (volume.restrict (openSquare z l)) →
    ∀ (u : Plane → ℝ) (p : Plane → Plane), IsWeakSolution (openSquare z l) ν ψ f u p →
      ‖⨍ x in openSquare z l, p x‖ ≤
        C * √(coarseNorm (openSquare z l) ν ψ) * √(ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2) +
        C * √(coarseNorm (openSquare z l) ν ψ) * l * cellSumB z l ν ψ *
          √(⨍ x in openSquare z l, f x ^ 2)

/-- **Lemma 5.7**, (5.13). Inputs: `SourceGrad`,
`MultiscalePoincare`, `BKBounds`. -/
def SourceOsc.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ f : Plane → ℝ,
    ContinuousOn ψ (closedSquare z l) → MemLp f 2 (volume.restrict (openSquare z l)) →
    ∀ (u : Plane → ℝ) (p : Plane → Plane), IsWeakSolution (openSquare z l) ν ψ f u p →
      √(⨍ x in openSquare z l, (u x - ⨍ y in openSquare z l, u y) ^ 2) ≤
        C * l * cellSumK z l ν ψ * √(ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2) +
        C * l ^ 2 * cellSumK z l ν ψ ^ 2 * √(⨍ x in openSquare z l, f x ^ 2)

end PlanarASD
