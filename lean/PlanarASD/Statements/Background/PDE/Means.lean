module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.SquareNorms
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Background on means over squares and on lines. They replace
the Fourier series in the proof of Lemma 5.5. All constants are absolute or depend on the exponents
only. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- The multiscale Poincaré inequality with the weights `(j+1) 3^{-j}`, for `H¹` and `H¹₀`
(Lemma 5.5). The proof uses piecewise linear test fields and no Fourier series. The series
converges, since `‖Π_j p‖ ≤ ‖p‖` in `L²`. -/
def MultiscalePoincare.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    (IsH1 (openSquare z l) u p →
      √(⨍ x in openSquare z l, (u x - ⨍ y in openSquare z l, u y) ^ 2) ≤
        C * l * ∑' j : ℕ, scaleWeight j * √(⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2)) ∧
    (IsH10 (openSquare z l) u p →
      √(⨍ x in openSquare z l, u x ^ 2) ≤
        C * l * ∑' j : ℕ, scaleWeight j * √(⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2))

/-- A function in `H¹(S)` is absolutely continuous on almost every horizontal and on almost
every vertical line, up to the ends (proof of Proposition 8.1, proof of Proposition 9.2, proof of
Proposition 3.4, §11.1). -/
def H1Slices.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    IsH1 (openSquare z l) u p →
    (∃ c : ℝ → ℝ, Measurable c ∧ ∀ᵐ x ∂volume.restrict (openSquare z l),
      u x = c (x 1) + ∫ t in (z 0 - l / 2)..(x 0), p !₂[t, x 1] 0) ∧
    ∃ c : ℝ → ℝ, Measurable c ∧ ∀ᵐ x ∂volume.restrict (openSquare z l),
      u x = c (x 0) + ∫ t in (z 1 - l / 2)..(x 1), p !₂[x 0, t] 1

/-- From the oscillation in the squares of `𝒟_j(S)` to the lines: the elementary replacement
of (5.7) and of the first half of Lemma 5.6. `C` depends on `s` and `θ` only.
The gradient `p` enters only through `u ∈ H¹(S)`: for `s ≥ 1/2` the bound on the oscillations alone
does not exclude jumps across the lines between the squares. -/
def CellsToLines.Stmt : Prop :=
  ∀ s θ : ℝ, 0 < s → s < θ → θ ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (A : ℝ) (u : Plane → ℝ) (p : Plane → Plane), 0 ≤ A →
      IsH1 (openSquare z 1) u p →
      (∀ j : ℕ, ∫ x in openSquare z 1, (u x - cellMean z 1 j u x) ^ 2 ≤
        A ^ 2 * (3 : ℝ) ^ (-(2 * θ * j))) →
      horizontalEnergy s (sideInterval z 1 0) (sideInterval z 1 1) u +
        verticalEnergy s (sideInterval z 1 0) (sideInterval z 1 1) u ≤ ENNReal.ofReal (C * A ^ 2)

/-- The seminorm of `H^s(S)` is bounded by the energies on lines: go from `x` to `y`
through a corner. The converse is Lemma 9.3 (i). -/
def LinesToSquare.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l →
    ∀ w : Plane → ℝ, AEStronglyMeasurable w (volume.restrict (openSquare z l)) →
      hsSeminormSq s (openSquare z l) w ≤ ENNReal.ofReal C *
        (horizontalEnergy s (sideInterval z l 0) (sideInterval z l 1) w +
          verticalEnergy s (sideInterval z l 0) (sideInterval z l 1) w)

/-- `H¹(S) ⊂ H^s(S)` for a square of side one (proof of Proposition 9.2). -/
def H1ToHs.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (u : Plane → ℝ) (p : Plane → Plane),
    IsH1 (openSquare z 1) u p →
      hsSeminormSq s (openSquare z 1) u ≤
        ENNReal.ofReal (C * ∫ x in openSquare z 1, ‖p x‖ ^ 2)

end PlanarASD
