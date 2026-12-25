module

public import PlanarASD.Defs.Square
public import PlanarASD.Defs.SquareNorms
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Lemma 9.3, functions of `H^s` on lines. The squares of the seminorms have values in
`[0,∞]`; the bounds are empty if a seminorm is infinite. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- **Lemma 9.3 (i)**: the energies of `w` on horizontal and vertical lines are bounded by its
seminorm in `H^s`. It is stated for a rectangle with the corners `a`, `b`, since the proof of
Proposition 3.5 needs this form; `L` bounds the quotients of the sides (`L = 1` for squares), and
the constant does not depend on the size. The proof is that of the paper with the height `τ/(2L)`
instead of `τ/2`, and works for all `s ∈ (0,1)`. -/
def LineSlices.Stmt : Prop :=
  ∀ s ∈ Ioo (0 : ℝ) 1, ∀ L : ℝ, 1 ≤ L → ∃ C : ℝ, 0 < C ∧ ∀ a b : Plane, (∀ i, a i < b i) →
    b 0 - a 0 ≤ L * (b 1 - a 1) → b 1 - a 1 ≤ L * (b 0 - a 0) → ∀ w : Plane → ℝ,
    AEStronglyMeasurable w (volume.restrict (closedRect a b)) →
      horizontalEnergy s (Ioo (a 0) (b 0)) (Ioo (a 1) (b 1)) w +
        verticalEnergy s (Ioo (a 0) (b 0)) (Ioo (a 1) (b 1)) w ≤
      ENNReal.ofReal C * hsSeminormSq s (closedRect a b) w

/-- **Lemma 9.3 (ii)**: the oscillation on a line is bounded by the seminorm; with squares. -/
def LineOsc.Stmt : Prop :=
  ∀ s ∈ Ioo (1 / 2 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℝ) (w : ℝ → ℝ), c < d →
    ContinuousOn w (Icc c d) → ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      ENNReal.ofReal (|w x - w y| ^ 2) ≤
        ENNReal.ofReal (C * (d - c) ^ (2 * s - 1)) * lineSeminormSq s (Icc c d) w

/-- **Lemma 9.3 (iii)**: the bound for `∫ (g - g(x)) w'` with a Hölder function `g`; with squares.
The function `w'` is the derivative of `w ∈ C¹(I)`. Input: `LineOsc`. -/
def LineYoung.Stmt : Prop :=
  ∀ s ∈ Ioo (1 / 2 : ℝ) 1, ∀ β ∈ Ioo (0 : ℝ) 1, 1 < s + β → ∃ C : ℝ, 0 < C ∧
    ∀ (c d G : ℝ) (w w' g : ℝ → ℝ), c < d → ContinuousOn w' (Icc c d) →
      (∀ t ∈ Icc c d, HasDerivWithinAt w (w' t) (Icc c d) t) →
      (∀ t ∈ Icc c d, ∀ t' ∈ Icc c d, |g t - g t'| ≤ G * |t - t'| ^ β) →
      ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
        ENNReal.ofReal (|∫ t in x..y, (g t - g x) * w' t| ^ 2) ≤
          ENNReal.ofReal (C * G ^ 2 * (d - c) ^ (2 * s + 2 * β - 1)) *
            lineSeminormSq s (Icc c d) w

end PlanarASD
