module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The norm of `H^s(B)`, `0 < s < 1`, for squares and rectangles `B`, and the seminorm on lines:
§5.3, §9. All squares of norms
take values in `[0,∞]`, so that nothing has to be assumed about `w`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- `[w]²_{H^s(B)}`, §9. -/
noncomputable def hsSeminormSq (s : ℝ) (B : Set Plane) (w : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (|w x - w y| ^ 2 / ‖x - y‖ ^ (2 + 2 * s))

/-- `‖w‖²_{H^s(B)}`, §5.3. -/
noncomputable def hsNormSq (s : ℝ) (B : Set Plane) (w : Plane → ℝ) : ℝ≥0∞ :=
  (∫⁻ x in B, ENNReal.ofReal (|w x| ^ 2)) + hsSeminormSq s B w

/-- `w ∈ H^s(B)`. For a rectangle `B` (Proposition 3.4, Proposition 3.5) the formula is that for
squares. -/
def MemHs (s : ℝ) (B : Set Plane) (w : Plane → ℝ) : Prop :=
  AEStronglyMeasurable w (volume.restrict B) ∧ hsNormSq s B w < ∞

/-- `[g]²_{H^s(I)}` for an interval `I`, §9. -/
noncomputable def lineSeminormSq (s : ℝ) (I : Set ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in I, ∫⁻ y in I, ENNReal.ofReal (|g x - g y| ^ 2 / |x - y| ^ (1 + 2 * s))

/-- `∫_{I₂} [w(·,y)]²_{H^s(I₁)} dy`, the energy on the horizontal lines of `I₁ × I₂`, Lemma 9.3. -/
noncomputable def horizontalEnergy (s : ℝ) (I₁ I₂ : Set ℝ) (w : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in I₂, lineSeminormSq s I₁ fun x => w !₂[x, y]

/-- `∫_{I₁} [w(x,·)]²_{H^s(I₂)} dx`, the energy on the vertical lines of `I₁ × I₂`, Lemma 9.3. -/
noncomputable def verticalEnergy (s : ℝ) (I₁ I₂ : Set ℝ) (w : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in I₁, lineSeminormSq s I₂ fun y => w !₂[x, y]

/-- The side of `openSquare z l` in the direction `i`. -/
def sideInterval (z : Plane) (l : ℝ) (i : Fin 2) : Set ℝ := Ioo (z i - l / 2) (z i + l / 2)

end PlanarASD
