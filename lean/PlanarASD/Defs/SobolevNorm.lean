module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The norms of `Ḣ^s` and `H^s` in the plane, §4.2. The transform of Mathlib has the factor
`e^{-2πi x·ξ}`: with `ξ = 2π η` the square of the norm of `Ḣ^s` in the paper is `(2π)^{2s+2}` times
`homSobolevSq s`, and the two squares of the norm of `H^s` are comparable, with constants that are
uniform for `s` in bounded intervals. All statements that use these norms have a constant in front
of them. They are read at functions in `C_c^∞` only. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace PlanarASD

/-- The square of the norm of `Ḣ^s`, up to the factor `(2π)^{2s+2}`. -/
noncomputable def homSobolevSq (s : ℝ) (H : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * s) * ‖𝓕 (fun x => (H x : ℂ)) ξ‖ₑ ^ 2

/-- The square of the norm of `H^s`, up to constants. -/
noncomputable def sobolevSq (s : ℝ) (H : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 (fun x => (H x : ℂ)) ξ‖ₑ ^ 2

end PlanarASD
