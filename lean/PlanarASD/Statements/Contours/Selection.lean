module

public import PlanarASD.Defs.Narrow
public import PlanarASD.Defs.Parameters
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Lemma 9.1, solutions with a small dissipation, and the first step of the proof of
Proposition 3.4: these solutions are not almost constant in the inner square. The square `Q`
is any square of side one. -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarASD

/-- **Lemma 9.1**: solutions with a small dissipation and bounded norms in `H^s`. The numbers `ν_j`,
`δ_j`, `N_s` are deterministic. The event `E` is measurable, since it is defined by countably
many matrices `C_ν(S)`; on it there are infinitely many `j` (which depend on `ω`) with a solution
`u`, whose gradient is `p`, and one `u` serves all `s < s_b = 1 - γ(1-b)/2`. No measurable choice is
claimed.
Inputs: `MeanInvMonotone`, `InverseMean`, `CoarseInvForm`, `CoarseNormBounds`, `Moments`,
`OneConstant`, `InverseContinuous`, `ResponseAttained`, `SquaresToSobolev`. -/
def Selection.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ b ∈ Ico (0 : ℝ) 1, EveryStream φ μ γ fun {Ω} _ P ψ =>
    (¬ ∃ M : ℝ, ∀ ν ∈ Ioc (0 : ℝ) 1, ν ^ b * meanInv P (fun ω => ψ ω) ν ≤ M) → ∀ z : Plane,
    ∃ (ν δ : ℕ → ℝ) (N : ℝ → ℝ) (E : Set Ω), (∀ j, 0 < ν j) ∧ Tendsto ν atTop (𝓝 0) ∧
      Tendsto δ atTop (𝓝 0) ∧ MeasurableSet E ∧ 0 < P E ∧
      ∀ ω ∈ E, ∃ᶠ j in atTop, ∃ (u : Plane → ℝ) (p : Plane → Plane),
        IsWeakSolution (openSquare z 1) (ν j) (ψ ω) 0 u p ∧ ∫ x in openSquare z 1, u x = 0 ∧
        1 / 2 ≤ ∫ x in openSquare z 1, p x 0 ∧
        ν j * ∫ x in openSquare z 1, ‖p x‖ ^ 2 ≤ δ j ∧
        ∀ s : ℝ, 0 < s → s < 1 - γ * (1 - b) / 2 →
          hsNormSq s (openSquare z 1) u ≤ ENNReal.ofReal (N s ^ 2)

/-- A step in the proof of Proposition 3.4, for every function in `H¹(Q)` that is continuous in the
open square: the mean slope is seen between the vertical sides of `Q(2a)`, up to
an error that is small with `a`. Inputs: `H1Slices`, `LineSlices`, `LineOsc`. -/
def InnerSlope.Stmt : Prop :=
  ∀ s ∈ Ioo (1 / 2 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane), ∀ a ∈ Ioc (0 : ℝ) (1 / 8),
    ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z 1) u p →
      ContinuousOn u (openSquare z 1) →
      ENNReal.ofReal |(∫ x in openSquare z 1, p x 0) -
        ∫ y in (z 1 - 1 / 2 + 2 * a)..(z 1 + 1 / 2 - 2 * a),
          (u !₂[z 0 + 1 / 2 - 2 * a, y] - u !₂[z 0 - 1 / 2 + 2 * a, y])| ≤
      ENNReal.ofReal (C * (a ^ (s - 1 / 2) + a ^ (1 / 2 : ℝ))) * hsSize s z u

end PlanarASD
