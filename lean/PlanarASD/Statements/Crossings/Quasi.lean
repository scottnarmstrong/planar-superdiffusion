module

public import PlanarASD.Defs.Annulus

/-! Proposition 6.1 (crossing probabilities), §6.1, and Proposition 7.1. The constants
of Proposition 6.1 are uniform for `γ` in a compact interval `[a,b] ⊂ (0,1)` (§6); `a = b` is
allowed. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- **Proposition 6.1 (i), product**: `p_{m+n}` is comparable with `p_m p_n`. `C` is chosen before
`γ`: the continuity of `α` needs this. -/
def QuasiMult.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc a b, EveryStream φ μ γ fun P ψ =>
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        C⁻¹ * crossProb P ψ m 0 * crossProb P ψ n 0 ≤ crossProb P ψ (m + n) 0 ∧
        crossProb P ψ (m + n) 0 ≤ C * crossProb P ψ m 0 * crossProb P ψ n 0

/-- **Proposition 6.1 (i), power law**: `p_n` is comparable with `3^{-αn}`. `C` is chosen before
`γ`, and `α` before the stream. -/
def QuasiPower.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc a b, ∃ α : ℝ, 0 < α ∧
      EveryStream φ μ γ fun P ψ => ∀ n : ℕ, 1 ≤ n →
        C⁻¹ * (3 : ℝ) ^ (-(α * n)) ≤ crossProb P ψ n 0 ∧
        crossProb P ψ n 0 ≤ C * (3 : ℝ) ^ (-(α * n))

/-- **Proposition 6.1 (i), continuity**: `α` is a continuous function of `γ`. The exponents are
given by their property, which determines them. -/
def QuasiCont.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ α : ℝ → ℝ, (∀ γ ∈ Ioo (0 : ℝ) 1, IsCrossingExponent φ μ γ (α γ)) →
      ContinuousOn α (Ioo 0 1)

/-- **Proposition 6.1 (ii)**: the change of the probability with the height. `b₀ ≤ 1` and `C` do not
depend on `n`, `h` or the stream; the letter `b` of the paper is `h` here. -/
def QuasiHeights.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ b₀ C : ℝ, 0 < b₀ ∧ b₀ ≤ 1 ∧ 0 < C ∧ ∀ γ ∈ Icc a b,
      EveryStream φ μ γ fun P ψ => ∀ n : ℕ, 1 ≤ n →
        (∀ h ∈ Icc 0 b₀, crossProb P ψ n (-h) - crossProb P ψ n h ≤ C * h * crossProb P ψ n 0) ∧
        ∀ h : ℝ, 0 ≤ h → crossProb P ψ n (-h) ≤ C * (1 + h) ^ C * crossProb P ψ n 0

/-- **Proposition 7.1, first part**: `α < 1 - γ`, that is, `D > 1`. -/
def DimensionGtOne.Stmt : Prop :=
  ForExponents fun _ _ γ α => α < 1 - γ

/-- **Proposition 7.1, second part**: no level set contains a Lipschitz path that is not constant.
One null set serves all heights and all paths. -/
def NoLipschitzLevel.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P, ∀ (c : unitInterval → Plane),
    (∃ K, LipschitzWith K c) → (∃ h, ∀ t, ψ ω (c t) = h) → ∀ s t, c s = c t

end PlanarASD
