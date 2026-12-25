module

public import PlanarASD.Defs.Units

/-! Section 13.1, units and first estimates: (13.4), Lemmas 13.1 and 13.2. (13.9) is
`LocalMaximumScaled`, (13.10) is `ExitChebyshev`. "For all small `r`" is `∃ r₁ > 0`, before the
stream, `r` and `ν`. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- The rescaled and translated streams of §13.1 and of the proofs of Proposition 12.6 and
Lemma 13.6, and `-ψ`, are again streams of the model on the same probability space. So every
statement of the form `EveryStream` applies to them. This is the invariance of the law of `ψ`
(§1.1) in the form of a shift of the noise; compare `StreamInvariance`. -/
def StreamRebase.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun P ψ =>
    (∀ (z : Plane) (n : ℤ), IsStream φ μ γ P fun ω => rebase γ z ((3 : ℝ) ^ n) (ψ ω)) ∧
    IsStream φ μ γ P fun ω => -ψ ω

/-- (13.4), §13.1: the hypothesis of Proposition 12.6 with `r^{-ζ} H` in place of `H`, for
every `ν` in the band. The constants depend on `ζ`; Theorem B enters Section 13 only here (its upper
half) and through the bound of `c` for `F < 0`. Inputs: `TheoremB`, `StreamExists`,
`MeanInvMonotone`, `CoarseNormBounds`, `Moments`, `DimensionGtOne`. -/
def BandMoments.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ζ : ℝ, 0 < ζ → ∃ K : ℝ → ℝ, EveryStream φ μ γ fun P ψ =>
    ∀ r : ℝ, IsTriadic r → r ≤ 1 → ∀ ν ∈ band γ r,
      HasInverseMoments P ψ ν (r ^ (-ζ) * unitTime γ α r) (timeGap γ α) K

/-- **Lemma 13.1**, (13.6). Here `ν` is fixed, and the
constant depends on it. Inputs: `ExitLarge`, `BandMoments`, `StreamRebase`, `DiffusionScaling`. -/
def ExitCrude.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ν ζ N : ℝ, 0 < ν → 0 < ζ → 0 < N → ∃ C : ℝ, 0 < C ∧
    EveryStream φ μ γ fun Pr ψ => ∀ (T : ℝ≥0) (ρ : ℝ) (y : Plane), 1 ≤ T → 0 < ρ →
      MeanProbLE Pr ν ψ y (fun _ => reaches y ρ T) (ENNReal.ofReal
        (C * ((T : ℝ) ^ ((1 + max (excess γ α) 0) / walkExponent γ α + ζ) / ρ) ^ N))

/-- **Lemma 13.2**, for `ψ` and `-ψ`. The exceptional event `B` is a measurable set. The threshold
`r₁` depends neither on `ν` nor on the stream. The weights in `K_ν` change the constants `3` and `9`
only. Inputs: `BandMoments`, `SourceOsc`, `BKBounds`, `CoarseNormBounds`. -/
def RelaxSquares.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ξ N : ℝ, 0 < ξ → ξ ≤ 1 → 0 < N → ∃ r₁ : ℝ, 0 < r₁ ∧
    EveryStream φ μ γ fun {Ω} _ P ψ => ∀ r : ℝ, IsTriadic r → r ≤ r₁ → ∀ ν ∈ band γ r,
      ∃ B : Set Ω, MeasurableSet B ∧ P B ≤ ENNReal.ofReal (r ^ N) ∧ ∀ ω ∉ B,
        RelaxesAt γ α ξ r ν (ψ ω) ∧ RelaxesAt γ α ξ r ν fun x => -ψ ω x

end PlanarASD
