module

public import PlanarASD.Defs.Layers
public import PlanarASD.Defs.Square

/-! The steps of Proposition 6.1 after the ratio (§6.7, §6.8), and the two statements for the count
(§6.9). The constants are uniform for `γ` in a compact interval `[a,b] ⊂ (0,1)` (§6). The
proposition itself is in `Statements/Crossings/Quasi.lean`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- The lower bound in Proposition 6.1 (i): two crossings with good ends are joined by a shift. The
upper bound is in `QuasiMult.proof_of`. Inputs:
`CrossRatio`, `CrossLayered`, `ConcentricComparison` for (6.20) and (6.21), `AccessList` for
both circles, `CurveShift` with `r = 3^m`, `StreamShift`, `AnnulusNormFacts`, `StreamHolder`,
`StreamInvariance`, `CrossScaling`, `CrossingEvents`. -/
def QuasiLower.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc a b, EveryStream φ μ γ fun P ψ =>
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        crossProb P ψ m 0 * crossProb P ψ n 0 ≤ C * crossProb P ψ (m + n) 0

/-- "The exponent is positive", proof of Proposition 6.1: `p_n ≤ θ^n` with `θ < 1`. Inputs:
`ProductAnnuli` with `a = 1`, `StreamSupport`, `CrossScaling`, `CrossingEvents`. -/
def CrossDecay.Stmt : Prop :=
  ForModels fun φ μ γ => ∃ θ ∈ Ioo (0 : ℝ) 1, EveryStream φ μ γ fun P ψ =>
    ∀ n : ℕ, 1 ≤ n → crossProb P ψ n 0 ≤ θ ^ n

/-- Proof of Proposition 6.1: `p_n(γ)` is a continuous function of `γ` for each `n`. Take all
streams for one noise. Inputs: `IsonormalExists`, `PartFieldExists`, `StreamGammaLimit`,
`StreamExists` (the law), `HeightLoss`, `CrossingEvents`. -/
def CrossContinuous.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℝ → ℝ, ContinuousOn p (Ioo 0 1) ∧ ∀ γ ∈ Ioo (0 : ℝ) 1,
      EveryStream φ μ γ fun P ψ => crossProb P ψ n 0 = p γ

/-- (6.25) and (6.26), proof of Proposition 6.1, part of step `u.heights`. `C` depends neither on
`g` nor on `n` and `h`; the letter `b` of the paper is `h` here. Inputs:
`IndependentCoordinates` with one function, `SobolevTools`, `Thresholds`, `CrossingEvents`. -/
def HeightLoss.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc a b, EveryStream φ μ γ fun P ψ =>
      ∀ g n : ℕ, 1 ≤ g → 1 ≤ n → ∀ h : ℝ, 0 ≤ h →
        crossProb P ψ n (-h) - crossProb P ψ n h ≤
          C * h * ∑ j ∈ Finset.range n, (3 : ℝ) ^ (-(γ * j)) *
            P.real {ω | ψ ω ∈ remainingCross g n j h}

/-- "The remaining annuli", proof of Proposition 6.1, part of step `u.heights`, under the hypothesis
of the induction (6.24). `g` and `C` are chosen before `γ`, `n`, `h`. Inputs: `CrossRatio`,
`QuasiMult`, `CrossLayered`, `ConcentricComparison`, `CrossScaling`, `CrossingEvents`. -/
def RemainingAnnuli.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ (g : ℕ) (C : ℝ), 1 ≤ g ∧ 0 < C ∧ ∀ γ ∈ Icc a b,
      EveryStream φ μ γ fun P ψ => ∀ n : ℕ, 1 ≤ n → ∀ h ∈ Icc (0 : ℝ) 1,
        (∀ l : ℕ, 1 ≤ l → l < n → ∀ h' ∈ Icc 0 h, crossProb P ψ l (-h') ≤ 2 * crossProb P ψ l 0) →
        ∀ j < n, P.real {ω | ψ ω ∈ remainingCross g n j h} ≤ C * crossProb P ψ n 0

/-- **Lemma 6.11**, for any centre and any triadic inner radius. The three families are
`(p,q) = (1,0)`, `(0,1)`, `(1,1)`. The number `h₀` may be smaller than `b₀` of Proposition 6.1.
Inputs: `CrossRatio`, `QuasiHeights`, `CrossLayered` (`CrossingLayers.proof_of`). -/
def CrossingLayers.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ h₀ A : ℝ, 0 < h₀ ∧ 1 ≤ A ∧ ∀ γ ∈ Icc a b,
      EveryStream φ μ γ fun P ψ => ∀ (z : Plane) (r : ℝ) (n p q : ℕ) (h : ℝ), IsTriadic r →
        1 ≤ n → p ≤ 1 → q ≤ 1 → 1 ≤ p + q → |h| ≤ h₀ →
        IsLayered P ψ z (annulusLayers z r n p q) A (crossingAt z r (3 ^ n * r) (r ^ γ * h))

/-- **Lemma 6.12**, access from the outer circle. The end points are named in the event `accessTo`,
which is a Borel set, so that one pair `ζ` of the finitely many can be chosen in the applications.
The probability of the failure is relative to `p_n`. Inputs: `EndField` and `CrossRatio` (step
`u.endall`), `QuasiHeights` (step `u.margin`), `AccessList`, `StreamHolder`, `CrossScaling`,
`CrossingEvents`. -/
def AccessOuter.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∀ η : ℝ, 0 < η →
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ Z : Finset Plane, (∀ x ∈ Z, ‖x‖ = 1) ∧ ∀ γ ∈ Icc a b,
      (∀ n ζ, MeasurableSet (accessTo γ κ n ζ)) ∧ EveryStream φ μ γ fun P ψ => ∀ n : ℕ, 1 ≤ n →
        P {ω | ψ ω ∈ crossingAt 0 ((3 : ℝ) ^ n)⁻¹ 1 0 ∧
          ∀ ζ : ℤˣ → Plane, (∀ σ, ζ σ ∈ Z) → ψ ω ∉ accessTo γ κ n ζ} ≤
        ENNReal.ofReal (η * crossProb P ψ n 0)

end PlanarASD
