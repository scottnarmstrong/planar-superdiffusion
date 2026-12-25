module

public import PlanarASD.Defs.Sites
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Section 10.3, most squares are stable (Lemma 10.4), and the squares that a contour meets (proof
of Proposition 10.1). The stream is `ψ̃`. The nets `Λ L` are an argument; they exist by
`PathNets`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- Step `u.stable.net`, proof of Lemma 10.4: almost surely, for all small triadic `L`, all mesh
squares of side `L` that meet `V` satisfy property (i) of a stable square, for both signs.
Inputs: `LongExcursions` in the annulus `{3 ≤ |x| ≤ 5}` with `d = 2`, `StreamInvariance`,
`StreamHolder`. -/
def StableNet.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ (C : ℝ) (Λ : ℝ → Set Plane),
    (∀ L ∈ Ioc (0 : ℝ) 1, IsSiteNet γ C L (Λ L)) →
    ∀ V : Set Plane, Bornology.IsBounded V → EveryTilde φ μ γ fun P ψ => ∀ᵐ ω ∂P,
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, IsTriadic L → L ≤ L₀ → ∀ k : Fin 2 → ℤ,
        (meshSquare L k ∩ V).Nonempty →
          NetMeetsCrossings (siteNet (Λ L) L k) (meshCentre L k) L (ψ ω) ∧
          NetMeetsCrossings (siteNet (Λ L) L k) (meshCentre L k) L fun x => -ψ ω x

/-- Step `u.unstable`, (10.6), proof of Lemma 10.4: property (ii) of a stable square fails in all
squares of a separated family `T` with probability at most `(C L^(3γ/100))^#T`. The constant does
not depend on `L`, `b` or `T`. The bound is for the outer measure. Inputs:
`IndependentCoordinatesTilde` with `N = 1`, `SobolevTools`, `Thresholds`. -/
def Unstable.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ C₀ : ℝ, ∃ C : ℝ, 0 < C ∧ EveryTilde φ μ γ fun P ψ =>
    ∀ L : ℝ, IsTriadic L → L ≤ 1 → ∀ Λ : Set Plane, IsSiteNet γ C₀ L Λ → ∀ (b : ℝ)
      (T : Finset (Fin 2 → ℤ)), IsSeparatedFamily L (T : Set (Fin 2 → ℤ)) →
      P {ω | ∀ k ∈ T, ¬ ∀ x ∈ siteNet Λ L k, ∀ y ∈ siteNet Λ L k,
        saddleGap γ L < |threshold (bigSite L 20 k) {x} {y} (ψ ω) - b| ∧
        saddleGap γ L < |thresholdBelow (bigSite L 20 k) {x} {y} (ψ ω) - b|} ≤
      ENNReal.ofReal (C * L ^ (3 * γ / 100)) ^ T.card

/-- **Lemma 10.4**, most squares are stable. Here `L = siteScale ω a`, `w = c₁ a^γ` with any
`c₁ > 0`, and the heights are `b = n w`. One null set and one `a₀` serve all heights and all
families. Inputs: `StableNet`, `Unstable`, `ConnectedFamilies`, `SeparatedFamilies`. -/
def StableSquares.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ (C : ℝ) (Λ : ℝ → Set Plane),
    (∀ L ∈ Ioc (0 : ℝ) 1, IsSiteNet γ C L (Λ L)) →
    ∀ V : Set Plane, Bornology.IsBounded V → ∀ d₀ ∈ Ioo (0 : ℝ) 1, ∀ ω ∈ Ioo (0 : ℝ) 1,
    ∀ c₁ M : ℝ, 0 < c₁ → EveryTilde φ μ γ fun P ψ => ∀ᵐ ω' ∂P, ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ a : ℝ, IsTriadic a → a ≤ a₀ → ∀ n : ℤ, |n * (c₁ * a ^ γ)| ≤ M →
        ∀ T : Finset (Fin 2 → ℤ), (touchGraph.induce (T : Set (Fin 2 → ℤ))).Connected →
          (∀ k ∈ T, (meshSquare (siteScale ω a) k ∩ V).Nonempty) →
          d₀ / (2 * siteScale ω a) ≤ T.card →
          T.card ≤ 2 * {k ∈ (T : Set (Fin 2 → ℤ)) |
            IsStableSquare (Λ (siteScale ω a)) γ (siteScale ω a) (n * (c₁ * a ^ γ)) (ψ ω') k}.ncard

/-- Proof of Proposition 10.1: the mesh squares of side `L` that meet a compact connected set form a
connected family, and there are at least `diam / (2 L)` of them. -/
def MeetingSquares.Stmt : Prop :=
  ∀ (Γ : Set Plane) (L : ℝ), IsCompact Γ → IsConnected Γ → 0 < L →
    ∃ T : Finset (Fin 2 → ℤ), (∀ k, k ∈ T ↔ (meshSquare L k ∩ Γ).Nonempty) ∧
      (touchGraph.induce (T : Set (Fin 2 → ℤ))).Connected ∧ Metric.diam Γ / (2 * L) ≤ T.card

end PlanarASD
