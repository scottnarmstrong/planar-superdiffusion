module

public import PlanarASD.Defs.Evolution

/-! Estimates with explicit dependence on the oscillation of the stream: the local maximum at every
radius, the decay of the exit function (12.11), and Nash's inequality. Paper: §12.1, proof of
Lemma 12.3, §13.1.

`w` is a subsolution, `𝓛_ν w ≥ 0`, if `∫ (νI + ψJ)∇w · ∇η ≤ 0` for all `η ≥ 0` in `H¹₀`. The
function `1 - λu`, where `u` is the solution for the right side `1`, is the function `w` of
(12.6). -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

/-- The local maximum at every radius. Lemma 12.2 is `LocalMaximum.Stmt` of
`Statements/Background/PDE/Regularity` (radius one); this is its rescaled form (13.9), §13.1, for
`w(x + ρ ·)` and `ψ(x + ρ ·)`. It is also used in the proof of Lemma 12.3. The constant is
absolute. -/
def LocalMaximumScaled.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x : Plane) (ν D ρ : ℝ) (ψ w : Plane → ℝ) (p : Plane → Plane), 0 < ν → 0 < ρ →
    ContinuousOn ψ (Metric.ball x ρ) →
    (∀ y ∈ Metric.ball x ρ, ∀ y' ∈ Metric.ball x ρ, |ψ y - ψ y'| ≤ D) →
    IsH1 (Metric.ball x ρ) w p → ContinuousOn w (Metric.ball x ρ) →
    (∀ y ∈ Metric.ball x ρ, 0 ≤ w y) →
    (∀ η r, IsH10 (Metric.ball x ρ) η r → 0 ≤ᵐ[volume.restrict (Metric.ball x ρ)] η →
      ∫ y in Metric.ball x ρ, ⟪flux ν ψ p y, r y⟫ ≤ 0) →
    w x ≤ C * (1 + D / ν) / ρ * √(∫ y in Metric.ball x ρ, w y ^ 2)

/-- The energy estimate (12.11), proof of Lemma 12.3, for `w = 1 - λ u` in the square with centre
`z` and half side `L`. The constant is absolute. -/
def ExitEnergyDecay.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ν ω lam L : ℝ) (ψ u : Plane → ℝ) (z : Plane) (k : ℕ), 0 < ν → 0 < lam →
    0 < L → 1 ≤ k → Continuous ψ →
    (∀ y ∈ openSquare z (2 * L), ∀ y' ∈ openSquare z (2 * L), |ψ y - ψ y'| ≤ ω) →
    IsDirichletSolution ν ψ (openSquare z (2 * L)) lam (fun _ => 1) u →
    ∫ x in openSquare z L, (1 - lam * u x) ^ 2 ≤
      4 * L ^ 2 * (C * k ^ 2 * (ν + ω) ^ 2 / (ν * lam * L ^ 2)) ^ k

/-- `LocalMaximumScaled.Stmt` and `ExitEnergyDecay.Stmt` together, at the centre of the square: the
common step of the two parts of the proof of Lemma 12.3 and of the fourth moments of the particle.
The power of `1 + ω/ν` does not depend on `k`, so that a large `k` wins against it. -/
def ExitDecayAtCentre.Stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ K : ℝ, 0 < K ∧
    ∀ (ν ω lam L : ℝ) (ψ u : Plane → ℝ) (z : Plane), 0 < ν → 0 < lam → 0 < L → Continuous ψ →
    (∀ y ∈ openSquare z (2 * L), ∀ y' ∈ openSquare z (2 * L), |ψ y - ψ y'| ≤ ω) →
    ContinuousOn u (openSquare z (2 * L)) →
    IsDirichletSolution ν ψ (openSquare z (2 * L)) lam (fun _ => 1) u →
    (1 - lam * u z) ^ 2 ≤ K * (1 + ω / ν) ^ 2 * ((ν + ω) ^ 2 / (ν * lam * L ^ 2)) ^ k

/-- Nash's inequality in the plane, §12.1, for `H¹₀` of an open set. -/
def NashInequality.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane), IsOpen U →
    IsH10 U u p → IntegrableOn u U →
    (∫ x in U, u x ^ 2) ^ 2 ≤ C * (∫ x in U, |u x|) ^ 2 * ∫ x in U, ‖p x‖ ^ 2

/-- The bound of Nash for the semigroup in a square, §12.1: from `L²` to `L^∞` with the norm
`C (νt)^{-1/2}`. By `EvolutionDuality.Stmt` the norm from `L¹` to `L²` has the same bound, and
the two together give (12.9). The stream does not enter the constant. -/
def EvolutionNash.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ν l t : ℝ) (ψ f : Plane → ℝ) (u : ℝ → Plane → ℝ) (z : Plane), 0 < ν →
    0 < t → Continuous ψ → MemLp f 2 (volume.restrict (openSquare z l)) →
    IsDirichletEvolution ν ψ (openSquare z l) f u →
    eLpNorm (u t) ⊤ (volume.restrict (openSquare z l)) ≤
      ENNReal.ofReal (C * (ν * t) ^ (-(1 / 2) : ℝ)) *
        eLpNorm f 2 (volume.restrict (openSquare z l))

end PlanarASD
