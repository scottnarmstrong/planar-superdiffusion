module

public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.RandomTime

/-! Section 12.4, the density at a given time: Proposition 12.10. The exponent `κ` is `γ/2` as in
the proof; it does not depend on `q` (the proof of Proposition 3.7 chooses `q` after `κ`). -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- (12.32) and (12.33), proof of Proposition 12.10, with `δ = γ/8`. The set `F` contains the
streams of `𝒮` that are fast at the scale `b`; it is given as a Borel set, because the event is
about the stream seen from the particle. Inputs: `ExitOne`, `DiffusionScaling`, `StreamRebase`,
`DiffusionEnvironment`, `StreamKernelExists`, `SublinearMeasurable`. -/
def FastRare.Stmt : Prop :=
  ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
    ∀ N : ℝ, 0 < N → ∃ C : ℝ, 0 < C ∧ ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ b : ℝ, IsTriadic b →
      ν ^ (1 / γ) < b → b ≤ 1 → ∃ F : Set C(Plane, ℝ), MeasurableSet F ∧
        (∀ f : C(Plane, ℝ), IsSublinear f → f ∉ F → ∀ L, IsDiffusion ν f L →
          L 0 (reaches 0 (b ^ (1 - γ / 8)) (b ^ (2 - γ)).toNNReal) ≤ 2⁻¹) ∧
        EveryStream φ μ γ fun Pr ψ => ∀ t : ℝ≥0,
          MeanProbLE Pr ν ψ 0 (fun ω => {X | recentre (X t) (ψ ω) ∈ F})
            (ENNReal.ofReal (C * b ^ N))

/-- (12.34), proof of Proposition 12.10, for one stream: if the stream seen from `X_t` is not in
`F`, then the particle stays near `X_t` for the time `b^{2-γ}` with probability at least `1/2`.
The constant is absolute. Inputs: `TwoTimesOccupation`, `DiffusionTranslate`, `OccupationSwap`, the
Markov property. -/
def SlowStay.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1,
    ∀ (ψ : C(Plane, ℝ)) (P : Kernel Plane Path) (p : ℝ → Plane → Plane → ℝ), IsSublinear ψ →
      IsDiffusion ν ψ P → IsTransitionDensity P p → ∀ F : Set C(Plane, ℝ), MeasurableSet F →
      (∀ a : Plane, recentre a ψ ∉ F → ∀ L, IsDiffusion ν (recentre a ψ) L →
        L 0 (reaches 0 (b ^ (1 - γ / 8)) (b ^ (2 - γ)).toNNReal) ≤ 2⁻¹) →
      ∀ t : ℝ≥0, 1 / 9 ≤ t → t ≤ 1 → ∀ y : Plane,
        ENNReal.ofReal (b ^ (2 - γ)) * P 0 {X | ‖X t - y‖ ≤ b ∧ recentre (X t) ψ ∉ F} ≤
          ENNReal.ofReal C * ∫⁻ v in Metric.ball y (3 * b ^ (1 - γ / 8)),
            timeDensity p ((timeLaw ν).conv (timeLaw ν)) 0 v

/-- The second bound in (12.31), proof of Proposition 12.10: Proposition 12.10(ii) for `ν ≤ 1` and
`1/9 ≤ t ≤ 1`, with `κ = γ/2`. The random constant `A` is a countable sum of measurable terms.
Inputs: `FastRare`, `SlowStay`, `TwoTimesMoments`, `ExitOne`, `DiffusionDensity`,
`StreamSublinear`. -/
def SmallBallsUnit.Stmt : Prop :=
  ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
    ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ => ∀ ν ∈ Ioc (0 : ℝ) 1,
      ∀ t : ℝ≥0, 1 / 9 ≤ t → t ≤ 1 → ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 1 ≤ A ω) ∧
        ∫⁻ ω, ENNReal.ofReal (A ω ^ q) ∂Pr ≤ ENNReal.ofReal C ∧
        ∀ᵐ ω ∂Pr, ∀ L, IsDiffusion ν (ψ ω) L → ∀ y : Plane, ∀ b ∈ Ioc (0 : ℝ) 1,
          L 0 {X | ‖X t - y‖ ≤ b} ≤ ENNReal.ofReal (A ω * b ^ (γ / 2))

/-- **Proposition 12.10(i)**, the occupation time of small balls. The number `q` of the paper plays
no role here. `R = t^{1/(2-γ)}`. -/
def SmallBallsOccupation.Stmt : Prop :=
  ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
    ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ => ∀ ν t ρ : ℝ, 0 < ν →
      ν ^ ((2 - γ) / γ) ≤ t → 0 < ρ →
      ∀ Q : Ω → Kernel Plane Path, (∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) →
        AEMeasurable (fun ω => ∫⁻ s in Icc t (4 * t), Q ω 0 {X | ‖X s.toNNReal‖ ≤ ρ}) Pr ∧
        ∫⁻ ω, (∫⁻ s in Icc t (4 * t), Q ω 0 {X | ‖X s.toNNReal‖ ≤ ρ}) ∂Pr ≤
          ENNReal.ofReal (C * t * (ρ / t ^ (1 / (2 - γ))) ^ 2)

/-- **Proposition 12.10(ii)**, with `κ = γ/2`, which comes before `q`. The random variable `A` may
depend on `ν` and `t`, the constant does not. -/
def SmallBalls.Stmt : Prop :=
  ForModels fun φ μ γ => (EveryStream φ μ γ fun P ψ => BoundedMean P ψ) →
    ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ => ∀ (ν : ℝ) (t : ℝ≥0),
      0 < ν → ν ^ ((2 - γ) / γ) ≤ t → ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 1 ≤ A ω) ∧
        ∫⁻ ω, ENNReal.ofReal (A ω ^ q) ∂Pr ≤ ENNReal.ofReal C ∧
        ∀ᵐ ω ∂Pr, ∀ L, IsDiffusion ν (ψ ω) L → ∀ y : Plane, ∀ b ∈ Ioc (0 : ℝ) 1,
          L 0 {X | ‖X t - y‖ ≤ b * (t : ℝ) ^ (1 / (2 - γ))} ≤ ENNReal.ofReal (A ω * b ^ (γ / 2))

end PlanarASD
