module

public import PlanarASD.Defs.RandomTime
public import PlanarASD.Defs.Units

/-! Section 13.6, spreading and occupation: the facts from which Proposition 3.7(iii)
and (3.14) follow, for `F ≥ 0` and for `F < 0`. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- (13.34), §13.6, in the units of scale `n`: the exit from `Λ_n` up to the time `C₀ H_n`.
Inputs: `ExitCrude` with `ζ = 1/4`, `StreamRebase`, `DiffusionScaling`. -/
def FarExit.Stmt : Prop :=
  ForExponents fun φ μ γ α => 0 ≤ excess γ α → ∀ ν C₀ N : ℝ, 0 < ν → 0 < C₀ → 0 < N →
    ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun Pr ψ => ∀ n : ℕ,
      MeanProbLE Pr (unitVisc γ ν n) (fun ω => rebase γ 0 ((3 : ℝ) ^ n) (ψ ω)) 0
        (fun _ => (stays (bigSquare (unitScale γ ν n))
          (C₀ * unitTime γ α (unitScale γ ν n)).toNNReal)ᶜ)
        (ENNReal.ofReal (C * (3 : ℝ) ^ (-(n * N / 2))))

/-- (13.36), §13.6: the mean probability of a set at the time `s` is at most its area times the
mean of `‖p_{s/2}(0, ·)‖²`, for every stream of the model. Inputs: `DensityChapmanKolmogorov`,
`DensityDuality`, `StreamRebase`, `DiffusionTranslate`, `DensityMeasurable`. -/
def MeanDensity.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun Pr ψ => ∀ ν : ℝ, 0 < ν →
    ∀ Q p, IsParticleFamily Pr ν ψ Q p → ∀ (s : ℝ≥0) (B : Set Plane), 0 < s → MeasurableSet B →
      AEMeasurable (fun ω => Q ω 0 {X | X s ∈ B}) Pr ∧
      ∫⁻ ω, Q ω 0 {X | X s ∈ B} ∂Pr ≤
        volume B * ∫⁻ ω, (∫⁻ v, ENNReal.ofReal (p ω (s / 2) 0 v) ^ 2) ∂Pr

/-- (13.37), §13.6, in the units of scale `n`; "`r_n` is small" is `n ≥ n₀`. The constant
and `n₀` depend on `ν`, `c₀`, `C₀`, `δ`. Inputs: `DensityEveryTime`, `FarExit` with `N = 2`,
`KilledDensity`, `DiffusionDensity`. -/
def MeanNorm.Stmt : Prop :=
  ForExponents fun φ μ γ α => 0 ≤ excess γ α → ∀ ν c₀ C₀ δ : ℝ, 0 < ν → 0 < c₀ → 0 < C₀ → 0 < δ →
    δ ≤ 1 / 10 → ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ EveryStream φ μ γ fun Pr ψ => ∀ n : ℕ, n₀ ≤ n →
      ∀ Q p, IsParticleFamily Pr (unitVisc γ ν n) (fun ω => rebase γ 0 ((3 : ℝ) ^ n) (ψ ω)) Q p →
      ∀ s : ℝ, c₀ * unitTime γ α (unitScale γ ν n) ≤ s → s ≤ C₀ * unitTime γ α (unitScale γ ν n) →
        ∫⁻ ω, (∫⁻ v, ENNReal.ofReal (p ω s 0 v) ^ 2) ∂Pr ≤
          ENNReal.ofReal (C * unitScale γ ν n ^ (-(10 * δ)))

/-- (13.38), proof of Proposition 3.7, for `F < 0`, at the times `t_k` with `η = 2zε`; the exponent
is half of the one in the paper, `κ₀ε/2` with `κ₀ = γ/2`, and so the constant is absorbed. Inputs:
`SmallBalls` (with `q` chosen after `κ₀` and `ε`), `TheoremB`. -/
def SpreadAtTimes.Stmt : Prop :=
  ForExponents fun φ μ γ α => excess γ α < 0 → ∀ ν ε : ℝ, 0 < ν → 0 < ε → ε < 1 / 4 →
    EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P, ∀ L, IsDiffusion ν (ψ ω) L → ∀ᶠ k : ℕ in atTop,
      let t := spreadTimes (2 * walkExponent γ α * ε) k
      ∀ y : Plane, L 0 {X | ‖X t.toNNReal - y‖ ≤ 3 * t ^ (1 / walkExponent γ α - ε)} ≤
        ENNReal.ofReal (t ^ (-(γ * ε / 8)))

/-- Proof of Proposition 3.7, for `F < 0`: between two of the times `t_k` the particle does not move
far. Inputs: `ExitCrude` with `ζ = ε/2`, `DiffusionEnvironment`, `DiffusionTranslate`,
`StreamKernelExists`, the Markov property. -/
def SpreadBetween.Stmt : Prop :=
  ForExponents fun φ μ γ α => excess γ α < 0 → ∀ ν ε : ℝ, 0 < ν → 0 < ε → ε < 1 / 4 →
    EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P, ∀ L, IsDiffusion ν (ψ ω) L → ∀ᶠ k : ℕ in atTop,
      let t := spreadTimes (2 * walkExponent γ α * ε) k
      L 0 {X | ∃ s : ℝ≥0, (s : ℝ) ≤ t ^ (1 - 2 * walkExponent γ α * ε) ∧
        t ^ (1 / walkExponent γ α - ε) ≤ ‖X (t.toNNReal + s) - X t.toNNReal‖} ≤
        ENNReal.ofReal t⁻¹

end PlanarASD
