module

public import PlanarASD.Defs.LocalConstants
public import PlanarASD.Defs.Parameters

/-! Section 12.2, exit from large squares: Lemmas 12.5 and 12.7 and Proposition 12.6. Constants
stand before the stream, `ν`, `H` and `R`. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- The number `A_P` as a function of the position of `P` and of the stream (proof of Lemma 12.8):
it is jointly measurable, it depends only on the increments of the stream, it is the same for `-ψ`,
and it is finite. Inputs: `InverseContinuous`, `InverseScaling`, `SignSymmetry`, `BKBounds`. -/
def LocalBoundMeasurable.Stmt : Prop :=
  ∀ ν H σ ζ : ℝ, 0 < ν → 0 < H → 0 ≤ σ / 2 + ζ →
    (Measurable fun q : Plane × C(Plane, ℝ) => localBound ν H σ ζ q.1 q.2) ∧
    ∀ f : C(Plane, ℝ), ∀ z : Plane,
      (∀ y, localBound ν H σ ζ z (recentre y f) = localBound ν H σ ζ (y + z) f) ∧
      localBound ν H σ ζ z (fun x => -f x) = localBound ν H σ ζ z f ∧
      localBound ν H σ ζ z f < ⊤

/-- **Lemma 12.5**, the numbers `A_P`. `P` is any
square of side one, with the centre `z`. The weights `(j+1) 3^{-j}` in `K_ν` do not matter for the
geometric series. Inputs: `LocalBoundMeasurable`, `CoarseNormBounds`. -/
def LocalInverse.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ σ ∈ Ioc 0 γ, ∀ K : ℝ → ℝ, ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧
    EveryStream φ μ γ fun P ψ => ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ H : ℝ, 1 ≤ H →
      HasInverseMoments P ψ ν H σ K → ∀ z : Plane,
        ∫⁻ ω, localBound ν H σ (localGap γ) z (ψ ω) ^ q ∂P ≤ ENNReal.ofReal C

/-- **Lemma 12.5**, the numbers `M_P`: one splitting of the stream for all squares `P` of side one,
with a measurable upper bound `M` of the constant in every `P`. The paper takes
`Y_j = ψ_{≤ 3^{-j}}`, the sum of the shells `l ≤ 3^{-j}`. No constant depends on `ν` or `H`. Inputs:
`PartFieldExists`, `ShellSmooth`, `ShellsLaw`, `LongShells`. -/
def LocalSplitting.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ P ψ =>
    ∃ Y : ℕ → Ω → C(Plane, ℝ), ∀ z : Plane, ∃ M : Ω → ℝ, Measurable M ∧ (∀ ω, 1 ≤ M ω) ∧
      (∀ᵐ ω ∂P, IsSplitBound γ (localGap γ) (M ω) z (ψ ω) fun j => Y j ω) ∧
      ∫⁻ ω, ENNReal.ofReal (M ω ^ q) ∂P ≤ ENNReal.ofReal C

/-- The function `w(x) = 𝐄^x[e^{-λτ}]` of §12.2, §13.1 and the proof of Lemma 13.4 as a weak
solution of `𝓛_ν w = λ w` in a square, without boundary values. Input:
`ExitLaplace` (the equation of `1 - w` against test functions; the stream is bounded on the square,
so all of `H¹₀` is allowed). -/
def ExitEquation.Stmt : Prop :=
  ∀ (ν l lam : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) (z : Plane), 0 < ν → Continuous ψ →
    IsDiffusion ν ψ P → 0 < l → 0 < lam →
    ∃ p, IsWeakSolution (openSquare z l) ν ψ
      (fun x => -(lam * exitLaplace P (openSquare z l) lam x))
      (exitLaplace P (openSquare z l) lam) p

/-- **Lemma 12.7**, (12.17), for one stream, one splitting and every solution in `(-m, m)²`;
`λ = H⁻¹`. The constant depends on `δ`, `γ` and `σ` only. Inputs: `SourceGrad`,
`SourceOsc`, `BKBounds`, `H1Restrict`. -/
def ExitAbsorb.Stmt : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ σ ∈ Ioc 0 γ, ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ H : ℝ, 1 ≤ H → ∀ m : ℕ, 1 ≤ m → ∀ (ψ : C(Plane, ℝ))
      (Y : ℕ → Plane → ℝ) (A : ℝ), IsLocalConstant γ σ ν H m ψ Y A →
      ∀ (w : Plane → ℝ) (p : Plane → Plane),
        IsWeakSolution (openSquare 0 (2 * m)) ν ψ (fun x => -(H⁻¹ * w x)) w p →
        ∀ ρ ρ' : ℝ, 0 < ρ → ρ < ρ' → ρ' ≤ m →
          exitEnergy H⁻¹ ν w p (openSquare 0 (2 * ρ)) ≤
            δ * exitEnergy H⁻¹ ν w p (openSquare 0 (2 * ρ')) +
            C * A ^ 11 * (H / (ρ' - ρ)) * (1 + H / (ρ' - ρ)) ^ 2 *
              (H⁻¹ * ∫ x in openSquare 0 (2 * ρ'), w x ^ 2)

/-- The two iterations of the proof of Proposition 12.6 for one stream: a solution with `|w| ≤ 1` is
small near the centre. Here `H ≤ 4 m`, as in the paper (`H ≤ R ≤ 4 m`). Input: `ExitAbsorb`. -/
def ExitDecay.Stmt : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ σ ∈ Ioc 0 γ, ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ H : ℝ, 1 ≤ H → ∀ m : ℕ, 1 ≤ m → H ≤ 4 * m → ∀ (ψ : C(Plane, ℝ))
      (Y : ℕ → Plane → ℝ) (A : ℝ), IsLocalConstant γ σ ν H m ψ Y A →
      ∀ (w : Plane → ℝ) (p : Plane → Plane), (∀ x, |w x| ≤ 1) →
        IsWeakSolution (openSquare 0 (2 * m)) ν ψ (fun x => -(H⁻¹ * w x)) w p →
        ⨍ x in openSquare 0 (m / 2), w x ^ 2 ≤ C * (A ^ 11 * (H / m)) ^ n

/-- (12.21), proof of Proposition 12.6, with `T` for the time `H`: the exit from a disk is averaged
over the starting points in `(-m/4, m/4)²`. Inputs: `DiffusionTranslate`, `ExitChebyshev`,
`ExitLaplace`, `StreamKernelExists` and `DiffusionUnique` (measurability), `StreamInvariance`. -/
def ExitMeanStart.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun {Ω} _ Pr ψ => ∀ (ν R : ℝ) (T : ℝ≥0) (m : ℕ),
    0 < ν → 0 < T → 1 ≤ m → 2 * m ≤ R →
    ∀ Q : Ω → Kernel Plane Path, (∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) →
      AEMeasurable (fun ω => Q ω 0 (reaches 0 R T)) Pr ∧
      ∫⁻ ω, Q ω 0 (reaches 0 R T) ∂Pr ≤ ENNReal.ofReal (Real.exp 1) * ∫⁻ ω, ENNReal.ofReal
        √(⨍ x in openSquare 0 (m / 2), exitLaplace (Q ω) (openSquare 0 (2 * m)) (T : ℝ)⁻¹ x ^ 2) ∂Pr

/-- **Proposition 12.6**, exit from large squares. The family `C_q = K q` of the hypothesis comes
before the constant; `ν`, `H` and `R` come after it. -/
def ExitLarge.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ σ ∈ Ioc 0 γ, ∀ K : ℝ → ℝ, ∀ N ε : ℝ, 0 < N → 0 < ε → ∃ C : ℝ, 0 < C ∧
    EveryStream φ μ γ fun Pr ψ => ∀ ν ∈ Ioc (0 : ℝ) 1, ∀ H : ℝ, 1 ≤ H →
      HasInverseMoments Pr ψ ν H σ K → ∀ R : ℝ, 1 ≤ R →
        MeanProbLE Pr ν ψ 0 (fun _ => reaches 0 R H.toNNReal)
          (ENNReal.ofReal (C * (H ^ (1 + ε) / R) ^ N))

end PlanarASD
