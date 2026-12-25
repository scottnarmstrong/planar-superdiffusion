module

public import PlanarASD.Defs.Units

/-! Section 13.5, the density at every time for `F ≥ 0`: Lemma 13.6 and Proposition 13.7. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- The assertion of Lemma 13.6 for the mesh squares whose side lies in `I r`. The exceptional event
is a measurable set; the threshold `r₁` depends neither on `ν` nor on the stream. -/
def HasTests (φ : Plane → ℝ) (μ : Measure ℝ) (γ α ξ N : ℝ) (I : ℝ → Set ℝ) : Prop :=
  ∃ r₁ : ℝ, 0 < r₁ ∧ EveryStream φ μ γ fun {Ω} _ P ψ => ∀ r : ℝ, IsTriadic r → r ≤ r₁ →
    ∀ ν ∈ band γ r, ∃ B : Set Ω, MeasurableSet B ∧ P B ≤ ENNReal.ofReal (r ^ N) ∧
      ∀ ω ∉ B, TestsAt γ α ξ r ν (I r) (ψ ω)

/-- **Lemma 13.6**, the squares of side `l < r^{1-2ζ}`: a fixed function `V₁` and
`q = ψ(x₀) J∇V`. One event serves all these squares. Input: `StreamHolder`. -/
def TestsSmall.Stmt : Prop :=
  ForExponents fun φ μ γ α => 0 ≤ excess γ α → ∀ ξ N ζ : ℝ, 0 < ξ → ξ ≤ 1 → 0 < N → 0 < ζ →
    ζ < min (ξ / 10) (γ / 2) → HasTests φ μ γ α ξ N fun r => Iio (r ^ (1 - 2 * ζ))

/-- **Lemma 13.6**, the squares of side `l ≥ r^{1-2ζ}`: a barrier in one of many small
squares. Inputs: `Barrier` with `β = γ/2` and `ξ/2`, `RingPositive`, `ProductSquares` (second
clause), `StreamRebase`. -/
def TestsLarge.Stmt : Prop :=
  ForExponents fun φ μ γ α => 0 ≤ excess γ α → ∀ ξ N ζ : ℝ, 0 < ξ → ξ ≤ 1 → 0 < N → 0 < ζ →
    ζ < min (ξ / 10) (γ / 2) → HasTests φ μ γ α ξ N fun r => Ici (r ^ (1 - 2 * ζ))

/-- **Lemma 13.6**, (13.22), for the squares of all sides. -/
def SquareTests.Stmt : Prop :=
  ForExponents fun φ μ γ α => 0 ≤ excess γ α → ∀ ξ N : ℝ, 0 < ξ → ξ ≤ 1 → 0 < N →
    HasTests φ μ γ α ξ N fun _ => univ

/-- The setting of the deterministic part of the proof of Proposition 13.7: the conclusions
of Lemma 13.2 for `-ψ` and of Lemma 13.6 with `ξ = δ/9` hold for the stream `ψ`, and
`u(s) = p_s^Λ(x, ·)`. -/
structure IsDensityData (γ α δ r ν : ℝ) (ψ : C(Plane, ℝ)) (P : Kernel Plane Path) (x : Plane)
    (u : ℝ → Plane → ℝ) : Prop where
  sublinear : IsSublinear ψ
  relaxes : RelaxesAt γ α (δ / 9) r ν fun y => -ψ y
  tests : TestsAt γ α (δ / 9) r ν univ ψ
  isDiffusion : IsDiffusion ν ψ P
  mem : x ∈ bigSquare r
  isKilledDensity : IsKilledDensity ν ψ P (bigSquare r) x u

/-- `S` holds for all exponents with `F ≥ 0` and all parameters `C₀`, `δ` of Proposition 13.7, with
a constant `C` and a threshold `r₁` that depend on these only, for all data and all times
`t ≤ C₀ H`. The hypothesis `α < 1 - γ` is `DimensionGtOne`. -/
def ForDensityData (S : (γ α δ r ν C t : ℝ) → (ℝ → Plane → ℝ) → Prop) : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ α : ℝ, 0 ≤ excess γ α → α < 1 - γ → ∀ C₀ δ : ℝ, 1 ≤ C₀ → 0 < δ →
    δ ≤ 1 / 10 → ∃ C r₁ : ℝ, 0 < C ∧ 0 < r₁ ∧ ∀ r : ℝ, IsTriadic r → r ≤ r₁ → ∀ ν ∈ band γ r,
      ∀ ψ P x u, IsDensityData γ α δ r ν ψ P x u → ∀ t : ℝ, 0 < t → t ≤ C₀ * unitTime γ α r →
        S γ α δ r ν C t u

/-- (13.25), proof of Proposition 13.7: averages over intervals of the lengths `h` and `2h`, with
the square of the norm integrated over `I = [t/2, 3t/4]`. The constant does not depend on
`h`, which may be arbitrarily small. Inputs: the data, `EvolutionEnergy`. -/
def DensityHalving.Stmt : Prop :=
  ForDensityData fun _ _ δ r _ C t u => ∀ h : ℝ, 0 < h → h ≤ r ^ δ * t →
    ∫⁻ s in Icc (t / 2) (3 * t / 4), ∫⁻ y in bigSquare r,
        ENNReal.ofReal ((timeMean h u s y - timeMean (2 * h) u s y) ^ 2) ≤
      ENNReal.ofReal (C * t * r ^ (-(δ / 3)) * (h / t) ^ (2 / 3 : ℝ) *
        ∫ y in bigSquare r, u (t / 2) y ^ 2)

/-- (13.33), proof of Proposition 13.7, with the square of the norm, `h₀ = r^δ t`. Inputs: the data,
`EvolutionEnergy`. -/
def DensityLongAverage.Stmt : Prop :=
  ForDensityData fun γ α δ r _ C t u => ∀ s ∈ Icc (t / 2) (3 * t / 4),
    ∫⁻ y in bigSquare r, ENNReal.ofReal (timeMean (r ^ δ * t) u s y ^ 2) ≤
      ENNReal.ofReal (C * (r ^ (2 * δ - δ / 9) * (∫ y in bigSquare r, u (t / 2) y ^ 2) +
        r ^ (-(10 * δ)) * (unitTime γ α r / t) ^ (2 / walkExponent γ α)))

/-- **Proposition 13.7**, the deterministic part. Inputs: `DensityHalving`,
`DensityLongAverage`, `EvolutionContinuous`, `EvolutionEnergy`, `KilledDensity` and
`DiffusionDensity` (the bound of Nash at the end of the iteration). -/
def DensityDecay.Stmt : Prop :=
  ForDensityData fun γ α δ r _ C t u => eLpNorm (u t) 2 (volume.restrict (bigSquare r)) ≤
    ENNReal.ofReal (C * r ^ (-(5 * δ)) * (unitTime γ α r / t) ^ (1 / walkExponent γ α))

/-- **Proposition 13.7**, (13.23). The exceptional event is a
measurable set, and depends neither on `x` nor on `t`. The function `u(t, ·) = p_t^Λ(x, ·)` is
unique, and exists by `KilledDensity`. -/
def DensityEveryTime.Stmt : Prop :=
  ForExponents fun φ μ γ α => 0 ≤ excess γ α → ∀ C₀ δ : ℝ, 1 ≤ C₀ → 0 < δ → δ ≤ 1 / 10 →
    ∃ C r₁ : ℝ, 0 < C ∧ 0 < r₁ ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ => ∀ r : ℝ, IsTriadic r →
      r ≤ r₁ → ∀ ν ∈ band γ r, ∃ B : Set Ω, MeasurableSet B ∧ Pr B ≤ ENNReal.ofReal (r ^ 2) ∧
        ∀ ω ∉ B, ∀ L, IsDiffusion ν (ψ ω) L → ∀ x ∈ bigSquare r, ∀ u,
          IsKilledDensity ν (ψ ω) L (bigSquare r) x u →
          ∀ t : ℝ, 0 < t → t ≤ C₀ * unitTime γ α r →
            eLpNorm (u t) 2 (volume.restrict (bigSquare r)) ≤
              ENNReal.ofReal (C * r ^ (-(5 * δ)) * (unitTime γ α r / t) ^ (1 / walkExponent γ α))

end PlanarASD
