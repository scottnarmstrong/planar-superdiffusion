module

public import PlanarASD.Defs.Motion
public import PlanarASD.Defs.Units

/-! Sections 13.2 to 13.4: the cost density against squares of functions, one ring, many nested
rings, and the two facts from which Proposition 3.7(ii) follows. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- **Lemma 13.3**, (13.13). Deterministic. Integrals over
a mesh square are written over its interior. `p` is the gradient of `w`. Input: `Poincare`. -/
def CostTrace.Stmt : Prop :=
  ∀ σ β γ : ℝ, 0 < σ → σ < β → β < γ → ∃ C : ℝ, 0 < C ∧
    ∀ r l₀ ν H K lam : ℝ, IsTriadic r → IsTriadic l₀ → r ≤ l₀ → l₀ ≤ 1 → r ^ γ ≤ ν → 1 ≤ H →
      1 ≤ K → 1 / 9 ≤ lam * H * l₀ ^ (2 - σ) → lam * H * l₀ ^ (2 - σ) ≤ 1 →
    ∀ (k₀ : Fin 2 → ℤ) (w e : Plane → ℝ) (p : Plane → Plane),
      IsH1 (openSquare (meshCentre l₀ k₀) l₀) w p → Measurable e → (∀ x, 0 ≤ e x) →
      (∀ x ∈ openSquare (meshCentre l₀ k₀) l₀, e x ≤ K * r ^ (3 * γ - 2)) →
      (∀ (l : ℝ) (k : Fin 2 → ℤ), IsTriadic l → r ≤ l → l ≤ l₀ →
        meshSquare l k ⊆ meshSquare l₀ k₀ →
        ∫ x in openSquare (meshCentre l k) l, e x ≤ K * H⁻¹ * l ^ β ∧
        ∫ x in openSquare (meshCentre l k) l,
            (w x - ⨍ y in openSquare (meshCentre l k) l, w y) ^ 2 ≤
          K * H * l ^ (2 - σ) * exitEnergy lam ν w p (openSquare (meshCentre l k) l)) →
      ∫ x in openSquare (meshCentre l₀ k₀) l₀, e x * w x ^ 2 ≤
        C * K ^ 2 * l₀ ^ (β - σ) * exitEnergy lam ν w p (openSquare (meshCentre l₀ k₀) l₀)

/-- **Lemma 13.4**, (13.14), for one stream. The event
`ℛ'` occurs in the form in which it is used: there is a pair `(V, q)` as in Proposition 3.3 with the
local bounds for `β`, `ξ` and a constant `K` (`HasLocalBounds`). The order is
`δ, N → β, ξ → K → r₁`; `r₁` does not depend on `ν` or the stream. The hypothesis `α < 1 - γ` is
`DimensionGtOne`. Inputs: `CostTrace`, `ExitEquation`, `ExitLaplace`, `ExitChebyshev`,
`LocalMaximumScaled`. -/
def RingExit.Stmt : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ α : ℝ, 0 < excess γ α → α < 1 - γ → ∀ δ N : ℝ, 0 < δ → δ ≤ 1 → 0 < N →
    ∃ β ∈ Ioo 0 γ, ∃ ξ ∈ Ioc (0 : ℝ) 1, ∀ K : ℝ, 0 < K → ∃ r₁ : ℝ, 0 < r₁ ∧
      ∀ r : ℝ, IsTriadic r → r ≤ r₁ → ∀ ν ∈ band γ r, ∀ (ψ : C(Plane, ℝ)) (V : Plane → ℝ)
        (q : Plane → Plane), IsBarrierPair V q → HasLocalCost γ (excess γ α) β ξ K ψ r V q →
        RelaxesAt γ α ξ r ν ψ → osc ψ (closedSquare 0 4) ≤ r⁻¹ →
        ∀ P, IsDiffusion ν ψ P → ∀ y : Plane, ‖y‖ ≤ 1 / 4 →
          P y (reaches 0 3 (r ^ δ * unitTime γ α r).toNNReal) ≤ ENNReal.ofReal (r ^ N)

/-- One event among many rings, (13.20), proof of Lemma 13.5, for any Borel set `R` of positive
probability that depends only on the increments in `{1/2 ≤ |x| ≤ 3/2}`: almost surely, for all large
`n`, it occurs in the units of some scale `j ∈ J_n`. Inputs: `ProductAnnuli` with `a = 2`,
`StreamInvariance`. -/
def RingSomewhere.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ R : Set C(Plane, ℝ), MeasurableSet R →
    (∀ z, DependsOnInc z {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2} (· ∈ R)) → EveryStream φ μ γ fun P ψ =>
      P {ω | ψ ω ∈ R} ≠ 0 → ∀ θ : ℝ, 0 < θ → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∃ j : ℕ,
        (1 + θ / 2) * n ≤ j ∧ (j : ℝ) ≤ (1 + θ) * n - 1 ∧ rebase γ 0 ((3 : ℝ) ^ j) (ψ ω) ∈ R

/-- The conclusion of Lemma 13.5, (13.19), for one `ν` and all streams. -/
def HasEnclosure (φ : Plane → ℝ) (μ : Measure ℝ) (γ α ν : ℝ) : Prop :=
  ∀ θ N : ℝ, 0 < θ → θ ≤ 1 → 0 < N → EveryStream φ μ γ fun P ψ =>
    ∀ᵐ ω ∂P, ∀ L, IsDiffusion ν (ψ ω) L → ∀ᶠ n : ℕ in atTop, ∀ y : Plane, ‖y‖ ≤ (3 : ℝ) ^ n →
      L y (reaches 0 ((3 : ℝ) ^ (n * (1 + θ))) ((3 : ℝ) ^ (n * walkExponent γ α)).toNNReal) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-(n * N)))

/-- **Lemma 13.5** for `F > 0`. Inputs: `RingExit`,
`Barrier`, `RingPositive`, `RingSomewhere`, `RelaxSquares`, `StreamHolder` (the oscillation),
`StreamRebase`, `DiffusionScaling`, `DimensionGtOne`. -/
def EnclosureRings.Stmt : Prop :=
  ForExponents fun φ μ γ α => 0 < excess γ α → ∀ ν : ℝ, 0 < ν → HasEnclosure φ μ γ α ν

/-- **Lemma 13.5** for `F ≤ 0`. Inputs: `ExitCrude`,
`LocalMaximumScaled`, `ExitEquation`, `ExitLaplace`, `ExitChebyshev`, `StreamGrowth`,
`StreamKernelExists` (joint measurability of `w` in the stream and the point). -/
def EnclosureCrude.Stmt : Prop :=
  ForExponents fun φ μ γ α => excess γ α ≤ 0 → ∀ ν : ℝ, 0 < ν → HasEnclosure φ μ γ α ν

/-- **Lemma 13.5**, (13.19). The null set and the threshold of `n`
depend on `ν`, `θ`, `N`. -/
def Enclosure.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ν : ℝ, 0 < ν → HasEnclosure φ μ γ α ν

/-- (13.21), proof of Proposition 3.7: the first bound in (3.12) with every power of `t`; the null
set does not depend on `N`. The bound of Proposition 3.7(ii) alone does not suffice for the moments.
Input: `Enclosure`. -/
def ExitPower.Stmt : Prop :=
  ForExponents fun φ μ γ α => EveryStream φ μ γ fun P ψ => ∀ ν ε : ℝ, 0 < ν → 0 < ε →
    ∀ᵐ ω ∂P, ∀ L, IsDiffusion ν (ψ ω) L → ∀ N : ℕ, ∀ᶠ t : ℝ≥0 in atTop, ∀ y : Plane,
      ‖y‖ ≤ (t : ℝ) ^ (1 / walkExponent γ α) →
        L y (reaches y ((t : ℝ) ^ (1 / walkExponent γ α + ε / 2)) t) ≤
          ENNReal.ofReal ((t : ℝ) ^ (-((N : ℝ) / 2)))

/-- Proof of Proposition 3.7, the crude bound for the moments: almost surely all moments of
`sup_{s ≤ t} |X_s|` grow at most like a power of `t`. The null set does not depend on `p`; the paper
has the power `6p + 1` for the moment of order `2p`. Inputs: `ExitCrude` with `ζ = 1`,
`StreamKernelExists`. -/
def MomentsPolynomial.Stmt : Prop :=
  ForExponents fun φ μ γ _ => EveryStream φ μ γ fun P ψ => ∀ ν : ℝ, 0 < ν →
    ∀ᵐ ω ∂P, ∀ L, IsDiffusion ν (ψ ω) L → ∀ p : ℝ, 0 < p → ∃ a : ℝ, ∀ᶠ t : ℝ≥0 in atTop,
      maximal L p t ≤ ENNReal.ofReal ((t : ℝ) ^ a)

end PlanarASD
