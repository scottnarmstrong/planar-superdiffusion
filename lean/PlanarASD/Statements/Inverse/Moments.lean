module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.Parameters

/-! Section 5.2: the steps of the proof of Proposition 3.1 (`Moments.Stmt`), and Lemma 5.4.
`X_S = |C_y(S)| / (N^γ c(N^γ y))` is written without the division by `N^γ c(N^γ y)`, and moments are
integrals with values in `[0,∞]`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- The `k`-th largest of finitely many numbers (proof of Proposition 3.1): the largest number that
is a lower bound of `k` of them. It is `0` if there are fewer than `k` numbers. -/
noncomputable def kthLargest {ι : Type*} (k : ℕ) (X : ι → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (T : Finset ι) (_ : T.card = k), ⨅ i ∈ T, X i

/-- The first step of the proof of Proposition 3.1: a finite sum is at most `k` times the largest
term plus the number of terms times the `k`-th largest one. -/
def SumOfLargest.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (k : ℕ), 1 ≤ k → ∀ X : ι → ℝ≥0∞,
    ∑ i, X i ≤ k * (⨆ i, X i) + Fintype.card ι * kthLargest k X

/-- **Many large terms**, proof of Proposition 3.1, the general part: if `k` of the variables exceed
`τ` at the same time with probability at most `(2/τ)^{2p}`, then the `k`-th largest one
has a `p`-th moment of at most `2^p (1 + n^k)`, where `n` is the number of variables. -/
def KthLargestMoment.Stmt : Prop :=
  ∀ (p : ℝ), 1 ≤ p → ∀ (ι : Type) [Fintype ι] (k : ℕ), ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ≥0∞), (∀ i, Measurable (X i)) →
    (∀ T : Finset ι, T.card = k → ∀ τ : ℝ, 2 ≤ τ →
      P {ω | ∀ i ∈ T, ENNReal.ofReal τ < X i ω} ≤ ENNReal.ofReal ((2 / τ) ^ (2 * p))) →
    ∫⁻ ω, kthLargest k (fun i => X i ω) ^ p ∂P ≤
      ENNReal.ofReal (2 ^ p * (1 + (Fintype.card ι : ℝ) ^ k))

/-- **Many large terms**, proof of Proposition 3.1, the probabilistic part, in the subdivision of
the unit square into `9^m` squares of side `3^{-m}`. The number `k` depends on `p`
and on the model and not on `m` or `y`. Inputs: Lemma 4.7(ii), `InverseLocal`, `InverseLaw`,
`InverseMean`, `CoarseNormBounds`. -/
def ManyLargeTerms.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ p : ℝ, 1 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ EveryStream φ μ γ fun P ψ =>
    ∀ (m : ℕ) (y : ℝ), 0 < y → ∀ T : Finset (Fin 2 → Fin (3 ^ m)), T.card = k →
    ∀ τ : ℝ, 2 ≤ τ →
      P {ω | ∀ i ∈ T, τ * ((3 : ℝ) ^ (γ * m) * meanInv P (fun ω => ψ ω) ((3 : ℝ) ^ (γ * m) * y)) <
        coarseNorm (cell 0 1 m i) y (ψ ω)} ≤ ENNReal.ofReal ((2 / τ) ^ (2 * p))

/-- **The recursion** `a(y) ≤ ½ a(N^γ y) + C`, proof of Proposition 3.1, for the normalized moments
`a(y) = E[|C_y(Q)|^p]^{1/p} / c(y)`. Here `N = 3^m` is fixed. Inputs: `ManyLargeTerms`,
`KthLargestMoment`, `SumOfLargest`, `Subadditive`, `InverseLaw`, `MeanInvMonotone`. -/
def MomentRecursion.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ p : ℝ, 1 / (1 - γ) < p → ∃ m : ℕ, 1 ≤ m ∧ ∃ C : ℝ, 0 < C ∧
    EveryStream φ μ γ fun P ψ => ∀ y : ℝ, 0 < y →
      eLpNorm (fun ω => coarseNorm (openSquare 0 1) y (ψ ω)) (ENNReal.ofReal p) P /
          ENNReal.ofReal (meanInv P (fun ω => ψ ω) y) ≤
        2⁻¹ * (eLpNorm (fun ω => coarseNorm (openSquare 0 1) ((3 : ℝ) ^ (γ * m) * y) (ψ ω))
          (ENNReal.ofReal p) P /
            ENNReal.ofReal (meanInv P (fun ω => ψ ω) ((3 : ℝ) ^ (γ * m) * y))) + ENNReal.ofReal C

/-- **Lemma 5.4**. The smallest number `A` is the
supremum of the quotients over all squares of `𝒟_j(Q)`, `l = 3^{-j}`; it is a countable supremum of
measurable functions with values in `[0,∞]`. `Q` is any square of side one, and `C` does not depend
on `Q` or `ν`. Inputs: `Moments`, `MeanInvMonotone`. -/
def OneConstant.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ ε q : ℝ, 0 < ε → 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun P ψ =>
    ∀ (z : Plane) (ν : ℝ), 0 < ν →
      ∫⁻ ω, (⨆ (j : ℕ) (k : Fin 2 → Fin (3 ^ j)),
        ENNReal.ofReal (coarseNorm (cell z 1 j k) ν (ψ ω) /
          ((3 : ℝ) ^ ((γ + ε) * j) * meanInv P (fun ω => ψ ω) (ν * (3 : ℝ) ^ (γ * j))))) ^ q ∂P ≤
        ENNReal.ofReal C

end PlanarASD
