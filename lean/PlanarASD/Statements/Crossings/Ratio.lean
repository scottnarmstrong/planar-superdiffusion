module

public import PlanarASD.Defs.Layers
public import PlanarASD.Defs.SobolevNorm
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-! Shifts along curves (§6.5), norms on many annuli and the ratio of crossing probabilities (§6.6).
The constants are uniform for `γ` in a compact interval `[a,b] ⊂ (0,1)` (§6). -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- **Lemma 6.7**, with the rescaling of §6.5 (step `u.joincurves`). The annulus is
`{r ≤ |x| ≤ 3^k r}`; the paper has `r = 1`. The curve `Γ σ` is parametrized by the radius, since it
meets every circle once. `w j` is the number `a_j` of the paper. `C` does not depend on `ρ`, `k`,
`w` (proof of Proposition 6.8). Since `H 0 = 0`, the lemma is combined with `StreamShift`, and `H`
changes nothing in the disk and outside. Inputs: `BumpSumNorm`,
`SobolevTools`. -/
def CurveShift.Stmt : Prop :=
  ∀ a b : ℝ, 0 < a → b < 1 → ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ Ioc (0 : ℝ) (1 / 4), ∃ C' : ℝ, 0 < C' ∧
    ∀ γ ∈ Icc a b, ∀ (k : ℕ) (r : ℝ) (w : ℕ → ℝ) (x y : ℤˣ → Plane), 2 ≤ k → 0 < r →
      (∀ j ∈ Icc 1 k, 1 ≤ w j) → (∀ σ, ‖x σ‖ = r ∧ ‖y σ‖ = 3 ^ k * r) →
      ρ * r ≤ ‖x 1 - x (-1)‖ → ρ * (3 ^ k * r) ≤ ‖y 1 - y (-1)‖ →
      ∃ (H : C(Plane, ℝ)) (Γ : ℤˣ → ℝ → Plane), ContDiff ℝ (⊤ : ℕ∞) H ∧ HasCompactSupport H ∧
        (∀ z, ‖z‖ ≤ r ∨ 3 ^ k * r ≤ ‖z‖ → H z = 0) ∧
        homSobolevSq (1 + γ) H ≤
          ENNReal.ofReal (C' * (w 1 ^ 2 + w k ^ 2) + C * ∑ j ∈ Finset.Ioo 1 k, w j ^ 2) ∧
        ∀ σ, ContinuousOn (Γ σ) (Icc r (3 ^ k * r)) ∧ Γ σ r = x σ ∧ Γ σ (3 ^ k * r) = y σ ∧
          ∀ s ∈ Icc r (3 ^ k * r), ‖Γ σ s‖ = s ∧ 0 ≤ ((σ : ℤ) : ℝ) * H (Γ σ s) ∧
            ∀ j ∈ Icc 1 k, 3 ^ (j - 1) * r ≤ s → s ≤ 3 ^ j * r → ρ * r ≤ ‖Γ σ s - x σ‖ →
              ρ * (3 ^ k * r) ≤ ‖Γ σ s - y σ‖ →
              2 * w j * (3 ^ j * r) ^ γ ≤ ((σ : ℤ) : ℝ) * H (Γ σ s)

/-- Step `u.Xj`, §6.6. The norm `X_j` is a Borel function of the increments in
`K(3^{j-1}, 3^j)`, and (6.12) holds. That all `X_j` have the same law is `StreamInvariance`. -/
def AnnulusNormFacts.Stmt : Prop :=
  ∀ (γ : ℝ) (j : ℤ), 0 < γ → Measurable (annulusNorm γ j) ∧
    DependsOnInc 0 (annulus 0 ((3 : ℝ) ^ (j - 1)) ((3 : ℝ) ^ j)) (annulusNorm γ j) ∧
    ∀ (f : C(Plane, ℝ)) (M : ℝ), 0 ≤ M → annulusNorm γ j f ≤ ENNReal.ofReal M →
      ∀ x ∈ annulus 0 ((3 : ℝ) ^ (j - 1)) ((3 : ℝ) ^ j), |f x - f 0| ≤ ((3 : ℝ) ^ j) ^ γ * M ∧
        ∀ y ∈ annulus 0 ((3 : ℝ) ^ (j - 1)) ((3 : ℝ) ^ j),
          |f x - f y| ≤ ((3 : ℝ) ^ j) ^ γ * M * (((3 : ℝ) ^ j)⁻¹ * ‖x - y‖) ^ (γ / 2)

/-- **Lemma 6.9, tail**: the sum of `(1 + X_j)²` over a finite set of `j` has an exponential tail.
Since `⌈X⌉ ≤ 1 + X`, this is stronger than the bound of the paper for `⌈X_j⌉`. Inputs:
`ProductAnnuli` with `a = 1`, `StreamHolder`, `StreamInvariance`, `AnnulusNormFacts`. -/
def NormTail.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ γ ∈ Icc a b,
      EveryStream φ μ γ fun P ψ => ∀ (J : Finset ℤ) (v : ℝ), 0 ≤ v →
        P {ω | ENNReal.ofReal (C * J.card + v) < ∑ j ∈ J, (1 + annulusNorm γ j (ψ ω)) ^ 2} ≤
          ENNReal.ofReal (Real.exp (-(c * v)))

/-- **Lemma 6.9, number**: at most `e^V` families of integers `w_j ≥ 1` have `∑ w_j² ≤ V`. -/
def NormCount.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (V : ℝ), 0 ≤ V →
    ({w : ι → ℕ | (∀ j, 1 ≤ w j) ∧ ∑ j, (w j : ℝ) ^ 2 ≤ V}.encard : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp V)

/-- Step `u.firstlower`, proof of Proposition 6.8: a first lower bound, `p_m ≥ e^{-C₁ m}`. Inputs:
`CurveShift` with `r = 1/3`, `StreamShift` with `E = univ`, `NormTail`, `NormCount`,
`AnnulusNormFacts`, `CrossingEvents`. -/
def FirstLower.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ γ ∈ Icc a b, EveryStream φ μ γ fun P ψ =>
      ∀ m : ℕ, 1 ≤ m → Real.exp (-(C₁ * m)) ≤ crossProb P ψ m 0

/-- Step `u.extension`, (6.16), proof of Proposition 6.8: `p_{m+k} ≥ e^{-C - C₂ k} p_m`. `C₂` is
chosen before `A`, and `C` after it. The hypothesis is (6.15). Inputs: `EndField`, `AccessList`,
`CurveShift` with `r = 1`, `StreamShift` with the event `𝒜_0(3^{-m},1;0)` as `E`, `NormTail`,
`NormCount`, `AnnulusNormFacts`, `CrossScaling`, `CrossingEvents`. -/
def CrossExtension.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧
      ∀ γ ∈ Icc a b, EveryStream φ μ γ fun P ψ => ∀ m : ℕ, 1 ≤ m →
        (∀ j ≤ m, crossProb P ψ (m - j) 0 ≤ Real.exp (A * j) * crossProb P ψ m 0) →
        ∀ k : ℕ, 1 ≤ k →
          Real.exp (-C - C₂ * k) * crossProb P ψ m 0 ≤ crossProb P ψ (m + k) 0

/-- **Proposition 6.8**: `p_{m-j} ≤ e^{A(1+j)} p_m`. `A` is chosen before `γ`. Inputs:
`FirstLower`, `CrossExtension` (`CrossRatio.proof_of`). -/
def CrossRatio.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ A : ℝ, 1 ≤ A ∧ ∀ γ ∈ Icc a b, EveryStream φ μ γ fun P ψ =>
      ∀ m : ℕ, 1 ≤ m → ∀ j ≤ m,
        crossProb P ψ (m - j) 0 ≤ Real.exp (A * (1 + j)) * crossProb P ψ m 0

end PlanarASD
