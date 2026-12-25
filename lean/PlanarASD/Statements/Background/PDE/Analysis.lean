module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Background without equations: a lower bound for analytic functions, and mollification. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarASD

/-- The quantitative identity theorem of the proof of Lemma 11.4 for real power series. The function
`f` is a power series around each point of the grid `δℤ ∩ [-2,2]` with the same bounds. -/
def AnalyticLowerBound.Stmt : Prop :=
  ∀ δ B : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ,
    (∀ k : ℤ, |k * δ| ≤ 2 → ∃ a : ℕ → ℝ, (∀ m, |a m| ≤ B * δ⁻¹ ^ m) ∧
      ∀ t, |t - k * δ| < δ → HasSum (fun m => a m * (t - k * δ) ^ m) (f t)) → f 0 = 1 →
    c ≤ (∫ t in (1 : ℝ)..2, f t ^ 2) ∧ c ≤ ∫ t in (-2 : ℝ)..(-1), f t ^ 2

/-- Mollification of a Hölder function (§8.2, proof of Proposition 3.3, proof of
Proposition 9.2). -/
def MollifyHolder.Stmt : Prop :=
  ∀ (A β : ℝ), 0 ≤ A → 0 < β → β ≤ 1 → ∀ ψ : Plane → ℝ,
    (∀ x y, |ψ x - ψ y| ≤ A * ‖x - y‖ ^ β) → ∀ φ : ContDiffBump (0 : Plane),
    let ψ' := convolution (φ.normed volume) ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume
    ContDiff ℝ (⊤ : ℕ∞) ψ' ∧ (∀ x y, |ψ' x - ψ' y| ≤ A * ‖x - y‖ ^ β) ∧
      ∀ x, |ψ' x - ψ x| ≤ A * φ.rOut ^ β

end PlanarASD
