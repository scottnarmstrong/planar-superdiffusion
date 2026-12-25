module

public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.Counting
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-! Proposition 3.2 (counts), §3.1; proofs in Section 7. The exponent `D` is `2 - γ - α`.
Measurability: the set of `(f, a, b)` with `HasArms f r ρ k a b` is open in `C(ℝ²) × ℝ × ℝ`, and
`f ↦ osc f K` is continuous for compact `K` (§7.1; `isOpen_hasArms`, `continuous_osc` in
`PlanarASD.Proofs.Section3.Measurable`). So all integrands below are jointly measurable in
`(ω, h)`. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- **Proposition 3.2 (i)**, (3.3), for one square; it follows from Lemma 7.3 (§7.1). The constant
does not depend on the position of the square. -/
def CountOne.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
    EveryStream φ μ γ fun P ψ => ∀ r : ℝ, IsTriadic r → r ≤ ρ / 9 → ∀ k : Fin 2 → ℤ,
      ∫⁻ ω, ∫⁻ h : ℝ, {h : ℝ | HasArms (ψ ω) r ρ k h h}.indicator
        (fun _ => ENNReal.ofReal (roughness γ (ψ ω) r k ^ m)) h ∂volume ∂P ≤
      ENNReal.ofReal (C * r ^ (γ + α))

/-- **Proposition 3.2 (ii)**, (3.4). `S` is any closed square of side `l ∈ [r,1]`. -/
def CountMoments.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 < C ∧
    EveryStream φ μ γ fun P ψ => ∀ r : ℝ, IsTriadic r → r ≤ ρ / 9 →
      ∀ (z : Plane) (l : ℝ), r ≤ l → l ≤ 1 →
        ∫⁻ ω, ∫⁻ h : ℝ, (armCount (ψ ω) r ρ (closedSquare z l) h h : ℝ≥0∞) ^ m ∂volume ∂P ≤
          ENNReal.ofReal (C * r ^ (-(m * (2 - γ - α))) * l ^ (2 + (m - 1) * (2 - γ - α)))

/-- **Proposition 3.2 (iii)**. Each counted square may have its own connected set, which lies in the
plane; Proposition 9.2 and the proof of Proposition 3.4 use this form. `A` is measurable with
moments of all orders, and one null set serves all `r` and `h`. The count itself need not be
measurable. -/
def CountUniform.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ ε δ R : ℝ, 0 < ε → 0 < δ → EveryStream φ μ γ fun {Ω} _ P ψ =>
    ∃ A : Ω → ℝ, Measurable A ∧ (∀ q : ℝ, 0 < q → MemLp A (ENNReal.ofReal q) P) ∧
      ∀ᵐ ω ∂P, ∀ r : ℝ, IsTriadic r → r ≤ 1 → ∀ h : ℝ,
        ({k : Fin 2 → ℤ | meshSquare r k ⊆ closedSquare 0 (2 * R) ∧
          MeetsLongLevel (ψ ω) h (r ^ γ) δ (meshSquare r k)}.encard : ℝ≥0∞) ≤
        ENNReal.ofReal (A ω * r ^ (-(2 - γ - α) - ε))

/-- **Proposition 3.2 (iv)**. `H` is any standard normal variable on the same space which is
independent of `ψ` (on a space without one, take the product with `ℝ`). The constants `c₁`,
`r₀` come before the stream: `c₁` is used as a fixed number in Section 10 (§10.1). The event is
open in `(ψ, H)`, and its measurability is asserted. -/
def CountLower.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∃ c₁ r₀ : ℝ, 0 < c₁ ∧ 0 < r₀ ∧ EveryStream φ μ γ fun {Ω} _ P ψ =>
    ∀ H : Ω → ℝ, Measurable H → P.map H = gaussianReal 0 1 → IndepFun H ψ P →
      ∀ r : ℝ, IsTriadic r → r ≤ r₀ →
        let E : Set Ω := {ω | ENNReal.ofReal (c₁ * r ^ (-(2 - γ - α))) ≤
          ({k : Fin 2 → ℤ | (meshSquare r k ∩ closedSquare 0 1).Nonempty ∧
            IsAccessible (ψ ω) (closedSquare 0 2) (EuclideanSpace.single 0 1)
              (EuclideanSpace.single 0 (-1)) (c₁ * r ^ γ) (H ω) (meshSquare r k)}.encard : ℝ≥0∞)}
        MeasurableSet E ∧ ENNReal.ofReal c₁ ≤ P E

end PlanarASD
