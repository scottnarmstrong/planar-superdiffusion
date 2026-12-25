module

public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.Cells

/-! Proposition 3.1 (moments of the coarse-grained inverse), §3.1, proved in §5.2. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- **Proposition 3.1**. One constant `C_q` serves both parts. The square is open, of side
`l = 3^{-n}`, at any position; the first part is the case `l = 1`, `z = 0`, and is stated for
convenience. No bound for `c` is assumed (§3.1).
Measurability: in Mathlib `eLpNorm g q P = ∞` unless `g` is almost everywhere strongly measurable,
so the statement contains that `ψ ↦ |C_ν(S)|` is measurable (§5.1). `meanInv` is a finite integral,
because the integrand is measurable and at most `2ν⁻¹`. -/
def Moments.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun P ψ =>
    (∀ ν : ℝ, 0 < ν →
      eLpNorm (fun ω => coarseNorm (openSquare 0 1) ν (ψ ω)) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (C * meanInv P (fun ω => ψ ω) ν)) ∧
    ∀ ν : ℝ, 0 < ν → ∀ (z : Plane) (l : ℝ), IsTriadic l → l ≤ 1 →
      eLpNorm (fun ω => coarseNorm (openSquare z l) ν (ψ ω)) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (C * l ^ (-γ) * meanInv P (fun ω => ψ ω) (ν * l ^ (-γ)))

end PlanarASD
