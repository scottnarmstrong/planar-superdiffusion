module

public import PlanarASD.Defs.CellsRing
public import PlanarASD.Defs.Parameters

/-! Section 11.1: the solution in the ring, its energy measure, and Proposition 11.1. -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarASD

/-- `x.ringsol`, §11.1. For every continuous stream and `ν > 0`: `u[f]` exists; it and its
gradient are unique up to null sets; `∫_S ∂₁u = -1` for the unit square `S` with centre `(1,0)`;
`0 < κ < ∞`; and `u` does not change if a constant is added to `f`. Inputs: `DirichletProblem`,
`ConstantSkew`, `H10Extend`. -/
def RingSolution.Stmt : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ f : C(Plane, ℝ),
    (∃ u p, IsRingSolution ν f u p) ∧
    (∀ u p u' p', IsRingSolution ν f u p → IsRingSolution ν f u' p' →
      u =ᵐ[volume.restrict ringDomain] u' ∧ p =ᵐ[volume.restrict ringDomain] p') ∧
    (∀ u p, IsRingSolution ν f u p →
      ∫ x in openSquare (EuclideanSpace.single 0 1) 1, p x 0 = -1) ∧
    0 < ringEnergy ν f univ ∧ ringEnergy ν f univ < ∞ ∧
    ∀ (a : ℝ) u p, IsRingSolution ν f u p → IsRingSolution ν (fun x => f x + a) u p

/-- Step `u.T.measurable`, §11.1: `‖u[f]‖²_E` and `‖u[f]‖²_{E ∩ T_n[f]}` are Borel functions of the
stream `f ∈ C(ℝ²)`, for every Borel set `E`. With `E = univ` in the first part this is `κ`, so
`ringMass` is measurable too. Inputs: `RingSolution`, `SolutionStability`; Fubini. -/
def RingMassMeasurable.Stmt : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ E : Set Plane, MeasurableSet E →
    (Measurable fun f : C(Plane, ℝ) => ringEnergy ν f E) ∧
    ∀ n : ℕ, Measurable fun f : C(Plane, ℝ) => ringEnergy ν f (E ∩ unseparated f n)

/-- **Proposition 11.1**. The supremum is over all
`ν > 0`, not only `ν ≤ 1`. The integrand is measurable by `RingMassMeasurable`. Inputs: `DepthLoss`,
`GoodCells`, `RingSolution`, `RingMassMeasurable`, `GoodCellEvent`. -/
def LittleEnergy.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun P ψ => BoundedMean P ψ →
    Tendsto (fun n : ℕ => ⨆ (ν : ℝ) (_ : 0 < ν),
      ∫⁻ ω, ringMass ν (ψ ω) (unseparated (ψ ω) n) ∂P) atTop (𝓝 0)

end PlanarASD
