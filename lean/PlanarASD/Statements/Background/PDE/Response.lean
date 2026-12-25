module

public import PlanarASD.Defs.Inverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Background on the matrix `C_ν(S)` of (1.9) for one stream. It is the matrix `σ_*⁻¹(S; νI + ψJ)`
of CoarseGraining with factor one. `responseForm` is a supremum of real numbers: by
`ResponseAttained.Stmt` it is a maximum, so it is never a default value. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

/-- The supremum in (1.9) is attained, and a maximizer `u` satisfies the first variation
`e·⨍∇u = ν⨍|∇u|² = e·C_ν(S)e` (proof of Lemma 5.3, proof of Lemma 9.1). -/
def ResponseAttained.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ν : ℝ), 0 < ν → ∀ (ψ : Plane → ℝ),
    MemLp ψ ∞ (volume.restrict (openSquare z l)) → ∀ e : Plane,
    IsGreatest (responseValues (openSquare z l) ν ψ e) (responseForm (openSquare z l) ν ψ e) ∧
    ∃ u p, IsWeakSolution (openSquare z l) ν ψ 0 u p ∧
      ⟪e, ⨍ x in openSquare z l, p x⟫ = responseForm (openSquare z l) ν ψ e ∧
      ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 = responseForm (openSquare z l) ν ψ e

/-- The matrix: `e·C_ν(S)e` is the supremum in (1.9) for every `e`, `C_ν(S)` is symmetric and
positive definite, and `C_ν(S) ≤ ν⁻¹ I` (Lemma 5.3, §5.2). -/
def CoarseInvForm.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ν : ℝ), 0 < ν → ∀ (ψ : Plane → ℝ),
    MemLp ψ ∞ (volume.restrict (openSquare z l)) →
    (∀ e : Plane, e.ofLp ⬝ᵥ (coarseInv (openSquare z l) ν ψ).mulVec e.ofLp =
        responseForm (openSquare z l) ν ψ e) ∧
      (coarseInv (openSquare z l) ν ψ).PosDef ∧
      (ν⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - coarseInv (openSquare z l) ν ψ).PosSemidef

/-- The characterization of `coarseInv` for a continuous stream, without the Dirichlet problem: it
is symmetric, `e·C_ν(S)e` is the supremum in (1.9), and the trace lies in `[0, 2ν⁻¹]`.
`CoarseInvForm.Stmt` is stronger. -/
def CoarseInvChar.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ν : ℝ), 0 < ν → ∀ (ψ : Plane → ℝ), Continuous ψ →
    (coarseInv (openSquare z l) ν ψ).IsSymm ∧
    (∀ e : Plane, IsLUB (responseValues (openSquare z l) ν ψ e)
      (∑ i, ∑ j, e i * coarseInv (openSquare z l) ν ψ i j * e j)) ∧
    (coarseInv (openSquare z l) ν ψ).trace =
      responseForm (openSquare z l) ν ψ (EuclideanSpace.single 0 1) +
        responseForm (openSquare z l) ν ψ (EuclideanSpace.single 1 1) ∧
    0 ≤ (coarseInv (openSquare z l) ν ψ).trace ∧
    (coarseInv (openSquare z l) ν ψ).trace ≤ 2 * ν⁻¹

/-- `C_ν(S)` depends continuously on the stream in the supremum norm. This replaces the countable
dense set of competitors in §5.1, and it is used in the proof of Lemma 12.8. -/
def ResponseContinuous.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ν ε : ℝ), 0 < ν → ∀ (ψ ψ' : Plane → ℝ),
    MemLp ψ ∞ (volume.restrict (openSquare z l)) →
    MemLp ψ' ∞ (volume.restrict (openSquare z l)) →
    (∀ᵐ x ∂volume.restrict (openSquare z l), |ψ' x - ψ x| ≤ ε) → ∀ e : Plane,
    |responseForm (openSquare z l) ν ψ' e - responseForm (openSquare z l) ν ψ e| ≤
      ((1 + ε / ν) ^ 2 - 1) * (ν⁻¹ * ‖e‖ ^ 2)

/-- `e·C_ν(S)e` is a random variable (§5.1). By `CoarseInvForm.Stmt` it lies in `[0, ν⁻¹|e|²]`, so
`meanInv` is the integral of an integrable function. -/
def ResponseMeasurable.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ψ : Ω → Plane → ℝ), (∀ x, Measurable fun o => ψ o x) →
    (∀ o, Continuous (ψ o)) → ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ν : ℝ), 0 < ν → ∀ e : Plane,
    Measurable fun o => responseForm (openSquare z l) ν (ψ o) e

end PlanarASD
