module

public import PlanarASD.Defs.Sobolev
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! The coarse-grained inverse `C_ν(S)` of (1.9) and its mean `c(ν)` of (1.10), §1.3. -/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace PlanarASD

/-- The numbers `2 e·⨍∇u - ν ⨍|∇u|²` of (1.9), §1.3. -/
def responseValues (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) (e : Plane) : Set ℝ :=
  {m | ∃ u p, IsWeakSolution U ν ψ 0 u p ∧
    m = 2 * ⟪e, ⨍ x in U, p x⟫ - ν * ⨍ x in U, ‖p x‖ ^ 2}

/-- The number `e · C_ν(U) e`. -/
noncomputable def responseForm (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) (e : Plane) : ℝ :=
  sSup (responseValues U ν ψ e)

/-- The matrix `C_ν(U)`, by polarization of the form. -/
noncomputable def coarseInv (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (responseForm U ν ψ (EuclideanSpace.single i 1 + EuclideanSpace.single j 1) -
    responseForm U ν ψ (EuclideanSpace.single i 1) -
    responseForm U ν ψ (EuclideanSpace.single j 1)) / 2

/-- `c(ν) = ½ E[tr C_ν(Q)]` with the unit square `Q` centred at the origin, §1.3. For `ν > 0` the
integrand is measurable and lies between `0` and `2 ν⁻¹`, so `0 ≤ c(ν) ≤ ν⁻¹`; both are separate
theorems. -/
noncomputable def meanInv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → Plane → ℝ)
    (ν : ℝ) : ℝ :=
  2⁻¹ * ∫ o, (coarseInv (openSquare 0 1) ν (ψ o)).trace ∂P

end PlanarASD
