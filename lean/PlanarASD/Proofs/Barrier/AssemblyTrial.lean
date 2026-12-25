module

public import PlanarASD.Statements.Barrier.Trial
public import PlanarASD.Statements.Barrier.Flood
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The algebra of the cost density of the explicit pair, (8.4), proof of Proposition 3.3. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD

namespace BarrierAsm

theorem norm_rot (x : Plane) : ‖rot x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, rot, Fin.sum_univ_two, add_comm]

theorem gradient_trialV (η : Plane → ℝ) (r : ℝ) (f : C(Plane, ℝ)) (x : Plane) :
    ∇ (trialV η r f) x = -∇ (trialHeight η r f) x := by
  have : trialV η r f = fun x => 1 / 2 - trialHeight η r f x := rfl
  rw [gradient, gradient, this, fderiv_const_sub, map_neg]

end BarrierAsm

open BarrierAsm in
/-- Step `u.costP`, (8.4): the cost density in terms of `P_r`. -/
theorem TrialCost.proof : TrialCost.Stmt := by
  intro η _ r _ ν _ f _ x
  have h : trialQ η r f x - f x • rot (∇ (trialV η r f) x) =
      (trialHeight η r f x - (f x - ringLevel f)) • rot (∇ (trialV η r f) x) := by
    rw [trialQ, ← sub_smul]; congr 1; ring
  rw [costDensity, h, norm_smul, norm_rot, gradient_trialV, norm_neg, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

end PlanarASD
