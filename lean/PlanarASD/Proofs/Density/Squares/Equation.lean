module

public import PlanarASD.Statements.Density.LargeSquares
import PlanarASD.Proofs.Process.ExitTransform
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Spaces.Basic

/-! `ExitEquation.Stmt`, Proposition 12.6, §12.2: the exit transform `w` solves
`𝓛_ν w = λ w` in the square, against all of `H¹₀`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD

/-- **The equation of the exit transform**, Proposition 12.6, §12.2. -/
theorem ExitEquation.proof : ExitEquation.Stmt := by
  intro ν l lam ψ P z hν hψ hP hl hlam
  obtain ⟨-, -, -, q, hu, heq⟩ := ExitLaplace.proof ν l lam ψ P z hν hψ hP hl hlam
  set U := openSquare z l with hU
  set w : Plane → ℝ := exitLaplace P U lam with hw
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Resolvent.volume_openSquare_ne_top z l).lt_top⟩
  have hF : MemLp (flux ν ψ q) 2 (volume.restrict U) :=
    Resolvent.memLp_flux (Resolvent.memLp_top_of_continuous hψ z l) hu.gradMemLp
  have h1 : IsH1 U w (fun x => -q x) := by
    have h := (IsH1.const (U := U) (1 : ℝ)).sub hu.toIsH1
    have e1 : ((fun _ => (1 : ℝ)) - fun x => 1 - w x) = w := by
      funext x; simp
    have e2 : (0 : Plane → Plane) - q = fun x => -q x := by
      funext x; simp
    rwa [e1, e2] at h
  refine ⟨fun x => -q x, h1, fun v r hv => ?_⟩
  have h := Resolvent.eq_of_isTest (lam := lam) (u := fun x => 1 - w x) (f := fun _ => lam)
    (F := flux ν ψ q) hu.memLp hF (memLp_const lam) heq hv
  have hvi : Integrable v (volume.restrict U) := hv.memLp.integrable one_le_two
  have hwv : Integrable (fun x => w x * v x) (volume.restrict U) :=
    MemLp.integrable_mul (p := 2) (q := 2) h1.memLp hv.memLp
  have e1 : ∫ x in U, (1 - w x) * v x = (∫ x in U, v x) - ∫ x in U, w x * v x := by
    rw [← integral_sub hvi hwv]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have e2 : ∫ x in U, ⟪flux ν ψ (fun x => -q x) x, r x⟫ = -∫ x in U, ⟪flux ν ψ q x, r x⟫ := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [Resolvent.flux_neg, inner_neg_left])
  have e3 : ∫ x in U, -(lam * w x) * v x = -(lam * ∫ x in U, w x * v x) := by
    rw [← integral_const_mul, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [e1, integral_const_mul] at h
  rw [e2, e3]
  linarith

end PlanarASD
