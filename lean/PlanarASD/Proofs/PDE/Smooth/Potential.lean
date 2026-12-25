module

public import PlanarASD.Statements.Background.PDE.Regularity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! The potential of a curl free field in a convex open set of the plane (proof of Proposition
9.2). -/

public section

open scoped RealInnerProductSpace

namespace PlanarASD

/-- The potential of a curl free field in a convex open set (proof of Proposition 9.2). -/
theorem exists_potential {U : Set Plane} (hU : IsOpen U) (hc : Convex ℝ U) {F : Plane → Plane}
    (hF : ContDiffOn ℝ 1 F U)
    (hcurl : ∀ x ∈ U, (fderiv ℝ F x (EuclideanSpace.single 0 1)) 1 =
      (fderiv ℝ F x (EuclideanSpace.single 1 1)) 0) :
    ∃ v : Plane → ℝ, ∀ x ∈ U, HasGradientAt v (F x) x := by
  have hd : DifferentiableOn ℝ F U := hF.differentiableOn (by norm_num)
  have hT : ∀ x ∈ U, HasFDerivAt (fun y => innerSL ℝ (F y))
      ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).comp (fderiv ℝ F x)) x := fun x hx =>
    (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hd x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  obtain ⟨v, hv⟩ : ∃ v : Plane → ℝ, ∀ x ∈ U, HasFDerivAt v (innerSL ℝ (F x)) x := by
    refine hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
      (fun x hx => (hT x hx).differentiableAt.differentiableWithinAt) ?_
    intro x hx a b
    rw [(hT x hx).fderiv]
    have key : ∀ c : Plane, fderiv ℝ F x c =
        c 0 • fderiv ℝ F x (EuclideanSpace.single 0 1) +
          c 1 • fderiv ℝ F x (EuclideanSpace.single 1 1) := by
      intro c
      conv_lhs => rw [show c = c 0 • EuclideanSpace.single 0 1 +
          c 1 • EuclideanSpace.single 1 1 by ext i; fin_cases i <;> simp]
      simp only [map_add, map_smul]
    have h := hcurl x hx
    change ⟪fderiv ℝ F x a, b⟫ = ⟪fderiv ℝ F x b, a⟫
    rw [key a, key b]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, h]
    ring
  refine ⟨v, fun x hx => ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hv x hx

/-- `CurlFreePotential.Stmt`, from `exists_potential`. -/
theorem CurlFreePotential.proof : CurlFreePotential.Stmt :=
  fun _ hU hc _ hF hcurl => exists_potential hU hc hF hcurl

end PlanarASD
