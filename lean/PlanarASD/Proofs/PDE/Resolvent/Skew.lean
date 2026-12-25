module

public import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Resolvent.Sobolev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # A constant in the stream, and restriction of the equation

§12.1: the equation does not change if a constant is added to the stream. Used in the
proofs of Lemmas 12.2 and 12.3 ("after the subtraction of a constant"). -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Resolvent

variable {U : Set Plane} {ν lam : ℝ} {ψ : Plane → ℝ}

private theorem fderiv_fderiv_apply {φ : Plane → ℝ} (hφ : IsTest U φ) (x v w : Plane) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have e (v w : Plane) : fderiv ℝ (fun y => fderiv ℝ φ y v) x w =
      fderiv ℝ (fderiv ℝ φ) x w v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [e, e]
  exact (hφ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)) w v

/-- `∫ J∇u · ∇φ = 0` for `u ∈ H¹(U)` and a test function `φ`. -/
theorem integral_rot_isTest {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 U u p) {φ : Plane → ℝ}
    (hφ : IsTest U φ) : ∫ x in U, ⟪rot (p x), ∇ φ x⟫ = 0 := by
  set e : Fin 2 → Plane := fun i => EuclideanSpace.single i 1 with he
  have h1 := hu.weakGrad _ (isTest_partial hφ (e 0)) 1
  have h2 := hu.weakGrad _ (isTest_partial hφ (e 1)) 0
  have h3 : ∫ x in U, u x * fderiv ℝ (fun y => fderiv ℝ φ y (e 0)) x (e 1) =
      ∫ x in U, u x * fderiv ℝ (fun y => fderiv ℝ φ y (e 1)) x (e 0) :=
    integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; rw [fderiv_fderiv_apply hφ])
  have m (i j : Fin 2) : Integrable (fun x => p x i * fderiv ℝ φ x (e j)) (volume.restrict U) :=
    integrable_mul_of_memLp ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hu.gradMemLp)
      (memLp_of_isTest (isTest_partial hφ (e j)) 2 _)
  have h4 : ∫ x in U, ⟪rot (p x), ∇ φ x⟫ = (∫ x in U, p x 0 * fderiv ℝ φ x (e 1)) -
      ∫ x in U, p x 1 * fderiv ℝ φ x (e 0) := by
    rw [← integral_sub (m 0 1) (m 1 0)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [inner_plane, gradient_apply, gradient_apply]
    simp [rot, he]
    ring
  rw [h4]
  linarith

/-- The equation for test functions does not change if a constant is subtracted from the stream. -/
theorem integral_flux_sub_const {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 U u p)
    (hψ : MemLp ψ ∞ (volume.restrict U)) (c : ℝ) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, ⟪flux ν (fun y => ψ y - c) p x, ∇ φ x⟫ = ∫ x in U, ⟪flux ν ψ p x, ∇ φ x⟫ := by
  have m := memLp_gradient_of_isTest hφ 2 (volume.restrict U)
  have i1 := integrable_inner_of_memLp (memLp_flux (ν := ν) hψ hu.gradMemLp) m
  have i2 := (integrable_inner_of_memLp (memLp_rot hu.gradMemLp) m).const_mul c
  have h : ∫ x in U, ⟪flux ν (fun y => ψ y - c) p x, ∇ φ x⟫ =
      (∫ x in U, ⟪flux ν ψ p x, ∇ φ x⟫) - ∫ x in U, c * ⟪rot (p x), ∇ φ x⟫ := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [inner_flux, inner_flux]; ring
  rw [h, integral_const_mul, integral_rot_isTest hu hφ, mul_zero, sub_zero]

/-- An equation for the test functions of `V` holds for the test functions of `U ⊆ V`. -/
theorem eqn_restrict {V : Set Plane} (hUV : U ⊆ V) {u f : Plane → ℝ} {F : Plane → Plane}
    (h : ∀ φ, IsTest V φ →
      lam * (∫ x in V, u x * φ x) + ∫ x in V, ⟪F x, ∇ φ x⟫ = ∫ x in V, f x * φ x)
    {φ : Plane → ℝ} (hφ : IsTest U φ) :
    lam * (∫ x in U, u x * φ x) + ∫ x in U, ⟪F x, ∇ φ x⟫ = ∫ x in U, f x * φ x := by
  have hφ' := isTest_mono hUV hφ
  have h := h φ hφ'
  rw [setIntegral_isTest hφ', setIntegral_isTest hφ',
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [gradient_eq_zero hφ' hx, inner_zero_right])] at h
  rw [setIntegral_isTest hφ, setIntegral_isTest hφ, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [gradient_eq_zero hφ hx, inner_zero_right])]
  exact h

end PlanarASD.Resolvent
