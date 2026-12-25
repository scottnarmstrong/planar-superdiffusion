module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Fourier facts in the plane for the shift lemmas

Tools for Lemma 4.4: Plancherel's theorem for
smooth functions with compact support, as an identity of lower integrals, and the transforms of
translates and of partial derivatives. -/

public section

open MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace PlanarASD.Shift

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- Plancherel's theorem for a smooth function with compact support. -/
theorem lintegral_enorm_sq_fourier {g : E₂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) : ∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  have key : ∀ f : SchwartzMap E₂ ℂ,
      ∫⁻ x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
    intro f
    have hi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
      (f.memLp 2 volume).integrable_norm_pow two_ne_zero
    refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => by positivity)).symm
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  set f : SchwartzMap E₂ ℂ := hc.toSchwartzMap hg with hf
  have h1 : (f : E₂ → ℂ) = g := rfl
  have h2 : ((𝓕 f : SchwartzMap E₂ ℂ) : E₂ → ℂ) = 𝓕 g := by
    rw [SchwartzMap.fourier_coe, h1]
  calc ∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ 2 = ∫⁻ ξ, ‖(𝓕 f : SchwartzMap E₂ ℂ) ξ‖ₑ ^ 2 := by rw [h2]
    _ = ∫⁻ x, ‖f x‖ₑ ^ 2 := by rw [key, key, SchwartzMap.integral_norm_sq_fourier]
    _ = ∫⁻ x, ‖g x‖ₑ ^ 2 := by rw [h1]

/-- The transform of a translate. -/
theorem fourier_comp_add (g : E₂ → ℂ) (h ξ : E₂) :
    𝓕 (fun x => g (x + h)) ξ = (𝐞 ⟪h, ξ⟫ : ℂ) * 𝓕 g ξ := by
  have := congrFun (VectorFourier.fourierIntegral_comp_add_right (E := ℂ) 𝐞 volume
    (innerₗ E₂) g h) ξ
  exact this

/-- The transform of a derivative in the direction `v`. -/
theorem fourier_fderiv_apply {g : E₂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g)
    (v ξ : E₂) :
    𝓕 (fun x => fderiv ℝ g x v) ξ = (2 * Real.pi * Complex.I * (⟪v, ξ⟫ : ℝ)) * 𝓕 g ξ := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hf : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  have hf' : Integrable (fderiv ℝ g) :=
    (hg.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  have h1 := congrFun (Real.fourier_fderiv hf hd hf') ξ
  have h2 : 𝓕 (fderiv ℝ g) ξ v = 𝓕 (fun x => fderiv ℝ g x v) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, ContinuousLinearMap.integral_apply]
    · rfl
    · exact (Real.fourierIntegral_convergent_iff ξ).2 hf'
  rw [← h2, h1, VectorFourier.fourierSMulRight_apply]
  have h3 : (innerSL ℝ ξ) v = ⟪v, ξ⟫ := real_inner_comm v ξ
  have h4 : ((-innerSL ℝ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) ξ) v = -⟪v, ξ⟫ := by
    rw [neg_apply, neg_apply, h3]
  rw [h4, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

end PlanarASD.Shift
