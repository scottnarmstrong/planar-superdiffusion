module

public import PlanarASD.Defs.Sobolev
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The regularity step for `InteriorSmooth.Stmt` (proof of Proposition 9.2).

A locally integrable function `u` on an open set `U` of the plane with
`∫ u (ν Δφ + a · ∇φ) = 0` for all test functions `φ` in `U`, `a` smooth and `ν > 0`, agrees almost
everywhere with a smooth function after multiplication by any test function.

The route is the Fourier transform of the cut-off function `χ u` (and not difference quotients in
`H²`): testing with `χ e^{-2πi x·ξ}` gives `|ξ|² (χu)^ (ξ)` in terms of `(gu)^ (ξ)`, `ξ (gu)^ (ξ)`
with other test functions `g`, so each step gains one power of `|ξ|`. It starts from the bound of
`(gu)^` by the integral of `|gu|`, so neither Plancherel nor Sobolev spaces are needed. -/

public section

open MeasureTheory Filter Topology Set
open scoped FourierTransform RealInnerProductSpace

namespace PlanarASD.Smoothness

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative in the direction of the `j`-th basis vector. -/
private noncomputable def dir (j : Fin 2) (f : Plane → F) : Plane → F :=
  fun x => fderiv ℝ f x (EuclideanSpace.single j 1)

private theorem contDiff_dir (j : Fin 2) {f : Plane → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (dir j f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

private theorem isTest_dir {U : Set Plane} (j : Fin 2) {g : Plane → ℝ} (hg : IsTest U g) :
    IsTest U (dir j g) :=
  ⟨contDiff_dir j hg.contDiff, hg.compact.fderiv_apply ℝ _,
    (tsupport_fderiv_apply_subset ℝ _).trans hg.support⟩

private theorem isTest_mul {U : Set Plane} {a g : Plane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hg : IsTest U g) : IsTest U fun x => a x * g x :=
  ⟨ha.mul hg.contDiff, hg.compact.mul_left, (tsupport_mul_subset_right).trans hg.support⟩

private theorem isTest_add {U : Set Plane} {f g : Plane → ℝ} (hf : IsTest U f) (hg : IsTest U g) :
    IsTest U fun x => f x + g x :=
  ⟨hf.contDiff.add hg.contDiff, hf.compact.add hg.compact,
    (tsupport_add _ _).trans (union_subset hf.support hg.support)⟩

/-- The adjoint operator `ν Δ + a · ∇`. -/
private noncomputable def op (ν : ℝ) (a : Fin 2 → Plane → ℝ) (f : Plane → F) : Plane → F :=
  fun x => ν • (dir 0 (dir 0 f) x + dir 1 (dir 1 f) x) + a 0 x • dir 0 f x + a 1 x • dir 1 f x

private theorem dir_comp_clm (j : Fin 2) (T : ℂ →L[ℝ] ℝ) {f : Plane → ℂ} (hf : Differentiable ℝ f) :
    (dir j fun y => T (f y)) = fun y => T (dir j f y) := by
  funext x
  have : HasFDerivAt (fun y => T (f y)) (T.comp (fderiv ℝ f x)) x :=
    T.hasFDerivAt.comp x (hf x).hasFDerivAt
  simp only [dir, this.fderiv, ContinuousLinearMap.comp_apply]

private theorem op_comp_clm (ν : ℝ) (a : Fin 2 → Plane → ℝ) (T : ℂ →L[ℝ] ℝ) {f : Plane → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Plane) :
    op ν a (fun y => T (f y)) x = T (op ν a f x) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by simp)
  have h2 : ∀ j, Differentiable ℝ (dir j f) := fun j =>
    (contDiff_dir j hf).differentiable (by simp)
  simp only [op, dir_comp_clm _ T h1, dir_comp_clm _ T (h2 _), map_add, map_smul]

private theorem continuous_op (ν : ℝ) {a : Fin 2 → Plane → ℝ} (ha : ∀ j, Continuous (a j))
    {f : Plane → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (op ν a f) := by
  have h1 : ∀ j, Continuous (dir j f) := fun j => (contDiff_dir j hf).continuous
  have h2 : ∀ j, Continuous (dir j (dir j f)) := fun j =>
    (contDiff_dir j (contDiff_dir j hf)).continuous
  exact (((h2 0).add (h2 1)).const_smul ν |>.add ((ha 0).smul (h1 0))).add ((ha 1).smul (h1 1))

private theorem tsupport_op_subset (ν : ℝ) (a : Fin 2 → Plane → ℝ) (f : Plane → F) :
    tsupport (op ν a f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  by_contra h
  have h1 : ∀ (g : Plane → F) (j : Fin 2), tsupport (dir j g) ⊆ tsupport g := fun g j =>
    tsupport_fderiv_apply_subset ℝ _
  have z1 : ∀ j, dir j f x = 0 := fun j => image_eq_zero_of_notMem_tsupport fun hx => h (h1 f j hx)
  have z2 : ∀ j, dir j (dir j f) x = 0 := fun j =>
    image_eq_zero_of_notMem_tsupport fun hx => h (h1 f j (h1 _ j hx))
  exact hx (by simp [op, z1, z2])

private theorem integrable_mul {U : Set Plane} {u : Plane → ℝ} (hu : LocallyIntegrableOn u U)
    {G : Plane → ℂ} (hG : Continuous G) (hc : HasCompactSupport G) (hs : tsupport G ⊆ U) :
    Integrable fun x => G x * (u x : ℂ) := by
  have h1 : IntegrableOn (fun x => (u x : ℂ)) (tsupport G) :=
    (hu.integrableOn_compact_subset hs hc).ofReal
  have h2 : IntegrableOn (fun x => G x * (u x : ℂ)) (tsupport G) :=
    h1.continuousOn_mul hG.continuousOn hc
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp h2
  exact subset_tsupport _ (left_ne_zero_of_mul hx)

/-- The very weak equation holds for complex test functions. -/
private theorem veryWeak_complex {U : Set Plane} {ν : ℝ} {a : Fin 2 → Plane → ℝ}
    (ha : ∀ j, Continuous (a j)) {u : Plane → ℝ} (hu : LocallyIntegrableOn u U)
    (hvw : ∀ φ, IsTest U φ → ∫ x, u x * op ν a φ x = 0) {f : Plane → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) :
    ∫ x, op ν a f x * (u x : ℂ) = 0 := by
  have hcs : HasCompactSupport (op ν a f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_op_subset ν a f)
  have hint := integrable_mul hu (continuous_op ν ha hf) hcs ((tsupport_op_subset ν a f).trans hs)
  have key : ∀ T : ℂ →L[ℝ] ℝ, T 0 = 0 → ∫ x, T (op ν a f x * (u x : ℂ)) = 0 := by
    intro T hT
    have htest : IsTest U fun y => T (f y) :=
      ⟨T.contDiff.comp hf, hc.comp_left hT, (tsupport_comp_subset hT f).trans hs⟩
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (hvw _ htest)
    have : op ν a f x * (u x : ℂ) = u x • op ν a f x := by
      rw [Complex.real_smul, mul_comm]
    simp only [this, map_smul, op_comp_clm ν a T hf, smul_eq_mul]
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    exact key _ (map_zero _)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    exact key _ (map_zero _)

/-- `f` times the character `exp (ℓ x)` differentiates like `f`, with a shift. -/
private theorem dir_mul_cexp (j : Fin 2) (ℓ : Plane →L[ℝ] ℂ) {f : Plane → ℂ}
    (hf : Differentiable ℝ f) :
    (dir j fun y => f y * Complex.exp (ℓ y)) =
      fun y => (dir j f y + f y * ℓ (EuclideanSpace.single j 1)) * Complex.exp (ℓ y) := by
  funext x
  have h := (hf x).hasFDerivAt.mul (ℓ.hasFDerivAt (x := x)).cexp
  have e : (fun y => f y * Complex.exp (ℓ y)) = f * fun y => Complex.exp (ℓ y) := rfl
  simp only [dir, e, h.fderiv, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem dir_ofReal (j : Fin 2) {g : Plane → ℝ} (hg : Differentiable ℝ g) :
    (dir j fun y => (g y : ℂ)) = fun y => ((dir j g y : ℝ) : ℂ) := by
  funext x
  have : HasFDerivAt (fun y => (g y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hg x).hasFDerivAt
  simp only [dir, this.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

/-- The operator applied to a test function times a character. -/
private theorem op_mul_cexp (ν : ℝ) (a : Fin 2 → Plane → ℝ) (ℓ : Plane →L[ℝ] ℂ) {g : Plane → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : Plane) :
    op ν a (fun y => (g y : ℂ) * Complex.exp (ℓ y)) x =
      Complex.exp (ℓ x) *
        (((ν * (dir 0 (dir 0 g) x + dir 1 (dir 1 g) x) + a 0 x * dir 0 g x +
              a 1 x * dir 1 g x : ℝ) : ℂ) +
          ℓ (EuclideanSpace.single 0 1) * ((2 * ν * dir 0 g x + a 0 x * g x : ℝ) : ℂ) +
          ℓ (EuclideanSpace.single 1 1) * ((2 * ν * dir 1 g x + a 1 x * g x : ℝ) : ℂ) +
          ν * (ℓ (EuclideanSpace.single 0 1) ^ 2 + ℓ (EuclideanSpace.single 1 1) ^ 2) * g x) := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hdd : ∀ j, Differentiable ℝ (dir j g) := fun j =>
    (contDiff_dir j hg).differentiable (by simp)
  have hG : Differentiable ℝ fun y => (g y : ℂ) :=
    Complex.ofRealCLM.differentiable.comp hgd
  have h1 : ∀ j, (dir j fun y => (g y : ℂ) * Complex.exp (ℓ y)) =
      fun y => (((dir j g y : ℝ) : ℂ) + (g y : ℂ) * ℓ (EuclideanSpace.single j 1)) *
        Complex.exp (ℓ y) := by
    intro j
    rw [dir_mul_cexp j ℓ hG, dir_ofReal j hgd]
  have h2 : ∀ j, dir j (dir j fun y => (g y : ℂ) * Complex.exp (ℓ y)) x =
      (((dir j (dir j g) x : ℝ) : ℂ) + ((dir j g x : ℝ) : ℂ) * ℓ (EuclideanSpace.single j 1) +
        (((dir j g x : ℝ) : ℂ) + (g x : ℂ) * ℓ (EuclideanSpace.single j 1)) *
          ℓ (EuclideanSpace.single j 1)) * Complex.exp (ℓ x) := by
    intro j
    have hA : Differentiable ℝ fun y => ((dir j g y : ℝ) : ℂ) :=
      Complex.ofRealCLM.differentiable.comp (hdd j)
    have hB : Differentiable ℝ fun y => (g y : ℂ) * ℓ (EuclideanSpace.single j 1) :=
      hG.mul_const _
    have hsum : (dir j fun y => ((dir j g y : ℝ) : ℂ) + (g y : ℂ) * ℓ (EuclideanSpace.single j 1))
        x =
        ((dir j (dir j g) x : ℝ) : ℂ) + ((dir j g x : ℝ) : ℂ) * ℓ (EuclideanSpace.single j 1) := by
      have e1 : (dir j fun y => ((dir j g y : ℝ) : ℂ) + (g y : ℂ) * ℓ (EuclideanSpace.single j 1))
          x =
          (dir j fun y => ((dir j g y : ℝ) : ℂ)) x +
            (dir j fun y => (g y : ℂ)) x * ℓ (EuclideanSpace.single j 1) := by
        have h := congrArg (fun T : Plane →L[ℝ] ℂ => T (EuclideanSpace.single j 1))
          ((hA x).hasFDerivAt.add ((hG x).hasFDerivAt.mul_const
            (ℓ (EuclideanSpace.single j 1)))).fderiv
        refine h.trans ?_
        simp only [dir, add_apply, smul_apply, smul_eq_mul]
        ring
      rw [e1, dir_ofReal j (hdd j), dir_ofReal j hgd]
    have hAB : Differentiable ℝ fun y =>
        ((dir j g y : ℝ) : ℂ) + (g y : ℂ) * ℓ (EuclideanSpace.single j 1) := hA.add hB
    rw [h1 j, dir_mul_cexp j ℓ hAB]
    exact congrArg (fun z => (z + _) * _) hsum
  simp only [op]
  rw [h2 0, h2 1]
  simp only [h1, Complex.real_smul]
  push_cast
  ring

/-- The Fourier transform of the cut-off function `g u`. -/
private noncomputable def hat (u g : Plane → ℝ) : Plane → ℂ := 𝓕 fun x => (g x : ℂ) * (u x : ℂ)

private theorem integrable_cut {U : Set Plane} {u g : Plane → ℝ} (hu : LocallyIntegrableOn u U)
    (hg : IsTest U g) : Integrable fun x => (g x : ℂ) * (u x : ℂ) :=
  integrable_mul hu (Complex.continuous_ofReal.comp hg.contDiff.continuous)
    (hg.compact.comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset Complex.ofReal_zero g).trans hg.support)

private theorem hat_eq (u g : Plane → ℝ) (ξ : Plane) (ℓ : Plane →L[ℝ] ℂ)
    (hℓ : ∀ x, ℓ x = ↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) :
    hat u g ξ = ∫ x, Complex.exp (ℓ x) * ((g x : ℂ) * (u x : ℂ)) := by
  simp only [hat, Real.fourier_eq', smul_eq_mul, hℓ]

private theorem continuous_hat {U : Set Plane} {u g : Plane → ℝ} (hu : LocallyIntegrableOn u U)
    (hg : IsTest U g) : Continuous (hat u g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).continuous₂ (integrable_cut hu hg)

/-- The identity which gains derivatives. -/
private theorem hat_identity {U : Set Plane} {ν : ℝ} {a : Fin 2 → Plane → ℝ}
    (ha : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (a j)) {u : Plane → ℝ} (hu : LocallyIntegrableOn u U)
    (hvw : ∀ φ, IsTest U φ → ∫ x, u x * op ν a φ x = 0) {g : Plane → ℝ} (hg : IsTest U g) :
    ∃ h₀ h₁ h₂ : Plane → ℝ, IsTest U h₀ ∧ IsTest U h₁ ∧ IsTest U h₂ ∧ ∀ ξ : Plane,
      ((4 * Real.pi ^ 2 * ν * ‖ξ‖ ^ 2 : ℝ) : ℂ) * hat u g ξ =
        hat u h₀ ξ + (((-2 * Real.pi * ξ 0 : ℝ) : ℂ) * Complex.I) * hat u h₁ ξ +
          (((-2 * Real.pi * ξ 1 : ℝ) : ℂ) * Complex.I) * hat u h₂ ξ := by
  set h₀ : Plane → ℝ := fun x => ν * (dir 0 (dir 0 g) x + dir 1 (dir 1 g) x) +
    a 0 x * dir 0 g x + a 1 x * dir 1 g x with h₀def
  set h₁ : Plane → ℝ := fun x => 2 * ν * dir 0 g x + a 0 x * g x with h₁def
  set h₂ : Plane → ℝ := fun x => 2 * ν * dir 1 g x + a 1 x * g x with h₂def
  have hd : ∀ j, IsTest U (dir j g) := fun j => isTest_dir j hg
  have t₀ : IsTest U h₀ :=
    isTest_add (isTest_add (isTest_mul contDiff_const
        (isTest_add (isTest_dir 0 (hd 0)) (isTest_dir 1 (hd 1))))
      (isTest_mul (ha 0) (hd 0))) (isTest_mul (ha 1) (hd 1))
  have t₁ : IsTest U h₁ :=
    isTest_add (isTest_mul contDiff_const (hd 0)) (isTest_mul (ha 0) hg)
  have t₂ : IsTest U h₂ :=
    isTest_add (isTest_mul contDiff_const (hd 1)) (isTest_mul (ha 1) hg)
  refine ⟨h₀, h₁, h₂, t₀, t₁, t₂, fun ξ => ?_⟩
  set ℓ : Plane →L[ℝ] ℂ := (((-2 * Real.pi : ℝ) : ℂ) * Complex.I) •
    (Complex.ofRealCLM.comp (innerSL ℝ ξ)) with ℓdef
  have hℓ : ∀ x, ℓ x = ↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I := by
    intro x
    simp only [ℓdef, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm ξ x]
    push_cast
    ring
  have hℓj : ∀ j : Fin 2, ℓ (EuclideanSpace.single j 1) =
      ((-2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I := by
    intro j
    rw [hℓ, EuclideanSpace.inner_single_left]
    simp
  have hsq : ℓ (EuclideanSpace.single 0 1) ^ 2 + ℓ (EuclideanSpace.single 1 1) ^ 2 =
      -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hℓj, hℓj, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2)) * Complex.I_sq
  have hcexp : ContDiff ℝ (⊤ : ℕ∞) fun y => Complex.exp (ℓ y) := ℓ.contDiff.cexp
  have hgc : ContDiff ℝ (⊤ : ℕ∞) fun y => (g y : ℂ) := Complex.ofRealCLM.contDiff.comp hg.contDiff
  have hgs : HasCompactSupport fun y => (g y : ℂ) := hg.compact.comp_left Complex.ofReal_zero
  have hzero := veryWeak_complex (fun j => (ha j).continuous) hu hvw (hgc.mul hcexp)
    (hgs.mul_right) ((tsupport_mul_subset_left).trans
      ((tsupport_comp_subset Complex.ofReal_zero g).trans hg.support))
  have hI : ∀ h : Plane → ℝ, IsTest U h →
      Integrable fun x => Complex.exp (ℓ x) * ((h x : ℂ) * (u x : ℂ)) := by
    intro h ht
    refine (integrable_cut hu ht).bdd_mul (c := 1) hcexp.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [hℓ, Complex.norm_exp_ofReal_mul_I]
  set k₀ := ℓ (EuclideanSpace.single 0 1) with k₀def
  set k₁ := ℓ (EuclideanSpace.single 1 1) with k₁def
  set c : ℂ := ν * (k₀ ^ 2 + k₁ ^ 2) with cdef
  have hsplit : ∀ x, op ν a (fun y => (g y : ℂ) * Complex.exp (ℓ y)) x * (u x : ℂ) =
      Complex.exp (ℓ x) * ((h₀ x : ℂ) * (u x : ℂ)) +
        k₀ * (Complex.exp (ℓ x) * ((h₁ x : ℂ) * (u x : ℂ))) +
        k₁ * (Complex.exp (ℓ x) * ((h₂ x : ℂ) * (u x : ℂ))) +
        c * (Complex.exp (ℓ x) * ((g x : ℂ) * (u x : ℂ))) := by
    intro x
    rw [op_mul_cexp ν a ℓ hg.contDiff, ← k₀def, ← k₁def, cdef]
    simp only [h₀def, h₁def, h₂def]
    ring
  have i₀ := hI h₀ t₀
  have i₁ := (hI h₁ t₁).const_mul k₀
  have i₂ := (hI h₂ t₂).const_mul k₁
  have i₃ := (hI g hg).const_mul c
  rw [integral_congr_ae (Eventually.of_forall hsplit),
    integral_add (i₀.fun_add i₁ |>.fun_add i₂) i₃,
    integral_add (i₀.fun_add i₁) i₂, integral_add i₀ i₁, integral_const_mul, integral_const_mul,
    integral_const_mul, ← hat_eq u h₀ ξ ℓ hℓ, ← hat_eq u h₁ ξ ℓ hℓ, ← hat_eq u h₂ ξ ℓ hℓ,
    ← hat_eq u g ξ ℓ hℓ, cdef, hsq, k₀def, k₁def, hℓj, hℓj] at hzero
  push_cast at hzero ⊢
  linear_combination -hzero

/-- Every moment of the Fourier transform of a cut-off solution is integrable. -/
private theorem integrable_moment_hat {U : Set Plane} {ν : ℝ} (hν : 0 < ν)
    {a : Fin 2 → Plane → ℝ} (ha : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (a j)) {u : Plane → ℝ}
    (hu : LocallyIntegrableOn u U) (hvw : ∀ φ, IsTest U φ → ∫ x, u x * op ν a φ x = 0)
    {g : Plane → ℝ} (hg : IsTest U g) (k : ℕ) :
    Integrable fun ξ : Plane => ‖ξ‖ ^ k * ‖hat u g ξ‖ := by
  set W : Plane → ℝ := fun ξ => Real.sqrt (1 + ‖ξ‖ ^ 2) with Wdef
  have hW1 : ∀ ξ, 1 ≤ W ξ := fun ξ => Real.one_le_sqrt.mpr (by nlinarith [norm_nonneg ξ])
  have hW0 : ∀ ξ, 0 < W ξ := fun ξ => one_pos.trans_le (hW1 ξ)
  have hW2 : ∀ ξ, W ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := fun ξ => Real.sq_sqrt (by positivity)
  have hWn : ∀ ξ, ‖ξ‖ ≤ W ξ := fun ξ => Real.le_sqrt_of_sq_le (by linarith)
  have hWc : Continuous W := (continuous_const.add (continuous_norm.pow 2)).sqrt
  have hWi : Continuous fun ξ => (W ξ)⁻¹ := hWc.inv₀ fun ξ => (hW0 ξ).ne'
  have P : ∀ m : ℕ, ∀ g : Plane → ℝ, IsTest U g →
      Integrable fun ξ : Plane => W ξ ^ m * (W ξ)⁻¹ ^ 4 * ‖hat u g ξ‖ := by
    intro m
    induction m with
    | zero =>
      intro g hg
      have h4 : Integrable fun ξ : Plane => (W ξ)⁻¹ ^ 4 := by
        have h := integrable_rpow_neg_one_add_norm_sq (E := Plane) (μ := volume) (r := 4)
          (by rw [finrank_euclideanSpace_fin]; norm_num)
        refine h.congr (Eventually.of_forall fun ξ => ?_)
        have h0 : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by positivity
        change (1 + ‖ξ‖ ^ 2) ^ ((-4 : ℝ) / 2) = (W ξ)⁻¹ ^ 4
        rw [show (-4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h0, Real.rpow_natCast,
          ← hW2, ← pow_mul, inv_pow]
      simp only [pow_zero, one_mul]
      refine h4.mul_bdd (c := ∫ x, ‖(g x : ℂ) * (u x : ℂ)‖)
        (continuous_hat hu hg).norm.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [norm_norm]
      exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    | succ m ih =>
      intro g hg
      obtain ⟨h₀, h₁, h₂, t₀, t₁, t₂, hid⟩ := hat_identity ha hu hvw hg
      set c : ℝ := (4 * Real.pi ^ 2 * ν)⁻¹ with cdef
      have hmaj : Integrable fun ξ : Plane =>
          W ξ ^ m * (W ξ)⁻¹ ^ 4 * ‖hat u g ξ‖ + c * (W ξ ^ m * (W ξ)⁻¹ ^ 4 * ‖hat u h₀ ξ‖) +
            c * (2 * Real.pi) * (W ξ ^ m * (W ξ)⁻¹ ^ 4 * ‖hat u h₁ ξ‖) +
            c * (2 * Real.pi) * (W ξ ^ m * (W ξ)⁻¹ ^ 4 * ‖hat u h₂ ξ‖) :=
        ((ih g hg).fun_add ((ih h₀ t₀).const_mul _) |>.fun_add ((ih h₁ t₁).const_mul _)).fun_add
          ((ih h₂ t₂).const_mul _)
      refine hmaj.mono' (((hWc.pow _).mul (hWi.pow _)).mul
        (continuous_hat hu hg).norm).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      have hπ := Real.pi_pos
      have hW00 := hW0 ξ
      have hc0 : 0 < c := by positivity
      have hκ : ∀ j : Fin 2, ‖((-2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I‖ ≤ 2 * Real.pi * W ξ := by
        intro j
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_neg, abs_two, abs_of_pos hπ]
        have hj : |ξ j| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ j
        exact mul_le_mul_of_nonneg_left (hj.trans (hWn ξ)) (by positivity)
      have hbd : 4 * Real.pi ^ 2 * ν * ‖ξ‖ ^ 2 * ‖hat u g ξ‖ ≤
          W ξ * (‖hat u h₀ ξ‖ + 2 * Real.pi * ‖hat u h₁ ξ‖ + 2 * Real.pi * ‖hat u h₂ ξ‖) := by
        have h := congrArg norm (hid ξ)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
        rw [h]
        refine (norm_add₃_le).trans ?_
        rw [norm_mul _ (hat u h₁ ξ), norm_mul _ (hat u h₂ ξ)]
        have h0' : ‖hat u h₀ ξ‖ ≤ W ξ * ‖hat u h₀ ξ‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (hW1 ξ)
        have h1' := mul_le_mul_of_nonneg_right (hκ 0) (norm_nonneg (hat u h₁ ξ))
        have h2' := mul_le_mul_of_nonneg_right (hκ 1) (norm_nonneg (hat u h₂ ξ))
        nlinarith [h0', h1', h2']
      have hstep : W ξ * ‖hat u g ξ‖ ≤ ‖hat u g ξ‖ + c * ‖hat u h₀ ξ‖ +
          c * (2 * Real.pi) * ‖hat u h₁ ξ‖ + c * (2 * Real.pi) * ‖hat u h₂ ξ‖ := by
        have h1 := mul_le_mul_of_nonneg_left hbd hc0.le
        have h2 : c * (4 * Real.pi ^ 2 * ν * ‖ξ‖ ^ 2 * ‖hat u g ξ‖) =
            ‖ξ‖ ^ 2 * ‖hat u g ξ‖ := by
          rw [cdef]; field_simp
        have h3 : W ξ * (W ξ * ‖hat u g ξ‖) ≤ W ξ * (‖hat u g ξ‖ + c * ‖hat u h₀ ξ‖ +
            c * (2 * Real.pi) * ‖hat u h₁ ξ‖ + c * (2 * Real.pi) * ‖hat u h₂ ξ‖) := by
          have h4 : ‖hat u g ξ‖ ≤ W ξ * ‖hat u g ξ‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (hW1 ξ)
          have h5 : W ξ * (W ξ * ‖hat u g ξ‖) = ‖hat u g ξ‖ + ‖ξ‖ ^ 2 * ‖hat u g ξ‖ := by
            rw [← mul_assoc, ← pow_two, hW2]; ring
          rw [h5, ← h2]
          nlinarith [h1, h4]
        exact le_of_mul_le_mul_left h3 hW00
      rw [Real.norm_of_nonneg (by positivity)]
      have h := mul_le_mul_of_nonneg_left hstep
        (show 0 ≤ W ξ ^ m * (W ξ)⁻¹ ^ 4 by positivity)
      calc W ξ ^ (m + 1) * (W ξ)⁻¹ ^ 4 * ‖hat u g ξ‖
          = W ξ ^ m * (W ξ)⁻¹ ^ 4 * (W ξ * ‖hat u g ξ‖) := by ring
        _ ≤ _ := h
        _ = _ := by ring
  refine (P (k + 4) g hg).mono' ((continuous_norm.pow k).mul
    (continuous_hat hu hg).norm).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have h : W ξ ^ (k + 4) * (W ξ)⁻¹ ^ 4 = W ξ ^ k := by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (hW0 ξ).ne', one_pow, mul_one]
  rw [Real.norm_of_nonneg (by positivity), h]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hWn ξ) _) (norm_nonneg _)

/-- A function whose Fourier transform has all moments integrable is smooth almost everywhere. -/
private theorem exists_contDiff_ae_eq {v : Plane → ℂ} (hv : Integrable v)
    (hm : ∀ k : ℕ, Integrable fun ξ : Plane => ‖ξ‖ ^ k * ‖𝓕 v ξ‖) :
    ∃ w : Plane → ℂ, ContDiff ℝ (⊤ : ℕ∞) w ∧ w =ᵐ[volume] v := by
  have hcont : Continuous (𝓕 v) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).continuous₂ hv
  have hFv : Integrable (𝓕 v) := by
    have h0 := hm 0
    simp only [pow_zero, one_mul] at h0
    exact (integrable_norm_iff hcont.aestronglyMeasurable).mp h0
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (𝓕 (𝓕 v)) := Real.contDiff_fourier fun n _ => hm n
  set w : Plane → ℂ := 𝓕⁻ (𝓕 v) with wdef
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := by
    have : w = fun x => 𝓕 (𝓕 v) (-x) := by
      rw [wdef]; exact funext fun x => Real.fourierInv_eq_fourier_neg _ _
    rw [this]
    exact hsm.comp contDiff_neg
  refine ⟨w, hw, ?_⟩
  refine ae_eq_of_integral_contDiff_smul_eq hw.continuous.locallyIntegrable hv.locallyIntegrable
    fun g hg hgc => ?_
  set G : Plane → ℂ := fun x => (g x : ℂ) with Gdef
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := Complex.ofRealCLM.contDiff.comp hg
  have hGc : HasCompactSupport G := hgc.comp_left Complex.ofReal_zero
  have hG : Integrable G := hGs.continuous.integrable_of_hasCompactSupport hGc
  have hFG : Integrable (𝓕 G) := by
    have h := (𝓕 (hGc.toSchwartzMap hGs)).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at h
  have hFiG : Integrable (𝓕⁻ G) := by
    have : 𝓕⁻ G = fun x => 𝓕 G (-x) := funext fun x => Real.fourierInv_eq_fourier_neg _ _
    rw [this]
    exact hFG.comp_neg
  have s1 : ∫ x, 𝓕⁻ (𝓕 v) x * G x = ∫ ξ, 𝓕 v ξ * 𝓕⁻ G ξ := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := -innerₗ Plane) (f := 𝓕 v) (g := G) Real.continuous_fourierChar
      (by exact continuous_inner.neg) hFv hG
    have hflip : (-innerₗ Plane).flip = -innerₗ Plane := by
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply, real_inner_comm]
    rw [hflip] at h
    simp only [smul_eq_mul] at h
    exact h
  have s2 : ∫ ξ, 𝓕 v ξ * 𝓕⁻ G ξ = ∫ x, v x * 𝓕 (𝓕⁻ G) x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := innerₗ Plane) (f := v) (g := 𝓕⁻ G) Real.continuous_fourierChar
      (by exact continuous_inner) hv hFiG
    rw [flip_innerₗ] at h
    simp only [smul_eq_mul] at h
    exact h
  have s3 : 𝓕 (𝓕⁻ G) = G := hGs.continuous.fourier_fourierInv_eq hG hFG
  calc ∫ x, g x • w x = ∫ x, 𝓕⁻ (𝓕 v) x * G x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Gdef, wdef, Complex.real_smul, mul_comm]
    _ = ∫ x, v x * G x := by rw [s1, s2, s3]
    _ = ∫ x, g x • v x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Gdef, Complex.real_smul, mul_comm]

/-- Cut-off solutions of the very weak equation `∫ u (ν Δφ + a₀ ∂₀φ + a₁ ∂₁φ) = 0` are smooth. -/
theorem exists_contDiff_cutoff {U : Set Plane} {ν : ℝ} (hν : 0 < ν) {a₀ a₁ : Plane → ℝ}
    (ha₀ : ContDiff ℝ (⊤ : ℕ∞) a₀) (ha₁ : ContDiff ℝ (⊤ : ℕ∞) a₁) {u : Plane → ℝ}
    (hu : LocallyIntegrableOn u U)
    (hvw : ∀ φ, IsTest U φ → ∫ x, u x *
      (ν * (fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single 0 1)) x
              (EuclideanSpace.single 0 1) +
            fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single 1 1)) x
              (EuclideanSpace.single 1 1)) +
        a₀ x * fderiv ℝ φ x (EuclideanSpace.single 0 1) +
        a₁ x * fderiv ℝ φ x (EuclideanSpace.single 1 1)) = 0)
    {g : Plane → ℝ} (hg : IsTest U g) :
    ∃ w : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ w =ᵐ[volume] fun x => g x * u x := by
  have ha : ∀ j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (![a₀, a₁] j) := by
    intro j; fin_cases j
    exacts [ha₀, ha₁]
  have hvw' : ∀ φ, IsTest U φ → ∫ x, u x * op ν ![a₀, a₁] φ x = 0 := fun φ hφ => hvw φ hφ
  obtain ⟨w, hw, hwv⟩ := exists_contDiff_ae_eq (integrable_cut hu hg)
    (integrable_moment_hat hν ha hu hvw' hg)
  refine ⟨fun x => (w x).re, Complex.reCLM.contDiff.comp hw, hwv.mono fun x hx => ?_⟩
  simp only [hx, ← Complex.ofReal_mul, Complex.ofReal_re]

end PlanarASD.Smoothness
