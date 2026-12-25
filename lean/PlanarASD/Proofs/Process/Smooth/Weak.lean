module

public import PlanarASD.Statements.Background.Process.Covariance
import PlanarASD.Proofs.PDE.Resolvent.Basic
import PlanarASD.Proofs.PDE.Resolvent.Properties
import PlanarASD.Proofs.PDE.Spaces.Test
import PlanarASD.Proofs.Process.KilledResolvent
import PlanarASD.Proofs.Process.Laplace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The stochastic differential equation in the weak form (`DiffusionSmooth.Stmt`), §1.1

For a `C¹` stream and a test function `φ`, `φ` solves the Dirichlet problem of `λ - 𝓛_ν` with the
right side `λφ - νΔφ - 𝐟·∇φ` in every large square. So `φ` is the resolvent of this function, and
the statement follows by the uniqueness of Laplace transforms. -/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD

namespace Smooth

/-- The unit vectors. -/
private noncomputable abbrev e (i : Fin 2) : Plane := EuclideanSpace.single i 1

/-- The partial derivative. -/
private noncomputable abbrev pd (i : Fin 2) (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x (e i)

/-- The generator on a test function, for a smooth stream. -/
private noncomputable def gen (ν : ℝ) (ψ φ : Plane → ℝ) (x : Plane) : ℝ :=
  ν * Laplacian.laplacian φ x + ⟪-rot (∇ ψ x), ∇ φ x⟫

private theorem gradient_apply (f : Plane → ℝ) (x : Plane) (i : Fin 2) : (∇ f x) i = pd i f x := by
  have h : ⟪∇ f x, e i⟫ = fderiv ℝ f x (e i) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [pd, ← h, EuclideanSpace.inner_single_right]
  simp

private theorem inner_two (a b : Plane) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private theorem inner_rot (a b : Plane) : ⟪rot a, b⟫ = -a 1 * b 0 + a 0 * b 1 := by
  rw [inner_two]
  simp [rot]

variable {φ χ ψ : Plane → ℝ}

private theorem smooth2 (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ 2 φ :=
  hφ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))

private theorem pd_smooth (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin 2) : ContDiff ℝ 1 (pd i φ) :=
  ((smooth2 hφ).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem pd_compact (hφ : HasCompactSupport φ) (i : Fin 2) : HasCompactSupport (pd i φ) :=
  hφ.fderiv_apply ℝ (e i)

private theorem laplacian_eq (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Plane) :
    Laplacian.laplacian φ x = pd 0 (pd 0 φ) x + pd 1 (pd 1 φ) x := by
  have h : ∀ i, iteratedFDeriv ℝ 2 φ x ![e i, e i] = pd i (pd i φ) x := by
    intro i
    have d : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (((smooth2 hφ).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ φ) x (e i) (e i) =
      fderiv ℝ (fun y => fderiv ℝ φ y (e i)) x (e i)
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  have b : ∀ i, EuclideanSpace.basisFun (Fin 2) ℝ i = e i := fun i =>
    EuclideanSpace.basisFun_apply (Fin 2) ℝ i
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, b, h]

private theorem pd_comm (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Plane) :
    pd 0 (pd 1 φ) x = pd 1 (pd 0 φ) x := by
  have d : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (((smooth2 hφ).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have h : ∀ i j, pd i (pd j φ) x = fderiv ℝ (fderiv ℝ φ) x (e i) (e j) := by
    intro i j
    change fderiv ℝ (fun y => fderiv ℝ φ y (e j)) x (e i) = _
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  rw [h, h]
  exact ((smooth2 hφ).contDiffAt.isSymmSndFDerivAt (by simp)) (e 0) (e 1)

/-- Integration by parts against a smooth function with compact support. -/
private theorem parts {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (i : Fin 2) :
    ∫ x, f x * pd i χ x = -∫ x, pd i f x * χ x := by
  have h1 : ContDiff ℝ 1 χ := (smooth2 hχ).of_le (by norm_num)
  have df := hf.differentiable one_ne_zero
  have dχ := h1.differentiable one_ne_zero
  have c1 : Continuous (pd i f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c2 : Continuous (pd i χ) := (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => df x) (fun x _ => dχ x)
  · exact (c1.mul h1.continuous).integrable_of_hasCompactSupport (pd_compact cf i).mul_right
  · exact (hf.continuous.mul c2).integrable_of_hasCompactSupport cf.mul_right
  · exact (hf.continuous.mul h1.continuous).integrable_of_hasCompactSupport cf.mul_right

/-- The weak form of the generator, for a smooth stream. -/
private theorem weak {ν : ℝ} (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (cφ : HasCompactSupport φ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (cχ : HasCompactSupport χ) :
    ∫ x, ⟪flux ν ψ (∇ φ) x, ∇ χ x⟫ = -∫ x, gen ν ψ φ x * χ x := by
  have χ1 : ContDiff ℝ 1 χ := (smooth2 hχ).of_le (by norm_num)
  have cψ := hψ.continuous
  have cont_pd : ∀ {f : Plane → ℝ}, ContDiff ℝ 1 f → ∀ i, Continuous (pd i f) := fun h i =>
    (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have φ1 : ContDiff ℝ 1 φ := (smooth2 hφ).of_le (by norm_num)
  have A : ∀ i, ContDiff ℝ 1 (pd i φ) := pd_smooth hφ
  have cA : ∀ i, HasCompactSupport (pd i φ) := pd_compact cφ
  have ψA : ∀ i, ContDiff ℝ 1 (fun x => ψ x * pd i φ x) := fun i => hψ.mul (A i)
  have cψA : ∀ i, HasCompactSupport (fun x => ψ x * pd i φ x) := fun i => (cA i).mul_left
  have int1 : ∀ (f : Plane → ℝ), Continuous f → HasCompactSupport f → ∀ i,
      Integrable (fun x => f x * pd i χ x) := fun f hf hc i =>
    (hf.mul (cont_pd χ1 i)).integrable_of_hasCompactSupport hc.mul_right
  have int2 : ∀ (f : Plane → ℝ), Continuous f → Integrable (fun x => f x * χ x) := fun f hf =>
    (hf.mul χ1.continuous).integrable_of_hasCompactSupport cχ.mul_left
  -- the left side
  have lhs : ∀ x, ⟪flux ν ψ (∇ φ) x, ∇ χ x⟫ =
      ν * (pd 0 φ x * pd 0 χ x) + ν * (pd 1 φ x * pd 1 χ x) -
        (ψ x * pd 1 φ x) * pd 0 χ x + (ψ x * pd 0 φ x) * pd 1 χ x := by
    intro x
    rw [flux, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_two, inner_rot]
    simp only [gradient_apply]
    ring
  have i1 : Integrable fun x => ν * (pd 0 φ x * pd 0 χ x) :=
    (int1 _ (A 0).continuous (cA 0) 0).const_mul ν
  have i2 : Integrable fun x => ν * (pd 1 φ x * pd 1 χ x) :=
    (int1 _ (A 1).continuous (cA 1) 1).const_mul ν
  have i3 : Integrable fun x => (ψ x * pd 1 φ x) * pd 0 χ x :=
    int1 _ (ψA 1).continuous (cψA 1) 0
  have i4 : Integrable fun x => (ψ x * pd 0 φ x) * pd 1 χ x :=
    int1 _ (ψA 0).continuous (cψA 0) 1
  have I1 : ∫ x, ⟪flux ν ψ (∇ φ) x, ∇ χ x⟫ =
      ν * (∫ x, pd 0 φ x * pd 0 χ x) + ν * (∫ x, pd 1 φ x * pd 1 χ x) -
        (∫ x, (ψ x * pd 1 φ x) * pd 0 χ x) + ∫ x, (ψ x * pd 0 φ x) * pd 1 χ x := by
    have i12 : Integrable fun x =>
        ν * (pd 0 φ x * pd 0 χ x) + ν * (pd 1 φ x * pd 1 χ x) := i1.add i2
    have i123 : Integrable fun x => ν * (pd 0 φ x * pd 0 χ x) + ν * (pd 1 φ x * pd 1 χ x) -
        (ψ x * pd 1 φ x) * pd 0 χ x := i12.sub i3
    rw [integral_congr_ae (Eventually.of_forall lhs), integral_add i123 i4,
      integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
  rw [I1, parts (A 0) (cA 0) hχ 0, parts (A 1) (cA 1) hχ 1, parts (ψA 1) (cψA 1) hχ 0,
    parts (ψA 0) (cψA 0) hχ 1]
  -- the derivatives of the products
  have prod : ∀ i j x, pd i (fun y => ψ y * pd j φ y) x =
      pd i ψ x * pd j φ x + ψ x * pd i (pd j φ) x := by
    intro i j x
    have d1 := (hψ.differentiable one_ne_zero) x
    have d2 := ((A j).differentiable one_ne_zero) x
    rw [pd, fderiv_fun_mul d1 d2]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change ψ x * pd i (pd j φ) x + pd j φ x * pd i ψ x = _
    ring
  have j1 : Integrable fun x => pd 0 (pd 0 φ) x * χ x := int2 _ (cont_pd (A 0) 0)
  have j2 : Integrable fun x => pd 1 (pd 1 φ) x * χ x := int2 _ (cont_pd (A 1) 1)
  have j3 : Integrable fun x => pd 0 (fun y => ψ y * pd 1 φ y) x * χ x :=
    int2 _ (cont_pd (ψA 1) 0)
  have j4 : Integrable fun x => pd 1 (fun y => ψ y * pd 0 φ y) x * χ x :=
    int2 _ (cont_pd (ψA 0) 1)
  have rhs : ∀ x, gen ν ψ φ x * χ x =
      ν * (pd 0 (pd 0 φ) x * χ x) + ν * (pd 1 (pd 1 φ) x * χ x) -
        pd 0 (fun y => ψ y * pd 1 φ y) x * χ x + pd 1 (fun y => ψ y * pd 0 φ y) x * χ x := by
    intro x
    rw [gen, inner_neg_left, inner_rot, laplacian_eq hφ, prod 0 1, prod 1 0, pd_comm hφ]
    simp only [gradient_apply]
    ring
  have k12 : Integrable fun x =>
      ν * (pd 0 (pd 0 φ) x * χ x) + ν * (pd 1 (pd 1 φ) x * χ x) :=
    (j1.const_mul ν).add (j2.const_mul ν)
  have k123 : Integrable fun x => ν * (pd 0 (pd 0 φ) x * χ x) + ν * (pd 1 (pd 1 φ) x * χ x) -
      pd 0 (fun y => ψ y * pd 1 φ y) x * χ x := k12.sub j3
  rw [integral_congr_ae (Eventually.of_forall rhs), integral_add k123 j4,
    integral_sub k12 j3, integral_add (j1.const_mul ν) (j2.const_mul ν), integral_const_mul,
    integral_const_mul]
  ring

private theorem gen_continuous {ν : ℝ} (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (gen ν ψ φ) := by
  have cp : ∀ {f : Plane → ℝ}, ContDiff ℝ 1 f → ∀ i, Continuous (pd i f) := fun h i =>
    (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have φ1 : ContDiff ℝ 1 φ := (smooth2 hφ).of_le (by norm_num)
  have e : gen ν ψ φ = fun x => ν * (pd 0 (pd 0 φ) x + pd 1 (pd 1 φ) x) +
      -(-pd 1 ψ x * pd 0 φ x + pd 0 ψ x * pd 1 φ x) := by
    funext x
    rw [gen, inner_neg_left, inner_rot, laplacian_eq hφ]
    simp only [gradient_apply]
  rw [e]
  exact (continuous_const.mul ((cp (pd_smooth hφ 0) 0).add (cp (pd_smooth hφ 1) 1))).add
    (((cp hψ 1).neg.mul (cp φ1 0)).add ((cp hψ 0).mul (cp φ1 1))).neg

private theorem gen_zero {ν : ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {x : Plane}
    (hx : x ∉ tsupport φ) : gen ν ψ φ x = 0 := by
  have ev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have d1 : ∀ i, pd i φ =ᶠ[𝓝 x] 0 := by
    intro i
    filter_upwards [ev.eventuallyEq_nhds] with y hy
    change fderiv ℝ φ y (e i) = 0
    rw [show fderiv ℝ φ y = fderiv ℝ (0 : Plane → ℝ) y from hy.fderiv_eq]
    simp
  have d2 : ∀ i, pd i (pd i φ) x = 0 := by
    intro i
    change fderiv ℝ (pd i φ) x (e i) = 0
    rw [(d1 i).fderiv_eq]
    simp
  have d0 : ∀ i, pd i φ x = 0 := fun i => (d1 i).eq_of_nhds
  rw [gen, inner_neg_left, inner_rot, laplacian_eq hφ]
  simp only [gradient_apply, d2, d0, add_zero, mul_zero, neg_zero]

/-- The Laplace transform of `∫₀^t m`. -/
private theorem laplace_primitive {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ} (hC : ∀ s, |m s| ≤ C)
    {lam : ℝ} (hl : 0 < lam) :
    IntegrableOn (fun t => Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, m s) (Ioi 0) ∧
      lam * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, m s =
        ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * m t := by
  set M : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, m s with hM
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have dM : ∀ t, HasDerivAt M (m t) t := fun t => (hm.integral_hasStrictDerivAt 0 t).hasDerivAt
  have cM : Continuous M := continuous_iff_continuousAt.2 fun t => (dM t).continuousAt
  have bound : ∀ t, 0 ≤ t → ‖Real.exp (-lam * t) * M t‖ ≤
      C * (2 / lam) * Real.exp (-(lam / 2) * t) := by
    intro t ht
    have h1 : |M t| ≤ C * t := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := C)
        (f := m) fun s _ => hC s
      rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at this
    have h2 : t ≤ 2 / lam * Real.exp (lam / 2 * t) := by
      have h3 := Real.add_one_le_exp (lam / 2 * t)
      rw [div_mul_eq_mul_div, le_div_iff₀ hl]
      linarith
    have h4 : Real.exp (-lam * t) * Real.exp (lam / 2 * t) = Real.exp (-(lam / 2) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 C0))
      (Real.exp_pos _).le).trans_eq ?_
    rw [← h4]
    ring
  have half : IntegrableOn (fun t => C * (2 / lam) * Real.exp (-(lam / 2) * t)) (Ioi 0) :=
    (Process.integrableOn_exp_neg_mul (half_pos hl)).const_mul _
  have intM : IntegrableOn (fun t => Real.exp (-lam * t) * M t) (Ioi 0) := by
    refine half.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => bound t (le_of_lt ht)))
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      cM).aestronglyMeasurable
  have intm : IntegrableOn (fun t => Real.exp (-lam * t) * m t) (Ioi 0) :=
    (Process.integrableOn_exp_neg_mul hl).mul_bdd (c := C) hm.aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hC s)
  refine ⟨intM, ?_⟩
  set F : ℝ → ℝ := fun t => -(Real.exp (-lam * t) * M t) with hF
  have dF : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F
      (lam * (Real.exp (-lam * t) * M t) - Real.exp (-lam * t) * m t) t := by
    intro t _
    have de : HasDerivAt (fun t => Real.exp (-lam * t)) (Real.exp (-lam * t) * -lam) t := by
      have := ((hasDerivAt_id t).const_mul (-lam)).exp
      simpa using this
    refine (de.mul (dM t)).neg.congr_deriv ?_
    ring
  have lim : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun t => C * (2 / lam) * Real.exp (-(lam / 2) * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -(lam / 2) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos hl))
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (C * (2 / lam))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hF]
    change ‖-(Real.exp (-lam * t) * M t)‖ ≤ _
    rw [norm_neg]
    exact bound t ht
  have i1 : IntegrableOn (fun t => lam * (Real.exp (-lam * t) * M t)) (Ioi 0) :=
    intM.const_mul lam
  have i2 : IntegrableOn
      (fun t => lam * (Real.exp (-lam * t) * M t) - Real.exp (-lam * t) * m t) (Ioi 0) :=
    i1.sub intm
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' dF i2 lim
  have F0 : F 0 = 0 := by
    simp [hF, hM]
  rw [F0, sub_zero, integral_sub i1 intm, integral_const_mul] at key
  exact sub_eq_zero.1 key

end Smooth

open Smooth Process

/-- The diffusion of a `C¹` stream solves (1.1) in the weak form, §1.1. -/
theorem DiffusionSmooth.proof : DiffusionSmooth.Stmt := by
  intro ν ψ φ P x t hν _ hψ hD hφ
  change ∫ ω, φ (ω t) ∂(P x) = φ x + ∫ s in Ioc (0 : ℝ) t,
    ∫ ω, gen ν ψ φ (ω s.toNNReal) ∂(P x)
  have := hD.isMarkovKernel
  have sm := hφ.contDiff
  have cφ := hφ.compact
  have φc : Continuous φ := sm.continuous
  have Lc : Continuous (gen ν ψ φ) := gen_continuous hψ sm
  have Ls : HasCompactSupport (gen ν ψ φ) :=
    HasCompactSupport.intro cφ fun y hy => gen_zero sm hy
  obtain ⟨Cφ, hCφ⟩ := cφ.exists_bound_of_continuous φc
  obtain ⟨CL, hCL⟩ := Ls.exists_bound_of_continuous Lc
  simp only [Real.norm_eq_abs] at hCφ hCL
  obtain ⟨R, hR⟩ := cφ.isBounded.exists_norm_le
  set g : ℝ → ℝ := fun s => ∫ ω, φ (ω s.toNNReal) ∂(P x) with hg
  set m : ℝ → ℝ := fun s => ∫ ω, gen ν ψ φ (ω s.toNNReal) ∂(P x) with hm
  have gc : Continuous g :=
    (continuous_integral_eval φc hCφ).comp continuous_real_toNNReal
  have mc : Continuous m :=
    (continuous_integral_eval Lc hCL).comp continuous_real_toNNReal
  have gb : ∀ s, |g s| ≤ Cφ := fun s => abs_integral_eval_le hCφ _
  have mb : ∀ s, |m s| ≤ CL := fun s => abs_integral_eval_le hCL _
  have g0 : g 0 = φ x := by
    have h : ∀ᵐ ω ∂(P x), φ (ω (0 : ℝ).toNNReal) = φ x := by
      filter_upwards [hD.start x] with ω hω
      rw [Real.toNNReal_zero, hω]
    change ∫ ω, φ (ω (0 : ℝ).toNNReal) ∂(P x) = φ x
    rw [integral_congr_ae h, integral_const]
    simp
  have intg : ∀ lam : ℝ, 0 < lam → IntegrableOn (fun s => Real.exp (-lam * s) * g s) (Ioi 0) :=
    fun lam hl => (Process.integrableOn_exp_neg_mul hl).mul_bdd (c := Cφ) gc.aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact gb s)
  have intm : ∀ lam : ℝ, 0 < lam → IntegrableOn (fun s => Real.exp (-lam * s) * m s) (Ioi 0) :=
    fun lam hl => (Process.integrableOn_exp_neg_mul hl).mul_bdd (c := CL) mc.aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact mb s)
  -- `φ` is the resolvent of `λφ - Lφ`
  have res : ∀ lam : ℝ, 0 < lam → φ x = ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) *
      (lam * g s - m s) := by
    intro lam hl
    set f : Plane → ℝ := fun y => lam * φ y - gen ν ψ φ y with hf
    have fc : Continuous f := (continuous_const.mul φc).sub Lc
    have fb : ∀ y, |f y| ≤ lam * Cφ + CL := fun y => by
      refine (abs_sub _ _).trans (add_le_add ?_ (hCL y))
      rw [abs_mul, abs_of_pos hl]
      exact mul_le_mul_of_nonneg_left (hCφ y) hl.le
    have sq : ∀ n : ℕ, 2 * R < n → 2 * |x 0| < n → 2 * |x 1| < n →
        killedResolvent P (openSquare 0 n) lam f x = φ x := by
      intro n hn h0 h1
      set U := openSquare (0 : Plane) n with hU
      have Uo : IsOpen U := Spaces.isOpen_openSquare 0 n
      have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) h0
      have sub : tsupport φ ⊆ U := by
        intro y hy i
        have h1 := (PiLp.norm_apply_le y i).trans (hR y hy)
        rw [Real.norm_eq_abs] at h1
        have h2 : (0 : Plane) i = 0 := rfl
        rw [h2, sub_zero]
        linarith
      have xU : x ∈ U := by
        intro i
        have h2 : (0 : Plane) i = 0 := rfl
        rw [h2, sub_zero]
        fin_cases i
        · change |x 0| < _
          linarith
        · change |x 1| < _
          linarith
      have test : IsTest U φ := ⟨sm, cφ, sub⟩
      have sol : IsDirichletSolution ν ψ U lam f φ := by
        refine ⟨∇ φ, Resolvent.isH10_of_isTest test, fun χ hχ => ?_⟩
        have zero : ∀ y ∉ U, χ y = 0 := fun y hy =>
          image_eq_zero_of_notMem_tsupport fun h => hy (hχ.support h)
        have full : ∀ h : Plane → ℝ, ∫ y in U, h y * χ y = ∫ y, h y * χ y := fun h =>
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [zero y hy, mul_zero]
        have fl : ∫ y in U, ⟪flux ν ψ (∇ φ) y, ∇ χ y⟫ = ∫ y, ⟪flux ν ψ (∇ φ) y, ∇ χ y⟫ := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
          have ev : χ =ᶠ[𝓝 y] 0 :=
            notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hχ.support h)
          have : ∇ χ y = 0 := by
            rw [gradient, ev.fderiv_eq]
            simp
          rw [this, inner_zero_right]
        have χ1 : ContDiff ℝ 1 χ := (smooth2 hχ.contDiff).of_le (by norm_num)
        have i1 : Integrable fun y => φ y * χ y :=
          (φc.mul χ1.continuous).integrable_of_hasCompactSupport cφ.mul_right
        have i2 : Integrable fun y => gen ν ψ φ y * χ y :=
          (Lc.mul χ1.continuous).integrable_of_hasCompactSupport Ls.mul_right
        have i3 : Integrable fun y => lam * (φ y * χ y) := i1.const_mul lam
        rw [full φ, fl, full f, weak hψ sm cφ hχ.contDiff hχ.compact]
        have e : ∀ y, f y * χ y = lam * (φ y * χ y) - gen ν ψ φ y * χ y := fun y => by
          rw [hf]
          ring
        rw [integral_congr_ae (Eventually.of_forall e), integral_sub i3 i2, integral_const_mul]
        ring
      obtain ⟨hc, hs⟩ := hD.generator 0 n n0 lam hl f fc.measurable ⟨_, fb⟩
      have hae := ResolventUnique.proof ν lam n ψ f _ _ 0 hν hψ.continuous hl.le hs sol
      exact Measure.eqOn_open_of_ae_eq hae Uo hc φc.continuousOn xU
    have lim := tendsto_killedResolvent (P := P) (x := x) fc.measurable fb hl
    have ev : ∀ᶠ n : ℕ in atTop, killedResolvent P (openSquare 0 n) lam f x = φ x := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * R)),
        tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * |x 0|)),
        tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * |x 1|))] with n a b c
      exact sq n a b c
    have free : φ x = freeResolvent P lam f x :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (ev.mono fun n h => h.symm)) lim
    rw [free, freeResolvent]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have i1 : Integrable (fun ω : Path => φ (ω s.toNNReal)) (P x) :=
      Integrable.of_bound (φc.measurable.comp
        (ContinuousMap.measurable_eval _)).aestronglyMeasurable Cφ
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hCφ _)
    have i2 : Integrable (fun ω : Path => gen ν ψ φ (ω s.toNNReal)) (P x) :=
      Integrable.of_bound (Lc.measurable.comp
        (ContinuousMap.measurable_eval _)).aestronglyMeasurable CL
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hCL _)
    have i3 : Integrable (fun ω : Path => lam * φ (ω s.toNNReal)) (P x) := i1.const_mul lam
    change Real.exp (-lam * s) * ∫ ω, (lam * φ (ω s.toNNReal) - gen ν ψ φ (ω s.toNNReal)) ∂(P x)
      = Real.exp (-lam * s) * (lam * g s - m s)
    rw [integral_sub i3 i2, integral_const_mul]
  -- the Laplace transform of the difference vanishes
  set h : ℝ → ℝ := fun s => g s - φ x - ∫ u in (0 : ℝ)..s, m u with hh
  have hc : Continuous h := by
    refine (gc.sub continuous_const).sub (continuous_iff_continuousAt.2 fun s => ?_)
    exact (mc.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  have split : ∀ lam : ℝ, 0 < lam → IntegrableOn (fun s => Real.exp (-lam * s) * h s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * h s = 0 := by
    intro lam hl
    obtain ⟨iM, eM⟩ := laplace_primitive mc mb hl
    have i0 : IntegrableOn (fun s => Real.exp (-lam * s) * φ x) (Ioi 0) :=
      (Process.integrableOn_exp_neg_mul hl).mul_const _
    have i01 : IntegrableOn
        (fun s => Real.exp (-lam * s) * g s - Real.exp (-lam * s) * φ x) (Ioi 0) :=
      (intg lam hl).sub i0
    have e : ∀ s, Real.exp (-lam * s) * h s =
        Real.exp (-lam * s) * g s - Real.exp (-lam * s) * φ x -
          Real.exp (-lam * s) * ∫ u in (0 : ℝ)..s, m u := fun s => by
      rw [hh]
      ring
    have ig : IntegrableOn (fun s => Real.exp (-lam * s) * g s - Real.exp (-lam * s) * φ x -
        Real.exp (-lam * s) * ∫ u in (0 : ℝ)..s, m u) (Ioi 0) := i01.sub iM
    refine ⟨ig.congr (Eventually.of_forall fun s => (e s).symm), ?_⟩
    have one : ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) = 1 / lam := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hl) 0, mul_zero, Real.exp_zero]
      field_simp
    have r := res lam hl
    have e2 : ∀ s, Real.exp (-lam * s) * (lam * g s - m s) =
        lam * (Real.exp (-lam * s) * g s) - Real.exp (-lam * s) * m s := fun s => by ring
    have i4 : IntegrableOn (fun s => lam * (Real.exp (-lam * s) * g s)) (Ioi 0) :=
      (intg lam hl).const_mul lam
    rw [integral_congr_ae (Eventually.of_forall e2), integral_sub i4 (intm lam hl),
      integral_const_mul] at r
    rw [integral_congr_ae (Eventually.of_forall e), integral_sub i01 iM,
      integral_sub (intg lam hl) i0, integral_mul_const, one]
    have key : lam * ((∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * g s) - 1 / lam * φ x -
        ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * ∫ u in (0 : ℝ)..s, m u) = 0 := by
      rw [mul_sub, mul_sub, eM, ← mul_assoc, mul_one_div_cancel hl.ne', one_mul]
      linarith
    exact (mul_eq_zero.1 key).resolve_left hl.ne'
  have ae : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), h s = 0 := by
    refine ae_eq_zero_of_laplace ?_ fun lam hl => (split lam (one_pos.trans_le hl)).2
    refine (split 1 one_pos).1.congr (Eventually.of_forall fun s => ?_)
    simp only [neg_mul, one_mul]
  have zero : EqOn h (fun _ => 0) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq ae isOpen_Ioi hc.continuousOn continuousOn_const
  have ht : h t = 0 := by
    rcases eq_or_lt_of_le t.2 with h0 | h0
    · have : (t : ℝ) = 0 := h0.symm
      rw [this, hh]
      change g 0 - φ x - ∫ u in (0 : ℝ)..0, m u = 0
      rw [g0, intervalIntegral.integral_same, sub_self, sub_zero]
    · exact zero h0
  have gt : g t = ∫ ω, φ (ω t) ∂(P x) := by
    rw [hg]
    simp only [Real.toNNReal_coe]
  rw [← gt, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  change g t = φ x + ∫ u in (0 : ℝ)..t, m u
  rw [hh] at ht
  change g t - φ x - (∫ u in (0 : ℝ)..t, m u) = 0 at ht
  linarith

end PlanarASD
