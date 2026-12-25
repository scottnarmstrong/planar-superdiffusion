module

public import PlanarASD.Defs.Particle
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Solutions in a square under scaling and translation

For the covariance of the diffusion (Proposition 12.4): the image of a solution of
`λu - ∇·((νI + ψJ)∇u) = f` under `y ↦ a + r y` is a solution of the image equation, and a constant
added to the stream does not change the equation.
-/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarASD.Process

variable {a : Plane} {r : ℝ} {V : Set Plane}

/-- The map `y ↦ a + r y` as a homeomorphism. -/
private noncomputable def affine (a : Plane) (hr : r ≠ 0) : Plane ≃ₜ Plane :=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft a)

private theorem affine_apply (hr : r ≠ 0) (y : Plane) : affine a hr y = a + r • y := rfl

private theorem map_affine_restrict (a : Plane) (hr : r ≠ 0) (V : Set Plane) :
    Measure.map (affine a hr) (volume.restrict (affine a hr ⁻¹' V)) =
      ENNReal.ofReal (r ^ 2)⁻¹ • volume.restrict V := by
  have h : Measure.map (affine a hr) volume = ENNReal.ofReal (r ^ 2)⁻¹ • volume := by
    have h1 : (affine a hr : Plane → Plane) = (fun x => a + x) ∘ fun y => r • y := rfl
    rw [h1, ← Measure.map_map (measurable_const_add a) (measurable_const_smul r),
      Measure.map_addHaar_smul volume hr, Measure.map_smul, map_add_left_eq_self,
      finrank_euclideanSpace_fin, abs_of_nonneg (by positivity)]
    exact (measurable_const_add a).aemeasurable
  rw [← (affine a hr).measurableEmbedding.restrict_map, h, Measure.restrict_smul]

private theorem setIntegral_affine (a : Plane) (hr : r ≠ 0) (V : Set Plane) (f : Plane → ℝ) :
    ∫ x in V, f x = r ^ 2 * ∫ y in affine a hr ⁻¹' V, f (a + r • y) := by
  have h := (affine a hr).measurableEmbedding.integral_map
    (μ := volume.restrict (affine a hr ⁻¹' V)) f
  rw [map_affine_restrict, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h
  simp only [affine_apply] at h
  rw [← h, mul_inv_cancel_left₀ (pow_ne_zero 2 hr)]

private theorem memLp_affine (a : Plane) (hr : r ≠ 0) {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} (hf : MemLp f 2 (volume.restrict V)) :
    MemLp (fun y => f (a + r • y)) 2 (volume.restrict (affine a hr ⁻¹' V)) := by
  refine ((affine a hr).measurableEmbedding.memLp_map_measure_iff (g := f)).1 ?_
  rw [map_affine_restrict]
  exact hf.smul_measure ENNReal.ofReal_ne_top

private theorem tendsto_eLpNorm_affine (a : Plane) (hr : r ≠ 0) {E : Type*}
    [NormedAddCommGroup E] {f : ℕ → Plane → E}
    (hf : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun y => f n (a + r • y)) 2
      (volume.restrict (affine a hr ⁻¹' V))) atTop (𝓝 0) := by
  set C : ℝ≥0∞ := ENNReal.ofReal (r ^ 2)⁻¹ with hC
  have hC0 : C ≠ 0 := by
    rw [hC, Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h : ∀ n, eLpNorm (fun y => f n (a + r • y)) 2 (volume.restrict (affine a hr ⁻¹' V)) =
      C ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (f n) 2 (volume.restrict V) := by
    intro n
    have h1 := (affine a hr).measurableEmbedding.eLpNorm_map_measure (g := f n) (p := 2)
      (μ := volume.restrict (affine a hr ⁻¹' V))
    rw [map_affine_restrict, eLpNorm_smul_measure_of_ne_zero hC0] at h1
    exact h1.symm
  simp only [h]
  have hfin : C ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have h2 := ENNReal.Tendsto.const_mul (a := C ^ (1 / (2 : ℝ≥0∞)).toReal) hf (Or.inr hfin)
  rwa [mul_zero] at h2

private theorem fderiv_comp_affine {φ : Plane → ℝ} (hφ : Differentiable ℝ φ) (a : Plane) (s : ℝ)
    (y : Plane) : fderiv ℝ (fun x => φ (a + s • x)) y = s • fderiv ℝ φ (a + s • y) := by
  have h1 : HasFDerivAt (fun x : Plane => a + s • x) (s • ContinuousLinearMap.id ℝ Plane) y :=
    ((hasFDerivAt_id y).const_smul s).const_add a
  have h2 := (hφ (a + s • y)).hasFDerivAt.comp y h1
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h2
  exact h2.fderiv

private theorem gradient_comp_affine {φ : Plane → ℝ} (hφ : Differentiable ℝ φ) (a : Plane)
    (s : ℝ) (y : Plane) : ∇ (fun x => φ (a + s • x)) y = s • ∇ φ (a + s • y) := by
  unfold gradient
  rw [fderiv_comp_affine hφ, map_smul]

private theorem isTest_comp_affine {φ : Plane → ℝ} (hφ : IsTest V φ) (a : Plane) (hr : r ≠ 0) :
    IsTest (affine a hr ⁻¹' V) (fun y => φ (a + r • y)) where
  contDiff := hφ.contDiff.comp (contDiff_const.add (contDiff_id.const_smul r))
  compact := hφ.compact.comp_homeomorph (affine a hr)
  support := by
    have h : tsupport (fun y => φ (a + r • y)) = affine a hr ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ (affine a hr)
    rw [h]
    exact preimage_mono hφ.support

/-- The inverse of `y ↦ a + r y`. -/
private theorem affine_inv (a : Plane) (hr : r ≠ 0) (y : Plane) :
    -(r⁻¹ • a) + r⁻¹ • (a + r • y) = y := by
  rw [smul_add, inv_smul_smul₀ hr, neg_add_cancel_left]

private theorem isTest_comp_affine_inv {φ : Plane → ℝ} {a : Plane} {hr : r ≠ 0}
    (hφ : IsTest (affine a hr ⁻¹' V) φ) :
    IsTest V (fun x => φ (-(r⁻¹ • a) + r⁻¹ • x)) := by
  have h := isTest_comp_affine hφ (-(r⁻¹ • a)) (inv_ne_zero hr)
  have hset : affine (-(r⁻¹ • a)) (inv_ne_zero hr) ⁻¹' (affine a hr ⁻¹' V) = V := by
    ext x
    simp only [mem_preimage, affine_apply]
    rw [smul_add, smul_neg, smul_inv_smul₀ hr, smul_inv_smul₀ hr, add_neg_cancel_left]
  rwa [hset] at h

/-- `H¹₀` under `y ↦ a + r y`, times a constant. -/
private theorem isH10_comp_affine {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 V u p)
    (a : Plane) (hr : r ≠ 0) (k : ℝ) :
    IsH10 (affine a hr ⁻¹' V) (fun y => k * u (a + r • y)) (fun y => (k * r) • p (a + r • y)) where
  memLp := (memLp_affine a hr h.memLp).const_mul k
  gradMemLp := (memLp_affine a hr h.gradMemLp).const_smul (k * r)
  weakGrad φ hφ i := by
    set ζ : Plane → ℝ := fun x => φ (-(r⁻¹ • a) + r⁻¹ • x) with hζ
    have hζt : IsTest V ζ := isTest_comp_affine_inv hφ
    have h1 := h.weakGrad ζ hζt i
    have hd : Differentiable ℝ φ := hφ.contDiff.differentiable (by simp)
    have h2 : ∀ y, fderiv ℝ ζ (a + r • y) (EuclideanSpace.single i 1) =
        r⁻¹ * fderiv ℝ φ y (EuclideanSpace.single i 1) := by
      intro y
      rw [hζ, fderiv_comp_affine hd, affine_inv a hr]
      rfl
    have h3 : ∀ y, ζ (a + r • y) = φ y := fun y => by rw [hζ]; simp only [affine_inv a hr]
    rw [setIntegral_affine a hr V, setIntegral_affine a hr V (fun x => p x i * ζ x)] at h1
    simp only [h2, h3, mul_left_comm _ r⁻¹, integral_const_mul] at h1
    have h4 : ∫ y in affine a hr ⁻¹' V, u (a + r • y) * fderiv ℝ φ y (EuclideanSpace.single i 1) =
        -(r * ∫ y in affine a hr ⁻¹' V, p (a + r • y) i * φ y) := by
      have h6 : ∀ t : ℝ, r⁻¹ * (r ^ 2 * t) = r * t := fun t => by field_simp
      rw [h6] at h1
      refine mul_left_cancel₀ hr ?_
      rw [h1]
      ring
    calc ∫ y in affine a hr ⁻¹' V, k * u (a + r • y) * fderiv ℝ φ y (EuclideanSpace.single i 1)
        = k * ∫ y in affine a hr ⁻¹' V,
            u (a + r • y) * fderiv ℝ φ y (EuclideanSpace.single i 1) := by
          rw [← integral_const_mul]
          simp only [mul_assoc]
      _ = -∫ y in affine a hr ⁻¹' V, ((k * r) • p (a + r • y)) i * φ y := by
          rw [h4, mul_neg, ← mul_assoc, ← integral_const_mul]
          simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  approx := by
    obtain ⟨φ, hφ, h1, h2⟩ := h.approx
    refine ⟨fun n y => k * φ n (a + r • y), fun n => ?_, ?_, ?_⟩
    · have ht := isTest_comp_affine (hφ n) a hr
      exact ⟨contDiff_const.mul ht.contDiff, ht.compact.mul_left,
        (tsupport_mul_subset_right (f := fun _ => k)).trans ht.support⟩
    · have h3 := tendsto_eLpNorm_affine a hr (f := fun n x => k * (φ n x - u x)) (V := V) (by
        have h4 := ENNReal.Tendsto.const_mul (a := ‖k‖ₑ) h1 (Or.inr enorm_ne_top)
        rw [mul_zero] at h4
        exact h4.congr fun n => (eLpNorm_const_smul k (fun x => φ n x - u x) 2 _).symm)
      simpa only [mul_sub] using h3
    · have h3 := tendsto_eLpNorm_affine a hr (f := fun n x => (k * r) • (∇ (φ n) x - p x))
        (V := V) (by
          have h4 := ENNReal.Tendsto.const_mul (a := ‖k * r‖ₑ) h2 (Or.inr enorm_ne_top)
          rw [mul_zero] at h4
          exact h4.congr fun n => (eLpNorm_const_smul (k * r) (fun x => ∇ (φ n) x - p x) 2 _).symm)
      refine h3.congr fun n => ?_
      congr 1
      funext y
      have hd : Differentiable ℝ (φ n) := (hφ n).contDiff.differentiable (by simp)
      have hg : ∇ (fun y => k * φ n (a + r • y)) y = (k * r) • ∇ (φ n) (a + r • y) := by
        have hd' : Differentiable ℝ fun x => φ n (a + r • x) :=
          hd.comp ((differentiable_id.const_smul r).const_add a)
        have h5 : ∇ (fun y => k * φ n (a + r • y)) y =
            k • ∇ (fun x => φ n (a + r • x)) y := by
          unfold gradient
          rw [fderiv_const_mul (hd' y), map_smul]
        rw [h5, gradient_comp_affine hd, smul_smul]
      rw [hg, smul_sub]

/-- `⟨J p, ∇φ⟩` in coordinates. -/
private theorem inner_rot_gradient (q : Plane) (φ : Plane → ℝ) (x : Plane) :
    ⟪rot q, ∇ φ x⟫ = q 0 * fderiv ℝ φ x (EuclideanSpace.single 1 1) -
      q 1 * fderiv ℝ φ x (EuclideanSpace.single 0 1) := by
  have h : ∀ i : Fin 2, (∇ φ x) i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    intro i
    have h1 : ⟪∇ φ x, EuclideanSpace.single i (1 : ℝ)⟫ =
        fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      unfold gradient
      exact InnerProductSpace.toDual_symm_apply
    rw [← h1, EuclideanSpace.inner_single_right]
    simp
  rw [PiLp.inner_apply, Fin.sum_univ_two, h, h]
  simp [rot]
  ring

private theorem isTest_fderiv {φ : Plane → ℝ} (hφ : IsTest V φ) (v : Plane) :
    IsTest V (fun x => fderiv ℝ φ x v) where
  contDiff := (hφ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  compact := hφ.compact.fderiv_apply ℝ v
  support := (tsupport_fderiv_apply_subset ℝ v).trans hφ.support

private theorem memLp_test {φ : Plane → ℝ} (hφ : IsTest V φ) :
    MemLp φ 2 (volume.restrict V) :=
  (hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.compact).restrict V

/-- The antisymmetric part with a constant stream vanishes: `∫⟨J∇u, ∇φ⟩ = 0`. -/
private theorem integral_inner_rot_eq_zero {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1 V u p)
    {φ : Plane → ℝ} (hφ : IsTest V φ) : ∫ x in V, ⟪rot (p x), ∇ φ x⟫ = 0 := by
  set e : Fin 2 → Plane := fun i => EuclideanSpace.single i 1 with he
  have hp : ∀ i : Fin 2, MemLp (fun x => p x i) 2 (volume.restrict V) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' h.gradMemLp
  have hint : ∀ i j : Fin 2, Integrable (fun x => p x i * fderiv ℝ φ x (e j))
      (volume.restrict V) := fun i j => (hp i).integrable_mul (memLp_test (isTest_fderiv hφ (e j)))
  have hsym : ∀ x, fderiv ℝ (fun y => fderiv ℝ φ y (e 1)) x (e 0) =
      fderiv ℝ (fun y => fderiv ℝ φ y (e 0)) x (e 1) := by
    intro x
    have h2 : ContDiffAt ℝ 2 φ x :=
      (hφ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h3 : ∀ v w : Plane, fderiv ℝ (fun y => fderiv ℝ φ y v) x w =
        fderiv ℝ (fderiv ℝ φ) x w v := by
      intro v w
      rw [fderiv_clm_apply hd (differentiableAt_const v)]
      simp
    rw [h3, h3]
    exact h2.isSymmSndFDerivAt (by simp) (e 0) (e 1)
  have h01 := h.weakGrad _ (isTest_fderiv hφ (e 1)) 0
  have h10 := h.weakGrad _ (isTest_fderiv hφ (e 0)) 1
  simp only at h01 h10
  change ∫ x in V, u x * fderiv ℝ (fun y => fderiv ℝ φ y (e 1)) x (e 0) = _ at h01
  change ∫ x in V, u x * fderiv ℝ (fun y => fderiv ℝ φ y (e 0)) x (e 1) = _ at h10
  simp only [hsym] at h01
  have heq := neg_inj.1 (h01.symm.trans h10)
  simp only [inner_rot_gradient]
  rw [integral_sub (hint 0 1) (hint 1 0), sub_eq_zero]
  exact heq

private theorem integrable_inner_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Plane} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)

private theorem integrable_flux {ν : ℝ} {ψ : Plane → ℝ} (hψ : Continuous ψ) {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict V)) {φ : Plane → ℝ} (hφ : IsTest V φ) :
    Integrable (fun x => ⟪flux ν ψ p x, ∇ φ x⟫) (volume.restrict V) ∧
      Integrable (fun x => ⟪rot (p x), ∇ φ x⟫) (volume.restrict V) := by
  have hpi : ∀ i : Fin 2, MemLp (fun x => p x i) 2 (volume.restrict V) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hp
  have hrot : MemLp (fun x => rot (p x)) 2 (volume.restrict V) := by
    refine MemLp.of_eval_piLp fun i => ?_
    fin_cases i
    · exact (hpi 1).neg
    · exact hpi 0
  have hg : Continuous (∇ φ) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (hφ.contDiff.continuous_fderiv (by simp))
  have hgc : HasCompactSupport (∇ φ) := by
    have h := hφ.compact.fderiv ℝ
    exact h.comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm) (map_zero _)
  have hgL : MemLp (∇ φ) 2 (volume.restrict V) :=
    (hg.memLp_of_hasCompactSupport hgc).restrict V
  have hψg : MemLp (fun x => ψ x • ∇ φ x) 2 (volume.restrict V) :=
    ((hψ.smul hg).memLp_of_hasCompactSupport hgc.smul_left).restrict V
  have h1 : Integrable (fun x => ⟪rot (p x), ∇ φ x⟫) (volume.restrict V) :=
    integrable_inner_of_memLp hrot hgL
  refine ⟨?_, h1⟩
  have h2 : Integrable (fun x => ⟪p x, ∇ φ x⟫) (volume.restrict V) :=
    integrable_inner_of_memLp hp hgL
  have h3 : Integrable (fun x => ⟪rot (p x), ψ x • ∇ φ x⟫) (volume.restrict V) :=
    integrable_inner_of_memLp hrot hψg
  refine ((h2.const_mul ν).add h3).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, flux, inner_add_left, real_inner_smul_left, real_inner_smul_right]

/-- **Covariance of the Dirichlet problem.** If `v` solves `μv - ∇·((νI + ψJ)∇v) = g` in `V`, then
`c⁻¹ v(a + r ·)` solves the problem in the preimage of `V`, with diffusivity `cν/r²`, stream
`cψ(a + r ·)/r² - b`, spectral parameter `cμ` and right side `g(a + r ·)`. -/
theorem isDirichletSolution_affine {ν : ℝ} {ψ : Plane → ℝ} (hψ : Continuous ψ) {μ : ℝ}
    {g v : Plane → ℝ} (h : IsDirichletSolution ν ψ V μ g v) (a : Plane) {r : ℝ} (hr : r ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    IsDirichletSolution (c / r ^ 2 * ν) (fun y => c / r ^ 2 * ψ (a + r • y) - b)
      ((fun y => a + r • y) ⁻¹' V) (c * μ) (fun y => g (a + r • y))
      (fun y => c⁻¹ * v (a + r • y)) := by
  obtain ⟨p, hH, heq⟩ := h
  have hH' := isH10_comp_affine hH a hr c⁻¹
  refine ⟨fun y => (c⁻¹ * r) • p (a + r • y), hH', fun φ hφ => ?_⟩
  change IsTest (affine a hr ⁻¹' V) φ at hφ
  change c * μ * (∫ y in affine a hr ⁻¹' V, c⁻¹ * v (a + r • y) * φ y) +
      (∫ y in affine a hr ⁻¹' V, ⟪flux (c / r ^ 2 * ν) (fun y => c / r ^ 2 * ψ (a + r • y) - b)
        (fun y => (c⁻¹ * r) • p (a + r • y)) y, ∇ φ y⟫) =
      ∫ y in affine a hr ⁻¹' V, g (a + r • y) * φ y
  set ζ : Plane → ℝ := fun x => φ (-(r⁻¹ • a) + r⁻¹ • x) with hζ
  have hζt : IsTest V ζ := isTest_comp_affine_inv hφ
  have h1 := heq ζ hζt
  have hd : Differentiable ℝ φ := hφ.contDiff.differentiable (by simp)
  have h2 : ∀ y, ∇ ζ (a + r • y) = r⁻¹ • ∇ φ y := by
    intro y
    rw [hζ, gradient_comp_affine hd, affine_inv a hr]
  have h3 : ∀ y, ζ (a + r • y) = φ y := fun y => by rw [hζ]; simp only [affine_inv a hr]
  rw [setIntegral_affine a hr V (fun x => v x * ζ x),
    setIntegral_affine a hr V (fun x => ⟪flux ν ψ p x, ∇ ζ x⟫),
    setIntegral_affine a hr V (fun x => g x * ζ x)] at h1
  simp only [h2, h3, real_inner_smul_right, integral_const_mul] at h1
  have hflux : ∀ y, flux ν ψ p (a + r • y) =
      flux ν (fun y => ψ (a + r • y)) (fun y => p (a + r • y)) y := fun _ => rfl
  simp only [hflux] at h1
  have hψa : Continuous fun y => ψ (a + r • y) := by fun_prop
  have hint := integrable_flux (ν := ν) hψa (memLp_affine a hr hH.gradMemLp) hφ
  have h4 : ∀ y, ⟪flux (c / r ^ 2 * ν) (fun y => c / r ^ 2 * ψ (a + r • y) - b)
      (fun y => (c⁻¹ * r) • p (a + r • y)) y, ∇ φ y⟫ =
      r⁻¹ * ⟪flux ν (fun y => ψ (a + r • y)) (fun y => p (a + r • y)) y, ∇ φ y⟫ -
        b * ⟪rot ((c⁻¹ * r) • p (a + r • y)), ∇ φ y⟫ := by
    intro y
    have hrot : ∀ (t : ℝ) (q : Plane), rot (t • q) = t • rot q := by
      intro t q
      ext i
      fin_cases i <;> simp [rot]
    simp only [flux, hrot, inner_add_left, real_inner_smul_left]
    field_simp
    ring
  have h5 := integral_inner_rot_eq_zero hH'.toIsH1 hφ
  have h6 := (integrable_flux (ν := ν) hψa hH'.gradMemLp hφ).2
  simp only [h4]
  rw [integral_sub (hint.1.const_mul _) (h6.const_mul b), integral_const_mul,
    integral_const_mul, h5, mul_zero, sub_zero]
  simp only [mul_assoc, integral_const_mul]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  refine mul_left_cancel₀ hr2 ?_
  rw [← h1]
  field_simp

end PlanarASD.Process
