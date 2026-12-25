module

public import PlanarASD.Defs.Sobolev
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Test functions and open squares: the elementary facts used for `H¹` and `H¹₀`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarASD

namespace Spaces

/-- An open square is open. -/
theorem isOpen_openSquare (z : Plane) (l : ℝ) : IsOpen (openSquare z l) := by
  have : openSquare z l = ⋂ i : Fin 2, {x | |x i - z i| < l / 2} := by
    ext; simp [openSquare]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- A bounded set of the plane lies in a square centred at the origin. -/
theorem exists_subset_openSquare {K : Set Plane} (hK : Bornology.IsBounded K) :
    ∃ R : ℝ, 0 < R ∧ K ⊆ openSquare 0 R := by
  obtain ⟨C, hC, h⟩ := hK.exists_pos_norm_le
  refine ⟨2 * C + 1, by linarith, fun x hx i => ?_⟩
  have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  have h2 := h x hx
  rw [Real.norm_eq_abs] at h1
  simp only [PiLp.zero_apply, sub_zero]
  linarith

/-- An open square is bounded. -/
theorem isBounded_openSquare (z : Plane) (l : ℝ) : Bornology.IsBounded (openSquare z l) := by
  refine (Metric.isBounded_closedBall (x := z) (r := |l| + |l|)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sqrt_le_left (by positivity)]
  have hl := le_abs_self l
  have h : ∀ i, ‖(x - z) i‖ ^ 2 ≤ |l| ^ 2 := fun i => by
    have h0 := hx i
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (x i - z i)]) 2
  nlinarith [h 0, h 1, abs_nonneg l]

/-- A square of positive side has positive volume. -/
theorem volume_openSquare_ne_zero (z : Plane) {l : ℝ} (hl : 0 < l) :
    volume (openSquare z l) ≠ 0 :=
  ((isOpen_openSquare z l).measure_pos _ ⟨z, fun i => by simpa using hl⟩).ne'

/-- A square has finite volume. -/
theorem volume_openSquare_ne_top (z : Plane) (l : ℝ) : volume (openSquare z l) ≠ ⊤ :=
  (isBounded_openSquare z l).measure_lt_top.ne

/-- The volume measure of a square is finite. -/
theorem isFiniteMeasure_openSquare (z : Plane) (l : ℝ) :
    IsFiniteMeasure (volume.restrict (openSquare z l)) :=
  ⟨by simpa using (isBounded_openSquare z l).measure_lt_top⟩

/-- A component of an `Lᵖ` field is in `Lᵖ`. -/
theorem memLp_apply {κ : Measure Plane} {q : ENNReal} {p : Plane → Plane} (hp : MemLp p q κ)
    (i : Fin 2) : MemLp (fun x => p x i) q κ :=
  hp.of_le ((by fun_prop : Continuous fun y : Plane => y i).comp_aestronglyMeasurable
    hp.aestronglyMeasurable) (Eventually.of_forall fun x => PiLp.norm_apply_le (p x) i)

/-- The norm of a component is at most the norm of the field. -/
theorem eLpNorm_apply_le {κ : Measure Plane} {q : ENNReal} {p : Plane → Plane}
    (hp : AEStronglyMeasurable p κ) (i : Fin 2) :
    eLpNorm (fun x => p x i) q κ ≤ eLpNorm p q κ :=
  eLpNorm_mono ((by fun_prop : Continuous fun y : Plane => y i).comp_aestronglyMeasurable hp)
    fun x => PiLp.norm_apply_le (p x) i

/-- A component of the gradient is a partial derivative. -/
theorem gradient_apply (φ : Plane → ℝ) (x : Plane) (i : Fin 2) :
    ∇ φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have h : ⟪∇ φ x, EuclideanSpace.single i (1 : ℝ)⟫ =
      fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [EuclideanSpace.inner_single_right] at h
  simpa using h

/-- The product rule for the gradient. -/
theorem gradient_mul {f g : Plane → ℝ} {x : Plane} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y => f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply]
  rw [fderiv_fun_mul hf hg]
  simp

end Spaces

namespace IsTest

variable {U V : Set Plane} {φ : Plane → ℝ}

theorem continuous (hφ : IsTest U φ) : Continuous φ := hφ.contDiff.continuous

theorem differentiable (hφ : IsTest U φ) : Differentiable ℝ φ :=
  hφ.contDiff.differentiable (by simp)

theorem continuous_fderiv_apply (hφ : IsTest U φ) (v : Plane) :
    Continuous fun x => fderiv ℝ φ x v :=
  (hφ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_fderiv_apply (hφ : IsTest U φ) (v : Plane) :
    HasCompactSupport fun x => fderiv ℝ φ x v :=
  hφ.compact.fderiv_apply (𝕜 := ℝ) v

theorem continuous_gradient (hφ : IsTest U φ) : Continuous (∇ φ) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hφ.contDiff.continuous_fderiv (by simp))

theorem hasCompactSupport_gradient (hφ : IsTest U φ) : HasCompactSupport (∇ φ) :=
  (hφ.compact.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm) (map_zero _)

theorem eq_zero_of_notMem (hφ : IsTest U φ) {x : Plane} (hx : x ∉ U) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hφ.support h)

theorem fderiv_eq_zero_of_notMem (hφ : IsTest U φ) {x : Plane} (hx : x ∉ U) :
    fderiv ℝ φ x = 0 :=
  fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hφ.support h)

theorem gradient_eq_zero_of_notMem (hφ : IsTest U φ) {x : Plane} (hx : x ∉ U) : ∇ φ x = 0 := by
  rw [gradient, hφ.fderiv_eq_zero_of_notMem hx, map_zero]

/-- The integral of a partial derivative of a test function is zero. -/
theorem integral_fderiv_apply (hφ : IsTest U φ) (v : Plane) : ∫ x, fderiv ℝ φ x v = 0 := by
  have hi : Integrable (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv_apply v).integrable_of_hasCompactSupport
      (hφ.hasCompactSupport_fderiv_apply v)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := fun _ : Plane => (1 : ℝ)) (g := φ) (v := v) (by simp) (by simpa using hi)
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hφ.compact)
    (fun x _ => by fun_prop) (fun x _ => hφ.differentiable x)
  simpa using this

theorem memLp (hφ : IsTest U φ) (q : ENNReal) (κ : Measure Plane)
    [IsFiniteMeasureOnCompacts κ] : MemLp φ q κ :=
  hφ.continuous.memLp_of_hasCompactSupport hφ.compact

theorem memLp_fderiv_apply (hφ : IsTest U φ) (v : Plane) (q : ENNReal) (κ : Measure Plane)
    [IsFiniteMeasureOnCompacts κ] : MemLp (fun x => fderiv ℝ φ x v) q κ :=
  (hφ.continuous_fderiv_apply v).memLp_of_hasCompactSupport (hφ.hasCompactSupport_fderiv_apply v)

theorem memLp_gradient (hφ : IsTest U φ) (q : ENNReal) (κ : Measure Plane)
    [IsFiniteMeasureOnCompacts κ] : MemLp (∇ φ) q κ :=
  hφ.continuous_gradient.memLp_of_hasCompactSupport hφ.hasCompactSupport_gradient

theorem mono (hφ : IsTest U φ) (h : U ⊆ V) : IsTest V φ :=
  ⟨hφ.contDiff, hφ.compact, hφ.support.trans h⟩

theorem zero : IsTest U 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

theorem add {ψ : Plane → ℝ} (hφ : IsTest U φ) (hψ : IsTest U ψ) : IsTest U (φ + ψ) :=
  ⟨hφ.contDiff.add hψ.contDiff, hφ.compact.add hψ.compact,
    (tsupport_add φ ψ).trans (union_subset hφ.support hψ.support)⟩

theorem const_mul (hφ : IsTest U φ) (c : ℝ) : IsTest U (fun x => c * φ x) :=
  ⟨contDiff_const.mul hφ.contDiff, hφ.compact.mul_left,
    (tsupport_mul_subset_right (f := fun _ => c) (g := φ)).trans hφ.support⟩

/-- A smooth function times a test function is a test function. -/
theorem smooth_mul {θ : Plane → ℝ} (hφ : IsTest U φ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    IsTest U (fun x => θ x * φ x) :=
  ⟨hθ.mul hφ.contDiff, hφ.compact.mul_left, (tsupport_mul_subset_right (f := θ) (g := φ)).trans
    hφ.support⟩

/-- A test function times a smooth function on the right. -/
theorem smooth_mul' {θ : Plane → ℝ} (hφ : IsTest U φ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    IsTest U (fun x => φ x * θ x) :=
  ⟨hφ.contDiff.mul hθ, hφ.compact.mul_right, (tsupport_mul_subset_left (f := φ) (g := θ)).trans
    hφ.support⟩

/-- A test function on `U` times a test function on `V` is a test function on `U ∩ V`. -/
theorem mul_inter {θ : Plane → ℝ} (hφ : IsTest U φ) (hθ : IsTest V θ) :
    IsTest (U ∩ V) (fun x => θ x * φ x) :=
  ⟨hθ.contDiff.mul hφ.contDiff, hφ.compact.mul_left, subset_inter
    ((tsupport_mul_subset_right (f := θ) (g := φ)).trans hφ.support)
    ((tsupport_mul_subset_left (f := θ) (g := φ)).trans hθ.support)⟩

end IsTest

end PlanarASD
