module

public import PlanarASD.Defs.Sobolev
public import PlanarASD.Proofs.PDE.Resolvent.L2Limits
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Test functions and `H¹₀(U)`: elementary properties

Tool for the Dirichlet problem (§12.1): gradients of test functions, `H¹₀` is a linear space, it
contains the test functions, it is closed under limits in `L² × L²`, and products with test
functions. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Resolvent

/-! ## Gradients -/

theorem gradient_apply (φ : Plane → ℝ) (x : Plane) (i : Fin 2) :
    (∇ φ x) i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have h : ⟪∇ φ x, EuclideanSpace.single i (1 : ℝ)⟫ = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, real_inner_comm, EuclideanSpace.inner_single_left]
  simp

theorem norm_gradient (φ : Plane → ℝ) (x : Plane) : ‖∇ φ x‖ = ‖fderiv ℝ φ x‖ := by
  simp [gradient]

theorem inner_plane (a b : Plane) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem continuous_gradient {φ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (∇ φ) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (h.continuous_fderiv (by simp))

theorem hasGradientAt_of_contDiff {φ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Plane) :
    HasGradientAt φ (∇ φ x) x :=
  (h.differentiable (by simp) x).hasGradientAt

/-- The gradient of a product. -/
theorem gradient_mul {φ χ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (x : Plane) : ∇ (fun y => χ y * φ y) x = χ x • ∇ φ x + φ x • ∇ χ x := by
  ext i
  rw [gradient_apply, fderiv_fun_mul (hχ.differentiable (by simp) x)
    (hφ.differentiable (by simp) x)]
  simp [gradient_apply]

/-- The gradient of a composition. -/
theorem gradient_comp {φ : Plane → ℝ} {G : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (x : Plane) :
    ∇ (fun y => G (φ y)) x = deriv G (φ x) • ∇ φ x := by
  have h1 := ((hG.differentiable (by simp) (φ x)).hasDerivAt.comp_hasFDerivAt x
    (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
  ext i
  rw [gradient_apply]
  change fderiv ℝ (G ∘ φ) x _ = _
  rw [h1]
  simp [gradient_apply]

/-! ## Test functions -/

variable {U : Set Plane}

theorem isTest_zero : IsTest U (fun _ => 0) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport, Function.support_fun_zero]⟩

theorem isTest_eq_zero {φ : Plane → ℝ} (h : IsTest U φ) {x : Plane}
    (hx : x ∉ U) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hx (h.support h')

/-- The product of a smooth function and a test function. -/
theorem isTest_mul {φ χ : Plane → ℝ} (hφ : IsTest U φ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    IsTest U (fun x => χ x * φ x) :=
  ⟨hχ.mul hφ.contDiff, hφ.compact.mul_left, (tsupport_mul_subset_right).trans hφ.support⟩

theorem isTest_add {φ χ : Plane → ℝ} (hφ : IsTest U φ) (hχ : IsTest U χ) :
    IsTest U (fun x => φ x + χ x) :=
  ⟨hφ.contDiff.add hχ.contDiff, hφ.compact.add hχ.compact,
    (tsupport_add φ χ).trans (Set.union_subset hφ.support hχ.support)⟩

/-- `G ∘ φ` is a test function if `φ` is one and `G` is smooth with `G 0 = 0`. -/
theorem isTest_comp {φ : Plane → ℝ} {G : ℝ → ℝ} (hφ : IsTest U φ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (h0 : G 0 = 0) : IsTest U (fun x => G (φ x)) :=
  ⟨hG.comp hφ.contDiff, hφ.compact.comp_left h0,
    (closure_mono (Function.support_comp_subset h0 φ)).trans hφ.support⟩

/-- The partial derivatives of a test function are test functions. -/
theorem isTest_partial {φ : Plane → ℝ} (hφ : IsTest U φ) (v : Plane) :
    IsTest U (fun x => fderiv ℝ φ x v) :=
  ⟨(hφ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const,
    hφ.compact.fderiv_apply ℝ v, (tsupport_fderiv_apply_subset ℝ v).trans hφ.support⟩

theorem isTest_mono {V : Set Plane} (hUV : U ⊆ V) {φ : Plane → ℝ} (hφ : IsTest U φ) : IsTest V φ :=
  ⟨hφ.contDiff, hφ.compact, hφ.support.trans hUV⟩

theorem memLp_of_isTest {φ : Plane → ℝ} (hφ : IsTest U φ) (q : ℝ≥0∞) (μ : Measure Plane)
    [IsFiniteMeasureOnCompacts μ] : MemLp φ q μ :=
  hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.compact

theorem hasCompactSupport_gradient {φ : Plane → ℝ} (hφ : IsTest U φ) :
    HasCompactSupport (∇ φ) :=
  (hφ.compact.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm) (by simp)

theorem memLp_gradient_of_isTest {φ : Plane → ℝ} (hφ : IsTest U φ) (q : ℝ≥0∞) (μ : Measure Plane)
    [IsFiniteMeasureOnCompacts μ] : MemLp (∇ φ) q μ :=
  (continuous_gradient hφ.contDiff).memLp_of_hasCompactSupport (hasCompactSupport_gradient hφ)

/-- An integral over `U` of a function with a test function as factor is an integral over the
plane. -/
theorem setIntegral_isTest {φ g : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, g x * φ x = ∫ x, g x * φ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [isTest_eq_zero hφ hx]

/-- Integration by parts for two test functions. -/
theorem integral_partial {φ ξ : Plane → ℝ} (hφ : IsTest U φ) (hξ : IsTest U ξ) (v : Plane) :
    ∫ x in U, φ x * fderiv ℝ ξ x v = -∫ x in U, fderiv ℝ φ x v * ξ x := by
  rw [setIntegral_isTest (isTest_partial hξ v), setIntegral_isTest hξ]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_of_memLp (memLp_of_isTest (isTest_partial hφ v) 2 _) (memLp_of_isTest hξ 2 _))
    (integrable_mul_of_memLp (memLp_of_isTest hφ 2 _) (memLp_of_isTest (isTest_partial hξ v) 2 _))
    (integrable_mul_of_memLp (memLp_of_isTest hφ 2 _) (memLp_of_isTest hξ 2 _))
    (fun x _ => hφ.contDiff.differentiable (by simp) x)
    (fun x _ => hξ.contDiff.differentiable (by simp) x)

/-! ## `H¹₀` as a closed linear space -/

/-- A limit in `L² × L²` of test functions is in `H¹₀`: the weak gradient need not be checked. -/
theorem isH10_of_approx {u : Plane → ℝ} {p : Plane → Plane} (hu : MemLp u 2 (volume.restrict U))
    (hp : MemLp p 2 (volume.restrict U)) {φ : ℕ → Plane → ℝ} (hφ : ∀ n, IsTest U (φ n))
    (h1 : Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict U)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - p x) 2 (volume.restrict U)) atTop
      (𝓝 0)) : IsH10 U u p := by
  refine ⟨⟨hu, hp, fun ξ hξ i => ?_⟩, φ, hφ, h1, h2⟩
  have hξ' : MemLp (fun x => ξ x • (EuclideanSpace.single i 1 : Plane)) 2 (volume.restrict U) :=
    (ContinuousLinearMap.toSpanSingleton ℝ _).comp_memLp' (memLp_of_isTest hξ 2 _)
  have t1 := tendsto_integral_mul (fun n => memLp_of_isTest (hφ n) 2 _) hu
    (fun _ => memLp_of_isTest (isTest_partial hξ (EuclideanSpace.single i 1)) 2 _)
    (memLp_of_isTest (isTest_partial hξ (EuclideanSpace.single i 1)) 2 _) h1 (by simp)
  have t2 := (tendsto_integral_inner_left (fun n => memLp_gradient_of_isTest (hφ n) 2 _) hp hξ'
    h2).neg
  refine tendsto_nhds_unique t1 ?_
  convert t2 using 2
  · rw [integral_partial (hφ _) hξ]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [mul_comm]
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [real_inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]

/-- A test function is in `H¹₀`. -/
theorem isH10_of_isTest {φ : Plane → ℝ} (hφ : IsTest U φ) : IsH10 U φ (∇ φ) :=
  isH10_of_approx (memLp_of_isTest hφ 2 _) (memLp_gradient_of_isTest hφ 2 _) (fun _ => hφ)
    (by simp) (by simp)

theorem isH10_zero : IsH10 U (fun _ => 0) (fun _ => 0) := by
  refine isH10_of_approx (by simp) (by simp) (fun _ => isTest_zero) (by simp) ?_
  simp [gradient_fun_const]

theorem isH10_congr {u v : Plane → ℝ} {p q : Plane → Plane} (h : IsH10 U u p)
    (hu : u =ᵐ[volume.restrict U] v) (hp : p =ᵐ[volume.restrict U] q) : IsH10 U v q := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.approx
  refine isH10_of_approx (h.memLp.ae_eq hu) (h.gradMemLp.ae_eq hp) hφ ?_ ?_
  · refine h1.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [hx]
  · refine h2.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hp] with x hx
    rw [hx]

private theorem tendsto_add_aux {E : Type*} [NormedAddCommGroup E] {μ : Measure Plane}
    {f g : ℕ → Plane → E}
    (h1 : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n x + g n x) 2 μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ => zero_le) fun n => ?_
  exact eLpNorm_add_le (by simp)

theorem isH10_add {u v : Plane → ℝ} {p q : Plane → Plane} (hu : IsH10 U u p) (hv : IsH10 U v q) :
    IsH10 U (fun x => u x + v x) (fun x => p x + q x) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hu.approx
  obtain ⟨χ, hχ, k1, k2⟩ := hv.approx
  refine isH10_of_approx (hu.memLp.add hv.memLp) (hu.gradMemLp.add hv.gradMemLp)
    (fun n => isTest_add (hφ n) (hχ n)) ?_ ?_
  · refine (tendsto_add_aux h1 k1).congr fun n => ?_
    congr 1; ext x; ring
  · refine (tendsto_add_aux h2 k2).congr fun n => ?_
    congr 1; ext x : 1
    have : ∇ (fun x => φ n x + χ n x) x = ∇ (φ n) x + ∇ (χ n) x := by
      ext i
      simp only [gradient_apply, PiLp.add_apply]
      rw [fderiv_fun_add ((hφ n).contDiff.differentiable (by simp) x)
        ((hχ n).contDiff.differentiable (by simp) x)]
      rfl
    rw [this]; abel

/-- The product of an `H¹₀` function and a smooth function that is bounded with its gradient. -/
theorem isH10_mul_smooth {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p) {χ : Plane → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {M : ℝ} (hM : ∀ x, |χ x| ≤ M) (hM' : ∀ x, ‖∇ χ x‖ ≤ M) :
    IsH10 U (fun x => χ x * u x) (fun x => χ x • p x + u x • ∇ χ x) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hu.approx
  have hc := hχ.continuous
  have hg := continuous_gradient hχ
  have bd {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : ℕ → Plane → E}
      {g : ℕ → Plane → F}
      (hm : ∀ n, AEStronglyMeasurable (f n) (volume.restrict U))
      (hfg : ∀ n x, ‖f n x‖ ≤ M * ‖g n x‖)
      (h : Tendsto (fun n => eLpNorm (g n) 2 (volume.restrict U)) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict U)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) h (by simp))
      (fun _ => zero_le) fun n => ?_
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm n) (ae_of_all _ (hfg n)) 2
  have mu := hu.memLp.aestronglyMeasurable
  have mp := hu.gradMemLp.aestronglyMeasurable
  have mφ n := (hφ n).contDiff.continuous.aestronglyMeasurable (μ := volume.restrict U)
  have mg n := (continuous_gradient (hφ n).contDiff).aestronglyMeasurable (μ := volume.restrict U)
  have hχ1 := hc.aestronglyMeasurable (μ := volume.restrict U)
  have hχ2 := hg.aestronglyMeasurable (μ := volume.restrict U)
  have le1 (a : ℝ) (x : Plane) : ‖χ x * a‖ ≤ M * ‖a‖ := by
    rw [norm_mul]; gcongr; exact hM x
  have le2 (a : Plane) (x : Plane) : ‖χ x • a‖ ≤ M * ‖a‖ := by
    rw [norm_smul]; gcongr; exact hM x
  have le3 (a : ℝ) (x : Plane) : ‖a • ∇ χ x‖ ≤ M * ‖a‖ := by
    rw [norm_smul, mul_comm]; gcongr; exact hM' x
  refine isH10_of_approx ?_ ?_ (fun n => isTest_mul (hφ n) hχ) ?_ ?_
  · exact hu.memLp.of_le_mul (hχ1.mul mu) (ae_of_all _ fun x => le1 _ x)
  · exact (hu.gradMemLp.of_le_mul (hχ1.smul mp) (ae_of_all _ fun x => le2 _ x)).add
      (hu.memLp.of_le_mul (mu.smul hχ2) (ae_of_all _ fun x => le3 _ x))
  · refine (bd (fun n => hχ1.mul ((mφ n).sub mu)) (fun n x => le1 _ x) h1).congr fun n => ?_
    congr 1; ext x; simp; ring
  · refine (tendsto_add_aux (bd (fun n => hχ1.smul ((mg n).sub mp)) (fun n x => le2 _ x) h2)
      (bd (fun n => ((mφ n).sub mu).smul hχ2) (fun n x => le3 _ x) h1)).congr fun n => ?_
    congr 1; ext x : 1
    rw [gradient_mul (hφ n).contDiff hχ]
    simp only [Pi.smul_apply', Pi.sub_apply, smul_sub, sub_smul]
    abel

theorem isH10_const_mul {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p) (c : ℝ) :
    IsH10 U (fun x => c * u x) (fun x => c • p x) := by
  have := isH10_mul_smooth hu (χ := fun _ => c) contDiff_const (M := |c|) (fun _ => le_rfl)
    (fun x => by simp [gradient_fun_const])
  simpa [gradient_fun_const] using this

theorem isH10_neg {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH10 U u p) :
    IsH10 U (fun x => -u x) (fun x => -p x) := by
  simpa using isH10_const_mul hu (-1)

theorem isH10_sub {u v : Plane → ℝ} {p q : Plane → Plane} (hu : IsH10 U u p) (hv : IsH10 U v q) :
    IsH10 U (fun x => u x - v x) (fun x => p x - q x) := by
  simpa [sub_eq_add_neg] using isH10_add hu (isH10_neg hv)

/-- A diagonal sequence: limits of limits of functions with the property `P` are limits of functions
with the property `P`. -/
theorem exists_approx_of_tendsto {μ : Measure Plane} {P : (Plane → ℝ) → Prop} {u : Plane → ℝ}
    {p : Plane → Plane} {v : ℕ → Plane → ℝ} {q : ℕ → Plane → Plane}
    (hv : ∀ n, ∃ φ : ℕ → Plane → ℝ, (∀ k, P (φ k)) ∧
      Tendsto (fun k => eLpNorm (fun x => φ k x - v n x) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => ∇ (φ k) x - q n x) 2 μ) atTop (𝓝 0))
    (h1 : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => q n x - p x) 2 μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → Plane → ℝ, (∀ k, P (φ k)) ∧
      Tendsto (fun k => eLpNorm (fun x => φ k x - u x) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => ∇ (φ k) x - p x) 2 μ) atTop (𝓝 0) := by
  have ex (n : ℕ) : ∃ φ, P φ ∧ eLpNorm (fun x => φ x - v n x) 2 μ ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧
      eLpNorm (fun x => ∇ φ x - q n x) 2 μ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    obtain ⟨φ, hφ, k1, k2⟩ := hv n
    have pos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
    obtain ⟨m, hm1, hm2⟩ := ((k1.eventually_le_const pos).and (k2.eventually_le_const pos)).exists
    exact ⟨φ m, hφ m, hm1, hm2⟩
  choose φ hφ k1 k2 using ex
  have lim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  have z1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => zero_le) k1
  have z2 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => zero_le) k2
  refine ⟨φ, hφ, ?_, ?_⟩
  · refine (tendsto_add_aux z1 h1).congr fun n => ?_
    congr 1; ext x; ring
  · refine (tendsto_add_aux z2 h2).congr fun n => ?_
    congr 1; ext x : 1; abel

/-- `H¹₀` is closed under limits in `L² × L²`. -/
theorem isH10_of_tendsto {u : Plane → ℝ} {p : Plane → Plane} {v : ℕ → Plane → ℝ}
    {q : ℕ → Plane → Plane} (hu : MemLp u 2 (volume.restrict U))
    (hp : MemLp p 2 (volume.restrict U)) (hv : ∀ n, IsH10 U (v n) (q n))
    (h1 : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 (volume.restrict U)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => q n x - p x) 2 (volume.restrict U)) atTop (𝓝 0)) :
    IsH10 U u p := by
  obtain ⟨φ, hφ, k1, k2⟩ := exists_approx_of_tendsto (fun n => (hv n).approx) h1 h2
  exact isH10_of_approx hu hp hφ k1 k2

end PlanarASD.Resolvent
