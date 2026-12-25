module

public import PlanarASD.Proofs.PDE.Spaces.Local
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Products of `H¹` and `H¹₀` functions with smooth functions, smooth cut-offs, and the zero
extension of a compactly supported `H¹` function (used for
`H1Cutoff.Stmt` and in the proofs of Lemmas 12.3 and 13.4). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal Manifold ContDiff

namespace PlanarASD

open Spaces

namespace Spaces

/-- A compact subset of an open set has a test function on the open set equal to `1` near it. -/
theorem exists_isTest_one_nhds {K U : Set Plane} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ θ : Plane → ℝ, IsTest U θ ∧ ∀ x ∈ K, θ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, Plane)) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hs : Function.support f ⊆ L := fun x hx => by
    by_contra h
    exact hx (hf0 x h)
  refine ⟨f, ⟨f.contMDiff.contDiff, HasCompactSupport.of_support_subset_isCompact hL hs,
    (closure_minimal hs hL.isClosed).trans hLU⟩, fun x hx => ?_⟩
  exact hf1.filter_mono (nhds_le_nhdsSet hx)

/-- If `‖f n‖ ≤ c ‖g n‖` and `g n → 0` in `L²`, then `f n → 0` in `L²`. -/
theorem tendsto_eLpNorm_of_norm_le {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure α} {f : ℕ → α → E} {g : ℕ → α → F} (c : ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (h : ∀ n x, ‖f n x‖ ≤ c * ‖g n x‖)
    (hg : Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have h' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) hg (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
    fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf n) (Eventually.of_forall (h n)) 2

/-- The product of an `L²` function and a test function is in `L²`. -/
theorem memLp_test_mul {U : Set Plane} {θ : Plane → ℝ} (hθ : IsTest U θ) {κ : Measure Plane}
    [IsFiniteMeasureOnCompacts κ] {u : Plane → ℝ} (hu : MemLp u 2 κ) :
    MemLp (fun x => θ x * u x) 2 κ :=
  (hθ.memLp ∞ κ).fun_mul (r := 2) hu

/-- The product rule gradient is in `L²`. -/
theorem memLp_grad_test_mul {U : Set Plane} {θ : Plane → ℝ} (hθ : IsTest U θ) {κ : Measure Plane}
    [IsFiniteMeasureOnCompacts κ] {u : Plane → ℝ} {p : Plane → Plane} (hu : MemLp u 2 κ)
    (hp : MemLp p 2 κ) : MemLp (fun x => θ x • p x + u x • ∇ θ x) 2 κ := by
  have a : MemLp (fun x => θ x • p x) 2 κ := (hθ.memLp ∞ κ).smul (r := 2) hp
  have b : MemLp (fun x => u x • ∇ θ x) 2 κ := hu.smul (r := 2) (hθ.memLp_gradient ∞ κ)
  exact a.add b

end Spaces

/-- The product of an `H¹` function and a smooth compactly supported function (its support need not
lie in the set). -/
theorem IsH1.mul_smooth {U : Set Plane} {u θ : Plane → ℝ} {p : Plane → Plane} (h : IsH1 U u p)
    (hθ : IsTest univ θ) :
    IsH1 U (fun x => θ x * u x) (fun x => θ x • p x + u x • ∇ θ x) where
  memLp := memLp_test_mul hθ h.memLp
  gradMemLp := memLp_grad_test_mul hθ h.memLp h.gradMemLp
  weakGrad φ hφ i := by
    have hψ : IsTest U (fun x => θ x * φ x) := hφ.smooth_mul hθ.contDiff
    set e : Plane := EuclideanSpace.single i 1 with he
    have a : Integrable (fun x => u x * (θ x * fderiv ℝ φ x e)) (volume.restrict U) :=
      h.memLp.integrable_mul (memLp_test_mul hθ (hφ.memLp_fderiv_apply e 2 _))
    have b : Integrable (fun x => u x * (φ x * fderiv ℝ θ x e)) (volume.restrict U) := by
      refine h.memLp.integrable_mul (q := 2) ?_
      exact (hθ.memLp_fderiv_apply e ∞ _).fun_mul (r := 2) (hφ.memLp 2 _) |>.ae_eq
        (Eventually.of_forall fun x => mul_comm _ _)
    have c : Integrable (fun x => p x i * (θ x * φ x)) (volume.restrict U) :=
      (memLp_apply h.gradMemLp i).integrable_mul (hψ.memLp 2 _)
    have key := h.weakGrad _ hψ i
    have hd : ∀ x, fderiv ℝ (fun y => θ y * φ y) x e =
        θ x * fderiv ℝ φ x e + φ x * fderiv ℝ θ x e := fun x => by
      rw [fderiv_fun_mul (hθ.differentiable x) (hφ.differentiable x)]
      simp
    rw [← he] at key
    simp only [hd, mul_add] at key
    rw [integral_add a b] at key
    have l : ∫ x in U, θ x * u x * fderiv ℝ φ x e = ∫ x in U, u x * (θ x * fderiv ℝ φ x e) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    have r : ∫ x in U, (θ x • p x + u x • ∇ θ x) i * φ x =
        (∫ x in U, p x i * (θ x * φ x)) + ∫ x in U, u x * (φ x * fderiv ℝ θ x e) := by
      rw [← integral_add c b]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply, ← he]
      ring
    rw [l, r]
    linarith

/-- The product of an `H¹₀(B)` function and a test function on `V` is in `H¹₀(B ∩ V)`. -/
theorem IsH10.mul_test {B V : Set Plane} {w θ : Plane → ℝ} {r : Plane → Plane} (h : IsH10 B w r)
    (hθ : IsTest V θ) :
    IsH10 (B ∩ V) (fun x => θ x * w x) (fun x => θ x • r x + w x • ∇ θ x) := by
  obtain ⟨ψ, hψ, h1, h2⟩ := h.approx
  have hle : volume.restrict (B ∩ V) ≤ volume.restrict B :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hw := h.memLp.mono_measure hle
  have hr := h.gradMemLp.mono_measure hle
  have k1 : Tendsto (fun n => eLpNorm (fun x => ψ n x - w x) 2 (volume.restrict (B ∩ V))) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ hle
  have k2 : Tendsto (fun n => eLpNorm (fun x => ∇ (ψ n) x - r x) 2 (volume.restrict (B ∩ V)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ hle
  obtain ⟨M, hM⟩ := hθ.compact.exists_bound_of_continuous hθ.continuous
  obtain ⟨M', hM'⟩ :=
    hθ.hasCompactSupport_gradient.exists_bound_of_continuous hθ.continuous_gradient
  refine IsH10.of_tendsto_test (φ := fun n x => θ x * ψ n x) (fun n => (hψ n).mul_inter hθ)
    (memLp_test_mul hθ hw) (memLp_grad_test_mul hθ hw hr) ?_ ?_
  · refine tendsto_eLpNorm_of_norm_le M (fun n => ?_) (fun n x => ?_) k1
    · exact ((memLp_test_mul hθ (((hψ n).memLp 2 (volume.restrict (B ∩ V))))).sub
        (memLp_test_mul hθ hw)).aestronglyMeasurable
    · rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  · have a : Tendsto (fun n => eLpNorm (fun x => θ x • (∇ (ψ n) x - r x)) 2
        (volume.restrict (B ∩ V))) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_norm_le M (fun n => ?_) (fun n x => ?_) k2
      · exact hθ.continuous.aestronglyMeasurable.smul
          ((((hψ n).memLp_gradient 2 _).sub hr).aestronglyMeasurable)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
    have b : Tendsto (fun n => eLpNorm (fun x => (ψ n x - w x) • ∇ θ x) 2
        (volume.restrict (B ∩ V))) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_norm_le M' (fun n => ?_) (fun n x => ?_) k1
      · exact ((((hψ n).memLp 2 _).sub hw).aestronglyMeasurable).smul
          hθ.continuous_gradient.aestronglyMeasurable
      · rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM' x) (norm_nonneg _)
    refine (tendsto_eLpNorm_add one_le_two a b).congr fun n => ?_
    congr 1
    funext x
    have : ∇ (fun y => θ y * ψ n y) x = θ x • ∇ (ψ n) x + ψ n x • ∇ θ x :=
      gradient_mul (hθ.differentiable x) ((hψ n).differentiable x)
    simp only [Pi.add_apply, this, smul_sub, sub_smul]
    abel

/-- An `H¹` function that vanishes, with its gradient, outside a compact subset of the open set
`U` extends by zero to an `H¹` function on every set. -/
theorem IsH1.indicator_of_compact {U K : Set Plane} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {w : Plane → ℝ} {r : Plane → Plane} (h : IsH1 U w r)
    (hw : ∀ x ∉ K, w x = 0) (hr : ∀ x ∉ K, r x = 0) (V : Set Plane) :
    IsH1 V (U.indicator w) (U.indicator r) where
  memLp := ((memLp_indicator_iff_restrict hU.measurableSet).2 h.memLp).restrict V
  gradMemLp := ((memLp_indicator_iff_restrict hU.measurableSet).2 h.gradMemLp).restrict V
  weakGrad φ hφ i := by
    obtain ⟨θ, hθ, hθ1⟩ := exists_isTest_one_nhds hK hU hKU
    have hψ : IsTest U (fun x => θ x * φ x) := hθ.smooth_mul' hφ.contDiff
    have key := h.weakGrad _ hψ i
    have hψ1 : ∀ x ∈ K, (fun y => θ y * φ y) =ᶠ[𝓝 x] φ := fun x hx => by
      filter_upwards [hθ1 x hx] with y hy
      rw [hy, one_mul]
    have reduce : ∀ f g : Plane → ℝ, (∀ x ∉ V, f x = 0) → (∀ x, f x = U.indicator g x) →
        ∫ x in V, f x = ∫ x in U, g x := fun f g hf hfg => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf, funext hfg,
        integral_indicator hU.measurableSet]
    have l : ∫ x in V, U.indicator w x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        ∫ x in U, w x * fderiv ℝ (fun y => θ y * φ y) x (EuclideanSpace.single i 1) := by
      refine reduce _ _ (fun x hx => ?_) fun x => ?_
      · rw [hφ.fderiv_eq_zero_of_notMem hx]; simp
      · by_cases hxU : x ∈ U
        · rw [indicator_of_mem hxU, indicator_of_mem hxU]
          by_cases hxK : x ∈ K
          · rw [(hψ1 x hxK).fderiv_eq]
          · rw [hw x hxK, zero_mul, zero_mul]
        · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, zero_mul]
    have m : ∫ x in V, U.indicator r x i * φ x = ∫ x in U, r x i * (θ x * φ x) := by
      refine reduce _ _ (fun x hx => ?_) fun x => ?_
      · rw [hφ.eq_zero_of_notMem hx, mul_zero]
      · by_cases hxU : x ∈ U
        · rw [indicator_of_mem hxU, indicator_of_mem hxU]
          by_cases hxK : x ∈ K
          · rw [show θ x = 1 from (hθ1 x hxK).self_of_nhds, one_mul]
          · rw [hr x hxK]; simp
        · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]; simp
    rw [l, m, key]

end PlanarASD
