module

public import PlanarASD.Proofs.PDE.Spaces.Basic

/-! The change of variables `y ↦ z + l • y` in `H¹` and `H¹₀` (used for the change of scale in
the Poincaré inequality, and for the scaling and the shift in the proof of Lemma 5.3). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarASD

namespace Spaces

variable {z : Plane} {l : ℝ} {U : Set Plane}

/-- The open unit square is the preimage of the open square `(z, l)`. -/
theorem preimage_openSquare (z : Plane) {l : ℝ} (hl : 0 < l) :
    (fun y : Plane => z + l • y) ⁻¹' openSquare z l = openSquare 0 1 := by
  ext y
  refine forall_congr' fun i => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, PiLp.zero_apply,
    sub_zero, abs_mul, abs_of_pos hl]
  rw [show l / 2 = l * (1 / 2) by ring, mul_lt_mul_iff_right₀ hl]

theorem measurableEmbedding_affine (z : Plane) (hl : l ≠ 0) :
    MeasurableEmbedding fun y : Plane => z + l • y :=
  ((Homeomorph.smulOfNeZero l hl).trans (Homeomorph.addLeft z)).measurableEmbedding

/-- The image of Lebesgue measure on `A⁻¹ U` under `A y = z + l • y`. -/
theorem map_affine_restrict (z : Plane) (hl : l ≠ 0) (U : Set Plane) :
    Measure.map (fun y : Plane => z + l • y)
        (volume.restrict ((fun y : Plane => z + l • y) ⁻¹' U)) =
      ENNReal.ofReal (l ^ 2)⁻¹ • volume.restrict U := by
  have h : Measure.map (fun y : Plane => z + l • y) volume =
      ENNReal.ofReal (l ^ 2)⁻¹ • (volume : Measure Plane) := by
    have e : (fun y : Plane => z + l • y) = (fun x => z + x) ∘ fun y => l • y := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume hl,
      Measure.map_smul, map_add_left_eq_self, finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity)]
    fun_prop
  rw [← (measurableEmbedding_affine z hl).restrict_map, h, Measure.restrict_smul]

theorem setIntegral_affine (z : Plane) (hl : l ≠ 0) (U : Set Plane) (f : Plane → ℝ) :
    ∫ y in (fun y : Plane => z + l • y) ⁻¹' U, f (z + l • y) =
      (l ^ 2)⁻¹ * ∫ x in U, f x := by
  rw [← (measurableEmbedding_affine z hl).integral_map f, map_affine_restrict z hl,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem memLp_affine (z : Plane) (hl : l ≠ 0) {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}
    {f : Plane → E} (hf : MemLp f q (volume.restrict U)) :
    MemLp (fun y => f (z + l • y)) q
      (volume.restrict ((fun y : Plane => z + l • y) ⁻¹' U)) := by
  refine ((measurableEmbedding_affine z hl).memLp_map_measure_iff (g := f)).1 ?_
  rw [map_affine_restrict z hl]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem tendsto_eLpNorm_affine (z : Plane) (hl : l ≠ 0) {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Plane → E} (hf : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun y => f n (z + l • y)) 2
      (volume.restrict ((fun y : Plane => z + l • y) ⁻¹' U))) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul
    (a := ENNReal.ofReal (l ^ 2)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal) hf
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top))
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  have e : eLpNorm (f n) 2 (Measure.map (fun y : Plane => z + l • y)
        (volume.restrict ((fun y : Plane => z + l • y) ⁻¹' U))) =
      eLpNorm (fun y => f n (z + l • y)) 2
        (volume.restrict ((fun y : Plane => z + l • y) ⁻¹' U)) :=
    (measurableEmbedding_affine z hl).eLpNorm_map_measure
  have hc : ENNReal.ofReal (l ^ 2)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [← e, map_affine_restrict z hl, eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul]

/-- A test function on `A⁻¹ U`, composed with the inverse of `A y = z + l • y`, is a test
function on `U`. -/
theorem isTest_comp_inv_affine {φ : Plane → ℝ}
    (hφ : IsTest ((fun y : Plane => z + l • y) ⁻¹' U) φ) (hl : l ≠ 0) :
    IsTest U (fun x => φ (l⁻¹ • (-z + x))) := by
  let e : Plane ≃ₜ Plane :=
    (Homeomorph.addLeft (-z)).trans (Homeomorph.smulOfNeZero l⁻¹ (inv_ne_zero hl))
  refine ⟨hφ.contDiff.comp (by fun_prop), hφ.compact.comp_homeomorph e, fun x hx => ?_⟩
  have h1 := hφ.support (tsupport_comp_subset_preimage φ e.continuous hx)
  have h2 : z + l • l⁻¹ • (-z + x) ∈ U := h1
  rwa [smul_inv_smul₀ hl, add_neg_cancel_left] at h2

/-- A test function on `U`, composed with `A y = z + l • y`, is a test function on `A⁻¹ U`. -/
theorem isTest_comp_affine {φ : Plane → ℝ} (hφ : IsTest U φ) (hl : l ≠ 0) :
    IsTest ((fun y : Plane => z + l • y) ⁻¹' U) (fun y => φ (z + l • y)) := by
  let e : Plane ≃ₜ Plane := (Homeomorph.smulOfNeZero l hl).trans (Homeomorph.addLeft z)
  have he : (e : Plane → Plane) = fun y => z + l • y := by
    funext y; rfl
  have hc := hφ.compact.comp_homeomorph e
  have hs := tsupport_comp_subset_preimage φ e.continuous
  rw [he] at hc hs
  exact ⟨hφ.contDiff.comp (by fun_prop), hc, fun y hy => hφ.support (hs hy)⟩

end Spaces

open Spaces

/-- `H¹` under the change of variables `y ↦ z + l • y`. -/
theorem IsH1.comp_affine {U : Set Plane} {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1 U u p)
    (z : Plane) {l : ℝ} (hl : l ≠ 0) :
    IsH1 ((fun y : Plane => z + l • y) ⁻¹' U) (fun y => u (z + l • y))
      (fun y => l • p (z + l • y)) where
  memLp := memLp_affine z hl h.memLp
  gradMemLp := (memLp_affine z hl h.gradMemLp).const_smul l
  weakGrad φ hφ i := by
    set g : Plane → Plane := fun x => l⁻¹ • (-z + x) with hg
    have hA : ∀ y, g (z + l • y) = y := fun y => by
      simp only [hg, neg_add_cancel_left, inv_smul_smul₀ hl]
    have hψ : IsTest U (fun x => φ (g x)) := isTest_comp_inv_affine hφ hl
    have hd : ∀ y : Plane, fderiv ℝ (fun x => φ (g x)) (z + l • y) (EuclideanSpace.single i 1) =
        l⁻¹ * fderiv ℝ φ y (EuclideanSpace.single i 1) := fun y => by
      have h1 : HasFDerivAt g (l⁻¹ • ContinuousLinearMap.id ℝ Plane) (z + l • y) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (z + l • y)).const_add (-z)).const_smul l⁻¹
      have h0 : HasFDerivAt φ (fderiv ℝ φ y) (g (z + l • y)) := by
        rw [hA]
        exact (hφ.differentiable y).hasFDerivAt
      have h2 : HasFDerivAt (fun x => φ (g x))
          ((fderiv ℝ φ y).comp (l⁻¹ • ContinuousLinearMap.id ℝ Plane)) (z + l • y) :=
        h0.comp (z + l • y) h1
      rw [h2.fderiv]
      simp
    have key := h.weakGrad _ hψ i
    have a : ∫ y in (fun y : Plane => z + l • y) ⁻¹' U,
          u (z + l • y) * fderiv ℝ φ y (EuclideanSpace.single i 1) =
        (l ^ 2)⁻¹ *
          (l * ∫ x in U, u x * fderiv ℝ (fun x => φ (g x)) x (EuclideanSpace.single i 1)) := by
      rw [← integral_const_mul, ← setIntegral_affine z hl U]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hd]
      rw [mul_left_comm (u _), ← mul_assoc l, mul_inv_cancel₀ hl, one_mul]
    have b : ∫ y in (fun y : Plane => z + l • y) ⁻¹' U, (l • p (z + l • y)) i * φ y =
        (l ^ 2)⁻¹ * (l * ∫ x in U, p x i * φ (g x)) := by
      rw [← integral_const_mul, ← setIntegral_affine z hl U]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hA, PiLp.smul_apply, smul_eq_mul, mul_assoc]
    rw [a, b, key]
    ring

/-- `H¹₀` under the change of variables `y ↦ z + l • y`. -/
theorem IsH10.comp_affine {U : Set Plane} {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p)
    (z : Plane) {l : ℝ} (hl : l ≠ 0) :
    IsH10 ((fun y : Plane => z + l • y) ⁻¹' U) (fun y => u (z + l • y))
      (fun y => l • p (z + l • y)) := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.approx
  have h' := h.toIsH1.comp_affine z hl
  have ht : ∀ n, IsTest ((fun y : Plane => z + l • y) ⁻¹' U) (fun y => φ n (z + l • y)) :=
    fun n => isTest_comp_affine (hφ n) hl
  have hg : ∀ n y, ∇ (fun y => φ n (z + l • y)) y = l • ∇ (φ n) (z + l • y) := fun n y => by
    have h3 : HasFDerivAt (fun y : Plane => z + l • y)
        (l • ContinuousLinearMap.id ℝ Plane) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul l).const_add z
    have h4 := ((hφ n).differentiable (z + l • y)).hasFDerivAt.comp y h3
    have h5 : fderiv ℝ (fun y => φ n (z + l • y)) y =
        l • fderiv ℝ (φ n) (z + l • y) := by
      refine h4.fderiv.trans ?_
      ext v; simp
    rw [gradient, gradient, h5, map_smul]
  have k1 := tendsto_eLpNorm_affine z hl (f := fun n x => φ n x - u x) h1
  have k2 := tendsto_eLpNorm_affine z hl (f := fun n x => ∇ (φ n) x - p x) h2
  refine IsH10.of_tendsto_test ht h'.memLp h'.gradMemLp k1 ?_
  refine (tendsto_eLpNorm_const_smul l k2).congr fun n => ?_
  refine eLpNorm_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Pi.smul_apply, hg, smul_sub]

end PlanarASD
