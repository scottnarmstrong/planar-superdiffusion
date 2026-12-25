module

public import PlanarASD.Defs.SobolevNorm
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import PlanarASD.Proofs.Gauss.Shift.Fourier
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The double integral of the gradient

Tool for `BumpSumNorm`: (4.10), proof of Lemma 4.4. The integral of
`|∇G(x+h) - ∇G(x)|² |h|^{-2-2γ}` is a positive finite constant times the square of the norm of
`G` in `Ḣ^{1+γ}`. -/

public section

open MeasureTheory Set
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace PlanarASD.Shift

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- The change of variables `x ↦ r x` in the plane. -/
theorem lintegral_comp_smul_plane {f : E₂ → ℝ≥0∞} (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, f (r • x) = ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ x, f x := by
  rw [← lintegral_map (μ := volume) hf (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure, finrank_euclideanSpace_fin,
    smul_eq_mul, abs_of_pos (by positivity)]

/-- The constant of (4.10), without the factor `(2π)²`. -/
@[expose] noncomputable def gagConst (γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ h : E₂, ‖h‖ₑ ^ (-(2 + 2 * γ)) *
    ‖(𝐞 ⟪h, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ : ℂ) - 1‖ₑ ^ 2

private theorem norm_fourierChar_sub_one_le (t : ℝ) :
    ‖(𝐞 t : ℂ) - 1‖ ≤ min (2 * Real.pi * |t|) 2 := by
  refine le_min ?_ ?_
  · have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
    rw [Real.fourierChar_apply, mul_comm (((2 * Real.pi * t : ℝ)) : ℂ) Complex.I]
    refine h.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  · refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe, norm_one]
    norm_num

private theorem integrable_profile {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun h : E₂ => ‖h‖ ^ (-(2 + 2 * γ)) * min (2 * Real.pi * ‖h‖) 2 ^ 2) := by
  have key := integrable_fun_norm_addHaar (volume : Measure E₂)
    (f := fun y : ℝ => y ^ (-(2 + 2 * γ)) * min (2 * Real.pi * y) 2 ^ 2)
  refine key.2 ?_
  rw [finrank_euclideanSpace_fin]
  have hm : Measurable fun y : ℝ =>
      y ^ (2 - 1) • (y ^ (-(2 + 2 * γ)) * min (2 * Real.pi * y) 2 ^ 2) := by
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun y : ℝ => (2 * Real.pi) ^ 2 * y ^ (1 - 2 * γ)) (Ioc 0 1) := by
      refine Integrable.const_mul ?_ _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hγ.2]))
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := hy.1
    have hmin : 0 ≤ min (2 * Real.pi * y) 2 := le_min (by positivity) (by norm_num)
    rw [Nat.add_one_sub_one, pow_one, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    calc y * (y ^ (-(2 + 2 * γ)) * min (2 * Real.pi * y) 2 ^ 2)
        ≤ y * (y ^ (-(2 + 2 * γ)) * (2 * Real.pi * y) ^ 2) := by
          gcongr
          exact min_le_left _ _
      _ = (2 * Real.pi) ^ 2 * (y ^ (1 : ℝ) * y ^ (-(2 + 2 * γ)) * y ^ (2 : ℝ)) := by
          rw [Real.rpow_one, Real.rpow_two]; ring
      _ = (2 * Real.pi) ^ 2 * y ^ (1 - 2 * γ) := by
          rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; ring_nf
  · have hi : IntegrableOn (fun y : ℝ => 4 * y ^ (-1 - 2 * γ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hγ.1]) one_pos).const_mul _
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := lt_trans one_pos hy
    have hmin : 0 ≤ min (2 * Real.pi * y) 2 := le_min (by positivity) (by norm_num)
    rw [Nat.add_one_sub_one, pow_one, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    calc y * (y ^ (-(2 + 2 * γ)) * min (2 * Real.pi * y) 2 ^ 2)
        ≤ y * (y ^ (-(2 + 2 * γ)) * 2 ^ 2) := by
          gcongr
          exact min_le_right _ _
      _ = 4 * (y ^ (1 : ℝ) * y ^ (-(2 + 2 * γ))) := by rw [Real.rpow_one]; ring
      _ = 4 * y ^ (-1 - 2 * γ) := by rw [← Real.rpow_add hy0]; ring_nf

theorem gagConst_ne_top {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) : gagConst γ ≠ ∞ := by
  refine ne_top_of_le_ne_top (integrable_profile hγ).lintegral_lt_top.ne
    (lintegral_mono fun h => ?_)
  by_cases h0 : h = 0
  · simp [h0]
  have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
  have hb := norm_fourierChar_sub_one_le ⟪h, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫
  have hi : |⟪h, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫| ≤ ‖h‖ := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [PiLp.norm_single, norm_one, mul_one]
  have hb' : ‖(𝐞 ⟪h, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ : ℂ) - 1‖ ≤
      min (2 * Real.pi * ‖h‖) 2 :=
    hb.trans (min_le_min (mul_le_mul_of_nonneg_left hi Real.two_pi_pos.le) le_rfl)
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hn, ofReal_norm,
    ENNReal.ofReal_pow (le_min (by positivity) (by norm_num))]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hb'

theorem gagConst_ne_zero (γ : ℝ) : gagConst γ ≠ 0 := by
  set e : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with he
  have hne : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
  have hm : Measurable fun h : E₂ => ‖h‖ₑ ^ (-(2 + 2 * γ)) * ‖(𝐞 ⟪h, e⟫ : ℂ) - 1‖ₑ ^ 2 := by
    have : Continuous fun h : E₂ => (𝐞 ⟪h, e⟫ : ℂ) - 1 := by fun_prop
    exact (measurable_enorm.pow_const _).mul (this.measurable.enorm.pow_const _)
  unfold gagConst
  rw [← he]
  refine (((lintegral_pos_iff_support hm).2 ?_)).ne'
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume ((1 / 4 : ℝ) • e)
    (by norm_num : (0 : ℝ) < 1 / 8)) (measure_mono fun h hh => ?_)
  rw [Metric.mem_ball, dist_eq_norm] at hh
  have h1 : ⟪h - (1 / 4 : ℝ) • e, e⟫ = ⟪h, e⟫ - 1 / 4 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hne]
    ring
  have h2 : |⟪h, e⟫ - 1 / 4| < 1 / 8 := by
    rw [← h1]
    refine lt_of_le_of_lt (abs_real_inner_le_norm _ _) ?_
    rwa [hne, mul_one]
  rw [abs_lt] at h2
  have h0 : h ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at h2
    linarith [h2.1]
  have hs : 0 < Real.sin (2 * Real.pi * ⟪h, e⟫) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos (by linarith [h2.1])) ?_
    nlinarith [Real.pi_pos, h2.2]
  have h3 : (𝐞 ⟪h, e⟫ : ℂ) - 1 ≠ 0 := by
    intro hz
    have := congrArg Complex.im hz
    rw [Complex.sub_im, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_im, Complex.one_im,
      Complex.zero_im, sub_zero] at this
    exact hs.ne' this
  refine mul_ne_zero ?_ (pow_ne_zero _ (enorm_ne_zero.2 h3))
  rw [ne_eq, ENNReal.rpow_eq_zero_iff]
  simp [h0]

/-- The integral at the frequency `ξ` is homogeneous of degree `2γ`. -/
theorem lintegral_gag_frequency (γ : ℝ) {ξ : E₂} (hξ : ξ ≠ 0) :
    ∫⁻ h : E₂, ‖h‖ₑ ^ (-(2 + 2 * γ)) * ‖(𝐞 ⟪h, ξ⟫ : ℂ) - 1‖ₑ ^ 2 =
      ‖ξ‖ₑ ^ (2 * γ) * gagConst γ := by
  set e : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with he
  have hne : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
  set r : ℝ := ‖ξ‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hξ
  have hnorm : ‖e‖ = ‖r⁻¹ • ξ‖ := by
    rw [hne, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, ← hr, inv_mul_cancel₀ hr0.ne']
  set U := (Submodule.span ℝ {e - r⁻¹ • ξ})ᗮ.reflection with hU
  have hUe : U e = r⁻¹ • ξ := Submodule.reflection_sub hnorm
  have hξU : ξ = r • U e := by rw [hUe, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  set F : E₂ → ℝ≥0∞ := fun v => ‖v‖ₑ ^ (-(2 + 2 * γ)) * ‖(𝐞 ⟪v, e⟫ : ℂ) - 1‖ₑ ^ 2 with hF
  have hFm : Measurable F := by
    have : Continuous fun h : E₂ => (𝐞 ⟪h, e⟫ : ℂ) - 1 := by fun_prop
    exact (measurable_enorm.pow_const _).mul (this.measurable.enorm.pow_const _)
  have hre : ‖r‖ₑ = ‖ξ‖ₑ := by rw [hr, enorm_norm]
  have hr0' : ‖r‖ₑ ≠ 0 := enorm_ne_zero.2 hr0.ne'
  have htop : ‖r‖ₑ ≠ ∞ := enorm_ne_top
  have hpt : ∀ h : E₂, ‖U h‖ₑ ^ (-(2 + 2 * γ)) * ‖(𝐞 ⟪U h, ξ⟫ : ℂ) - 1‖ₑ ^ 2 =
      ‖r‖ₑ ^ (2 + 2 * γ) * F (r • h) := by
    intro h
    have h1 : ⟪U h, ξ⟫ = ⟪r • h, e⟫ := by
      rw [hξU, real_inner_smul_right, LinearIsometryEquiv.inner_map_map, real_inner_smul_left]
    have h2 : ‖U h‖ₑ = ‖h‖ₑ := by
      rw [← ofReal_norm, LinearIsometryEquiv.norm_map, ofReal_norm]
    rw [hF, h1, h2]
    simp only
    rw [enorm_smul, ENNReal.mul_rpow_of_ne_top htop enorm_ne_top, ← mul_assoc, ← mul_assoc,
      ← ENNReal.rpow_add _ _ hr0' htop, add_neg_cancel, ENNReal.rpow_zero, one_mul]
  rw [← (U.measurePreserving).lintegral_comp_emb U.toHomeomorph.measurableEmbedding]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.2 hr0') htop),
    lintegral_comp_smul_plane hFm hr0, ← mul_assoc]
  congr 1
  have h3 : ENNReal.ofReal (r ^ 2)⁻¹ = ‖r‖ₑ ^ (-2 : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hr0.le,
      ← Real.enorm_of_nonneg hr0.le, ENNReal.rpow_neg, ENNReal.rpow_two]
  rw [h3, ← ENNReal.rpow_add _ _ hr0' htop, hre]
  ring_nf

/-- The left side of (4.10). -/
@[expose] noncomputable def gagForm (γ : ℝ) (G : E₂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ h : E₂, ‖h‖ₑ ^ (-(2 + 2 * γ)) * ∫⁻ x : E₂, ∑ i : Fin 2,
    ‖fderiv ℝ G (x + h) (EuclideanSpace.single i 1) -
      fderiv ℝ G x (EuclideanSpace.single i 1)‖ₑ ^ 2

/-- Plancherel's theorem for the difference of the gradient. -/
private theorem lintegral_gradient_diff {G : E₂ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hc : HasCompactSupport G) (h : E₂) :
    ∫⁻ x : E₂, ∑ i : Fin 2,
      ‖fderiv ℝ G (x + h) (EuclideanSpace.single i 1) -
        fderiv ℝ G x (EuclideanSpace.single i 1)‖ₑ ^ 2 =
    ∫⁻ ξ : E₂, ENNReal.ofReal ((2 * Real.pi) ^ 2) *
      (‖ξ‖ₑ ^ 2 * ‖𝓕 (fun x => (G x : ℂ)) ξ‖ₑ ^ 2) * ‖(𝐞 ⟪h, ξ⟫ : ℂ) - 1‖ₑ ^ 2 := by
  set g : E₂ → ℂ := fun x => (G x : ℂ) with hg
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp hG
  have hgc : HasCompactSupport g := hc.comp_left Complex.ofReal_zero
  have hfd : ∀ x v, fderiv ℝ g x v = ((fderiv ℝ G x v : ℝ) : ℂ) := by
    intro x v
    have h1 : HasFDerivAt g (Complex.ofRealCLM.comp (fderiv ℝ G x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hG.differentiable (by simp) x).hasFDerivAt
    rw [h1.fderiv]
    rfl
  set d : Fin 2 → E₂ → ℂ := fun i x => fderiv ℝ g x (EuclideanSpace.single i 1) with hd
  have hds : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (d i) := fun i =>
    (hgs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdc : ∀ i, HasCompactSupport (d i) := fun i => hgc.fderiv_apply ℝ _
  have hdsh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun x => d i (x + h) := fun i =>
    (hds i).comp (contDiff_id.add contDiff_const)
  have hdch : ∀ i, HasCompactSupport fun x => d i (x + h) := fun i =>
    (hdc i).comp_homeomorph (Homeomorph.addRight h)
  have hdi : ∀ i, Integrable (d i) := fun i =>
    (hds i).continuous.integrable_of_hasCompactSupport (hdc i)
  have hdih : ∀ i, Integrable fun x => d i (x + h) := fun i =>
    (hdsh i).continuous.integrable_of_hasCompactSupport (hdch i)
  have hF : ∀ i ξ, 𝓕 (fun x => d i (x + h) - d i x) ξ =
      ((𝐞 ⟪h, ξ⟫ : ℂ) - 1) *
        ((2 * Real.pi * Complex.I * (ξ i : ℝ)) * 𝓕 g ξ) := by
    intro i ξ
    have hsub : 𝓕 (fun x => d i (x + h) - d i x) ξ =
        𝓕 (fun x => d i (x + h)) ξ - 𝓕 (d i) ξ := by
      simp only [Real.fourier_eq, smul_sub]
      exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 (hdih i))
        ((Real.fourierIntegral_convergent_iff ξ).2 (hdi i))
    have hin : ⟪(EuclideanSpace.single i (1 : ℝ) : E₂), ξ⟫ = ξ i := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [hsub, fourier_comp_add, hd]
    simp only
    rw [fourier_fderiv_apply hgs hgc, hin]
    ring
  have hP : ∀ i, ∫⁻ x, ‖d i (x + h) - d i x‖ₑ ^ 2 =
      ∫⁻ ξ, ‖𝓕 (fun x => d i (x + h) - d i x) ξ‖ₑ ^ 2 := fun i =>
    (lintegral_enorm_sq_fourier ((hdsh i).sub (hds i)) ((hdch i).sub (hdc i))).symm
  have hreal : ∀ i x, ‖fderiv ℝ G (x + h) (EuclideanSpace.single i 1) -
      fderiv ℝ G x (EuclideanSpace.single i 1)‖ₑ = ‖d i (x + h) - d i x‖ₑ := by
    intro i x
    rw [hd]
    simp only [hfd]
    rw [← Complex.ofReal_sub, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  have hgF : Continuous (𝓕 g) := by
    have := (hc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).toSchwartzMap hgs
    exact (𝓕 ((hgc).toSchwartzMap hgs) : SchwartzMap E₂ ℂ).continuous
  have hmeas : ∀ i : Fin 2,
      Measurable fun ξ => ‖𝓕 (fun x => d i (x + h) - d i x) ξ‖ₑ ^ 2 := by
    intro i
    have h1 : Continuous fun ξ : E₂ => ((𝐞 ⟪h, ξ⟫ : ℂ) - 1) *
        ((2 * Real.pi * Complex.I * (ξ i : ℝ)) * 𝓕 g ξ) := by
      have h2 : Continuous fun ξ : E₂ => (𝐞 ⟪h, ξ⟫ : ℂ) := by fun_prop
      have h3 : Continuous fun ξ : E₂ => ((ξ i : ℝ) : ℂ) := by fun_prop
      exact (h2.sub continuous_const).mul ((continuous_const.mul h3).mul hgF)
    simp_rw [hF i]
    exact h1.measurable.enorm.pow_const 2
  simp_rw [hreal]
  have hxm : ∀ i : Fin 2, Measurable fun x => ‖d i (x + h) - d i x‖ₑ ^ 2 := fun i =>
    (((hdsh i).continuous.sub (hds i).continuous).measurable.enorm).pow_const 2
  rw [lintegral_finsetSum _ fun i _ => hxm i]
  simp_rw [hP]
  rw [← lintegral_finsetSum _ fun i _ => hmeas i]
  refine lintegral_congr fun ξ => ?_
  have hsum : ∑ i : Fin 2, ‖((ξ i : ℝ) : ℂ)‖ₑ ^ 2 = ‖ξ‖ₑ ^ 2 := by
    have h1 : ∀ i : Fin 2, ‖((ξ i : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (ξ i ^ 2) := fun i => by
      rw [← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, sq_abs]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun i _ => h1 i
  have h2pi : ‖(2 * Real.pi * Complex.I : ℂ)‖ₑ ^ 2 = ENNReal.ofReal ((2 * Real.pi) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, Complex.norm_I, mul_one,
      norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le]
  have hterm : ∀ i : Fin 2, ‖𝓕 (fun x => d i (x + h) - d i x) ξ‖ₑ ^ 2 =
      (ENNReal.ofReal ((2 * Real.pi) ^ 2) * ‖𝓕 g ξ‖ₑ ^ 2 * ‖(𝐞 ⟪h, ξ⟫ : ℂ) - 1‖ₑ ^ 2) *
        ‖((ξ i : ℝ) : ℂ)‖ₑ ^ 2 := by
    intro i
    rw [hF, enorm_mul, enorm_mul, enorm_mul, mul_pow, mul_pow, mul_pow, h2pi]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, hsum]
  ring

/-- (4.10): the double integral is a constant times the square of the norm of
`Ḣ^{1+γ}`. -/
theorem gagForm_eq {γ : ℝ} (hγ : 0 < γ) {G : E₂ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hc : HasCompactSupport G) :
    gagForm γ G = ENNReal.ofReal ((2 * Real.pi) ^ 2) * gagConst γ * homSobolevSq (1 + γ) G := by
  obtain ⟨g, hg⟩ : ∃ g : E₂ → ℂ, g = fun x => (G x : ℂ) := ⟨_, rfl⟩
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := hg ▸ Complex.ofRealCLM.contDiff.comp hG
  have hgc : HasCompactSupport g := hg ▸ hc.comp_left Complex.ofReal_zero
  have hgF : Continuous (𝓕 g) :=
    (𝓕 (hgc.toSchwartzMap hgs) : SchwartzMap E₂ ℂ).continuous
  obtain ⟨A, hA⟩ : ∃ A : E₂ → ℝ≥0∞, A = fun ξ =>
      ENNReal.ofReal ((2 * Real.pi) ^ 2) * (‖ξ‖ₑ ^ 2 * ‖𝓕 g ξ‖ₑ ^ 2) := ⟨_, rfl⟩
  have hAm : Measurable A :=
    hA ▸ ((measurable_enorm.pow_const 2).mul (hgF.measurable.enorm.pow_const 2)).const_mul _
  obtain ⟨B, hB⟩ : ∃ B : E₂ → E₂ → ℝ≥0∞, B = fun h ξ =>
      ‖h‖ₑ ^ (-(2 + 2 * γ)) * ‖(𝐞 ⟪h, ξ⟫ : ℂ) - 1‖ₑ ^ 2 := ⟨_, rfl⟩
  have hBm : Measurable (Function.uncurry B) := by
    have h1 : Continuous fun p : E₂ × E₂ => (𝐞 ⟪p.1, p.2⟫ : ℂ) - 1 := by fun_prop
    rw [hB]
    exact (measurable_fst.enorm.pow_const _).mul (h1.measurable.enorm.pow_const 2)
  have h1 : gagForm γ G = ∫⁻ h : E₂, ∫⁻ ξ : E₂, A ξ * B h ξ := by
    unfold gagForm
    refine lintegral_congr fun h => ?_
    rw [lintegral_gradient_diff hG hc h]
    have h2 : Continuous fun ξ : E₂ => (𝐞 ⟪h, ξ⟫ : ℂ) - 1 := by fun_prop
    have h3 : Measurable fun ξ => A ξ * ‖(𝐞 ⟪h, ξ⟫ : ℂ) - 1‖ₑ ^ 2 :=
      hAm.mul (h2.measurable.enorm.pow_const 2)
    have h9 : ∫⁻ ξ : E₂, ENNReal.ofReal ((2 * Real.pi) ^ 2) *
        (‖ξ‖ₑ ^ 2 * ‖𝓕 (fun x => (G x : ℂ)) ξ‖ₑ ^ 2) * ‖(𝐞 ⟪h, ξ⟫ : ℂ) - 1‖ₑ ^ 2 =
        ∫⁻ ξ, A ξ * ‖(𝐞 ⟪h, ξ⟫ : ℂ) - 1‖ₑ ^ 2 :=
      lintegral_congr fun ξ => by rw [hA, hg]
    rw [h9, ← lintegral_const_mul _ h3]
    exact lintegral_congr fun ξ => by rw [hB]; ring
  have h4 : Measurable (Function.uncurry fun h ξ : E₂ => A ξ * B h ξ) :=
    (hAm.comp measurable_snd).mul hBm
  rw [h1, lintegral_lintegral_swap h4.aemeasurable]
  have h5 : ∀ ξ : E₂, ∫⁻ h : E₂, A ξ * B h ξ =
      (ENNReal.ofReal ((2 * Real.pi) ^ 2) * gagConst γ) *
        (‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 g ξ‖ₑ ^ 2) := by
    intro ξ
    have hm : Measurable fun h => B h ξ := hBm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hm]
    by_cases hξ : ξ = 0
    · have h0 : (0 : ℝ) < 2 * (1 + γ) := by linarith
      simp [hA, hξ, ENNReal.zero_rpow_of_pos h0]
    have h6 : ‖ξ‖ₑ ^ (2 * (1 + γ)) = ‖ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (2 * γ) := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_add _ _ (enorm_ne_zero.2 hξ) enorm_ne_top]
      ring_nf
    have h8 : ∫⁻ h, B h ξ = ‖ξ‖ₑ ^ (2 * γ) * gagConst γ := by
      rw [hB]
      exact lintegral_gag_frequency γ hξ
    rw [h8, h6]
    simp only [hA]
    ring
  simp_rw [h5]
  have h7 : Measurable fun ξ : E₂ => ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 g ξ‖ₑ ^ 2 :=
    (measurable_enorm.pow_const _).mul (hgF.measurable.enorm.pow_const 2)
  rw [lintegral_const_mul _ h7]
  unfold homSobolevSq
  rw [hg]

end PlanarASD.Shift
