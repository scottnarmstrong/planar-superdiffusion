module

public import PlanarASD.Defs.SobolevNorm
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The norms of `H^s` of a sum with bounded overlap

For `IndependentCoordinatesTilde.Stmt` and `IndependentCoordinates.Stmt`: the
step `‖Σ t_i H_i‖² ≤ C N |t|²` in `Ḣ^{1+γ}` and `H^{1+γ}` of the proof of Lemma 4.4. It follows
(4.10): the norm of `Ḣ^γ` of the gradient is comparable to a double integral of
differences, which is almost local. -/

public section

open MeasureTheory Set SchwartzMap LineDeriv
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace PlanarASD.Decay

/-- The square of a sum in which at most `N` terms do not vanish. -/
private theorem enorm_sum_sq_le {ι : Type*} [Fintype ι] (a : ι → ℂ) (s : Finset ι)
    (h : ∀ i ∉ s, a i = 0) : ‖∑ i, a i‖ₑ ^ 2 ≤ s.card * ∑ i, ‖a i‖ₑ ^ 2 := by
  have h1 : ‖∑ i, a i‖ ^ 2 ≤ s.card * ∑ i, ‖a i‖ ^ 2 := by
    rw [← Finset.sum_subset s.subset_univ fun i _ hi => h i hi]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖a i‖)).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg s.subset_univ
      fun i _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h2 := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _] at h2
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h2

/-- Plancherel's theorem, with lower integrals. -/
theorem lintegral_enorm_sq_fourier (f : 𝓢(Plane, ℂ)) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h : ∀ g : 𝓢(Plane, ℂ), ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
    intro g
    rw [ofReal_integral_eq_lintegral_ofReal ((g.memLp 2 volume).integrable_norm_pow two_ne_zero)
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h, h, integral_norm_sq_fourier]

/-- The difference quotient in Fourier variables. -/
private noncomputable def phase (h ξ : Plane) : ℂ := (Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1

private theorem fourier_translate_sub (f : 𝓢(Plane, ℂ)) (hf : HasCompactSupport f) (h : Plane) :
    ∃ g : 𝓢(Plane, ℂ), (∀ x, g x = f (x + h) - f x) ∧ ∀ ξ, 𝓕 g ξ = phase h ξ * 𝓕 f ξ := by
  have h1 : HasCompactSupport fun x => f (x + h) := hf.comp_homeomorph (Homeomorph.addRight h)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x => f (x + h) :=
    (f.smooth ⊤).comp (contDiff_id.add contDiff_const)
  set f' : 𝓢(Plane, ℂ) := h1.toSchwartzMap h2 with hf'
  refine ⟨f' - f, fun x => rfl, fun ξ => ?_⟩
  have h3 : 𝓕 (⇑f') ξ = (Real.fourierChar ⟪h, ξ⟫ : ℂ) * 𝓕 (⇑f) ξ := by
    have := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ Plane) (⇑f) h) ξ
    exact this
  have h4 : 𝓕 (f' - f) = 𝓕 f' - 𝓕 f := by
    exact map_sub (SchwartzMap.fourierTransformCLM ℂ) f' f
  rw [h4, sub_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, h3, phase]
  ring

/-- The weight of the double integral. -/
private noncomputable def weight (γ : ℝ) (h : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (‖h‖ ^ (-(2 + 2 * γ)))

private noncomputable def gag (γ : ℝ) (f : Plane → ℂ) : ℝ≥0∞ :=
  ∫⁻ h, weight γ h * ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2

private noncomputable def symb (γ : ℝ) (ξ : Plane) : ℝ≥0∞ :=
  ∫⁻ h, weight γ h * ‖phase h ξ‖ₑ ^ 2

/-- The norm of `Ḣ^γ` in Fourier variables. -/
private noncomputable def dnorm (γ : ℝ) (f : 𝓢(Plane, ℂ)) : ℝ≥0∞ :=
  ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * γ) * ‖𝓕 f ξ‖ₑ ^ 2

private theorem measurable_weight (γ : ℝ) : Measurable (weight γ) :=
  (measurable_norm.pow_const _).ennreal_ofReal

private theorem continuous_phase : Continuous fun p : Plane × Plane => phase p.1 p.2 := by
  unfold phase
  exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_fst.inner continuous_snd))).sub continuous_const

private theorem continuous_phase_left (ξ : Plane) : Continuous fun h : Plane => phase h ξ := by
  unfold phase
  exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_id.inner continuous_const))).sub continuous_const

private theorem measurable_symb_integrand (γ : ℝ) (ξ : Plane) :
    Measurable fun h : Plane => weight γ h * ‖phase h ξ‖ₑ ^ 2 :=
  (measurable_weight γ).mul ((continuous_phase_left ξ).measurable.enorm.pow_const 2)

/-- (4.10) before the computation of the symbol. -/
private theorem gag_eq (γ : ℝ) (f : 𝓢(Plane, ℂ)) (hf : HasCompactSupport f) :
    gag γ f = ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 * symb γ ξ := by
  have hm : Measurable fun p : Plane × Plane =>
      weight γ p.1 * ‖phase p.1 p.2‖ₑ ^ 2 * ‖𝓕 f p.2‖ₑ ^ 2 :=
    (((measurable_weight γ).comp measurable_fst).mul
      (continuous_phase.measurable.enorm.pow_const 2)).mul
      (((𝓕 f).continuous.measurable.comp measurable_snd).enorm.pow_const 2)
  have h1 : ∀ h : Plane, weight γ h * ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2 =
      ∫⁻ ξ, weight γ h * ‖phase h ξ‖ₑ ^ 2 * ‖𝓕 f ξ‖ₑ ^ 2 := by
    intro h
    obtain ⟨g, hg, hgF⟩ := fourier_translate_sub f hf h
    have hw : weight γ h ≠ ∞ := ENNReal.ofReal_ne_top
    have e1 : ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2 = ∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ 2 := by
      rw [lintegral_enorm_sq_fourier g]
      exact lintegral_congr fun x => by rw [hg]
    rw [e1, ← lintegral_const_mul' _ _ hw]
    refine lintegral_congr fun ξ => ?_
    rw [hgF, enorm_mul, mul_pow, mul_assoc]
  unfold gag
  simp_rw [h1]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun ξ => ?_
  unfold symb
  rw [lintegral_mul_const _ (measurable_symb_integrand γ ξ), mul_comm]

/-- The symbol is homogeneous of degree `2 γ`. -/
private theorem symb_scaling {γ : ℝ} {ξ : Plane} (hξ : ξ ≠ 0) :
    symb γ ξ = ENNReal.ofReal (‖ξ‖ ^ (2 * γ)) * symb γ (‖ξ‖⁻¹ • ξ) := by
  set r : ℝ := ‖ξ‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hξ
  set e : Plane := r⁻¹ • ξ with he
  set F : Plane → ℝ≥0∞ := fun h => weight γ h * ‖phase h e‖ₑ ^ 2 with hF
  have hFm : Measurable F := measurable_symb_integrand γ e
  have hpt : ∀ h, weight γ h * ‖phase h ξ‖ₑ ^ 2 =
      ENNReal.ofReal (r ^ (2 + 2 * γ)) * F (r • h) := by
    intro h
    have hph : phase h ξ = phase (r • h) e := by
      unfold phase
      rw [he, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        mul_inv_cancel₀ hr0.ne', one_mul]
    have hw : weight γ h = ENNReal.ofReal (r ^ (2 + 2 * γ)) * weight γ (r • h) := by
      unfold weight
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), norm_smul, Real.norm_of_nonneg hr0.le,
        Real.mul_rpow hr0.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hr0, add_neg_cancel,
        Real.rpow_zero, one_mul]
    rw [hF, hph, hw, mul_assoc]
  have hsub : ∫⁻ h, F (r • h) = ENNReal.ofReal (r ^ (-(2 : ℝ))) * ∫⁻ h, F h := by
    rw [← lintegral_map hFm (measurable_const_smul r),
      Measure.map_addHaar_smul volume hr0.ne', lintegral_smul_measure, finrank_euclideanSpace_fin,
      smul_eq_mul]
    congr 2
    rw [abs_of_pos (inv_pos.mpr (pow_pos hr0 2)), Real.rpow_neg hr0.le, Real.rpow_two]
  have hm2 : Measurable fun h => F (r • h) := hFm.comp (measurable_const_smul r)
  unfold symb
  rw [lintegral_congr hpt, lintegral_const_mul _ hm2, hsub,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), ← Real.rpow_add hr0]
  congr 3
  ring

/-- A majorant of the integrand of the symbol at unit vectors. -/
private noncomputable def major (b y : ℝ) : ℝ :=
  if y ≤ 1 then 4 * Real.pi ^ 2 * y ^ (-(2 - 2 * b)) else 4 * y ^ (-(2 + 2 * b))

private theorem major_nonneg (b : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ major b y := by
  unfold major
  split_ifs
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg hy _)
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hy _)

private theorem integrable_major {b : ℝ} (hb : 0 < b) :
    Integrable fun h : Plane => major b ‖h‖ := by
  rw [integrable_fun_norm_addHaar (volume : Measure Plane) (f := major b)]
  rw [finrank_euclideanSpace_fin, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun y : ℝ => 4 * Real.pi ^ 2 * y ^ (2 * b - 1)) (Ioc 0 1) := by
      refine Integrable.const_mul ?_ _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioc
    have hy0 : 0 < y := hy.1
    simp only [major, ite_eq_left hy.2, smul_eq_mul]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_left_comm]
    congr 1
    conv_rhs => arg 1; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy0]
    congr 1
    ring
  · have h1 : IntegrableOn (fun y : ℝ => 4 * y ^ (-1 - 2 * b)) (Ioi 1) :=
      Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) _
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy1 : (1 : ℝ) < y := hy
    have hy0 : 0 < y := zero_lt_one.trans hy1
    simp only [major, ite_eq_right (not_le.mpr hy1), smul_eq_mul]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_left_comm]
    congr 1
    conv_rhs => arg 1; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy0]
    congr 1
    ring

private theorem weight_phase_le {b γ : ℝ} (hγ : γ ∈ Icc b (1 - b)) {e : Plane} (he : ‖e‖ = 1)
    (h : Plane) : weight γ h * ‖phase h e‖ₑ ^ 2 ≤ ENNReal.ofReal (major b ‖h‖) := by
  unfold weight
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : phase h e = Complex.exp (Complex.I * (2 * Real.pi * ⟪h, e⟫ : ℝ)) - 1 := by
    rw [phase, Real.fourierChar_apply, mul_comm Complex.I]
  rcases eq_or_lt_of_le (norm_nonneg h) with h0 | h0
  · have : h = 0 := norm_eq_zero.mp h0.symm
    subst this
    have hz : phase 0 e = 0 := by simp [phase]
    rw [hz, norm_zero (E := ℂ), zero_pow two_ne_zero, mul_zero]
    exact major_nonneg b (norm_nonneg _)
  unfold major
  split_ifs with h1
  · have hp : ‖phase h e‖ ≤ 2 * Real.pi * ‖h‖ := by
      rw [hexp]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [he] using abs_real_inner_le_norm h e
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2)
      (Real.rpow_nonneg h0.le _)).trans ?_
    have h2 : ‖h‖ ^ (-(2 + 2 * γ)) * ‖h‖ ^ 2 ≤ ‖h‖ ^ (-(2 - 2 * b)) := by
      rw [← Real.rpow_two, ← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith [hγ.2])
    calc ‖h‖ ^ (-(2 + 2 * γ)) * (2 * Real.pi * ‖h‖) ^ 2
        = 4 * Real.pi ^ 2 * (‖h‖ ^ (-(2 + 2 * γ)) * ‖h‖ ^ 2) := by ring
      _ ≤ 4 * Real.pi ^ 2 * ‖h‖ ^ (-(2 - 2 * b)) := mul_le_mul_of_nonneg_left h2 (by positivity)
  · have hp : ‖phase h e‖ ≤ 2 := by
      unfold phase
      refine (norm_sub_le _ _).trans ?_
      rw [Circle.norm_coe, norm_one]
      norm_num
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2)
      (Real.rpow_nonneg h0.le _)).trans ?_
    have h2 : ‖h‖ ^ (-(2 + 2 * γ)) ≤ ‖h‖ ^ (-(2 + 2 * b)) :=
      Real.rpow_le_rpow_of_exponent_le (not_le.mp h1).le (by linarith [hγ.1])
    nlinarith

private theorem le_weight_phase {γ : ℝ} (hγ : 0 ≤ γ) {e : Plane} (he : ‖e‖ = 1) {h : Plane}
    (hh : h ∈ Metric.closedBall ((4 : ℝ)⁻¹ • e) 8⁻¹) :
    ENNReal.ofReal 16⁻¹ ≤ weight γ h * ‖phase h e‖ₑ ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hh
  have h4 : ‖(4 : ℝ)⁻¹ • e‖ = 4⁻¹ := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hnorm1 : ‖h‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' h ((4 : ℝ)⁻¹ • e)
    rw [h4] at this
    linarith
  have hin : |⟪h, e⟫ - 4⁻¹| ≤ 8⁻¹ := by
    have h1 : ⟪h - (4 : ℝ)⁻¹ • e, e⟫ = ⟪h, e⟫ - 4⁻¹ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    rw [← h1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [he, mul_one]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hin
  have hn0 : 0 < ‖h‖ := by
    have h1 : ⟪h, e⟫ ≤ ‖h‖ := by simpa [he] using real_inner_le_norm h e
    linarith
  unfold weight
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw : 1 ≤ ‖h‖ ^ (-(2 + 2 * γ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn0 hnorm1 (by linarith)
  have hp : 4⁻¹ ≤ ‖phase h e‖ := by
    set θ : ℝ := 2 * Real.pi * ⟪h, e⟫ with hθ
    have hexp : phase h e = Complex.exp (θ * Complex.I) - 1 := by
      rw [phase, Real.fourierChar_apply]
    have hre : (phase h e).re = Real.cos θ - 1 := by
      rw [hexp, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have hcos : Real.cos θ ≤ 3 / 4 := by
      have hpi := Real.pi_pos
      have h1 : Real.pi / 4 ≤ θ := by
        have := mul_le_mul_of_nonneg_left (show 8⁻¹ ≤ ⟪h, e⟫ by linarith) Real.two_pi_pos.le
        linarith
      have h2 : θ ≤ Real.pi := by
        have := mul_le_mul_of_nonneg_left (show ⟪h, e⟫ ≤ 2⁻¹ by linarith) Real.two_pi_pos.le
        linarith
      refine (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h2 h1).trans ?_
      rw [Real.cos_pi_div_four]
      have : √2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    have h3 := Complex.abs_re_le_norm (phase h e)
    rw [hre] at h3
    have h4 := neg_le_abs (Real.cos θ - 1)
    linarith
  have := pow_le_pow_left₀ (by norm_num) hp 2
  calc (16 : ℝ)⁻¹ = 1 * (4⁻¹) ^ 2 := by norm_num
    _ ≤ _ := mul_le_mul hw this (by positivity) (by positivity)

/-- The symbol is comparable to `|ξ| ^ (2 γ)`, uniformly for `γ ∈ [b, 1 - b]`. -/
private theorem exists_symb_bounds {b : ℝ} (hb : 0 < b) :
    ∃ A B : ℝ≥0∞, A ≠ 0 ∧ A ≠ ∞ ∧ B ≠ ∞ ∧ ∀ γ ∈ Icc b (1 - b), ∀ ξ : Plane,
      A * ‖ξ‖ₑ ^ (2 * γ) ≤ symb γ ξ ∧ symb γ ξ ≤ B * ‖ξ‖ₑ ^ (2 * γ) := by
  refine ⟨volume (Metric.closedBall (0 : Plane) 8⁻¹) * ENNReal.ofReal 16⁻¹,
    ∫⁻ h : Plane, ENNReal.ofReal (major b ‖h‖), ?_, ?_, ?_, fun γ hγ ξ => ?_⟩
  · exact mul_ne_zero (Metric.measure_closedBall_pos volume _ (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  · exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne ENNReal.ofReal_ne_top
  · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_major hb)
      (Filter.Eventually.of_forall fun h => major_nonneg b (norm_nonneg _))]
    exact ENNReal.ofReal_ne_top
  have hγ0 : 0 < γ := hb.trans_le hγ.1
  by_cases hξ : ξ = 0
  · subst hξ
    have h1 : symb γ (0 : Plane) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun h => ?_)
      simp [phase]
    rw [h1, enorm_zero, ENNReal.zero_rpow_of_pos (by linarith), mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  set e : Plane := ‖ξ‖⁻¹ • ξ with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have hpow : ENNReal.ofReal (‖ξ‖ ^ (2 * γ)) = ‖ξ‖ₑ ^ (2 * γ) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
  rw [symb_scaling hξ, hpow, ← hedef, mul_comm (‖ξ‖ₑ ^ (2 * γ))]
  refine ⟨mul_le_mul_left ?_ _, mul_le_mul_left ?_ _⟩
  · have hvol : volume (Metric.closedBall (0 : Plane) 8⁻¹) =
        volume (Metric.closedBall ((4 : ℝ)⁻¹ • e) 8⁻¹) :=
      (Measure.addHaar_closedBall_center volume _ _).symm
    rw [hvol, mul_comm, ← setLIntegral_const]
    exact (setLIntegral_mono' Metric.isClosed_closedBall.measurableSet
      fun h hh => le_weight_phase hγ0.le he hh).trans (setLIntegral_le_lintegral _ _)
  · exact lintegral_mono fun h => weight_phase_le hγ he h

private theorem measurable_dnorm_integrand (γ : ℝ) (f : 𝓢(Plane, ℂ)) :
    Measurable fun ξ : Plane => ‖ξ‖ₑ ^ (2 * γ) * ‖𝓕 f ξ‖ₑ ^ 2 :=
  (measurable_enorm.pow_const _).mul ((𝓕 f).continuous.measurable.enorm.pow_const 2)

private theorem exists_gag_bounds {b : ℝ} (hb : 0 < b) :
    ∃ A B : ℝ≥0∞, A ≠ 0 ∧ A ≠ ∞ ∧ B ≠ ∞ ∧ ∀ γ ∈ Icc b (1 - b), ∀ f : 𝓢(Plane, ℂ),
      HasCompactSupport f → A * dnorm γ f ≤ gag γ f ∧ gag γ f ≤ B * dnorm γ f := by
  obtain ⟨A, B, hA0, hA, hB, h⟩ := exists_symb_bounds hb
  refine ⟨A, B, hA0, hA, hB, fun γ hγ f hf => ?_⟩
  rw [gag_eq γ f hf]
  unfold dnorm
  rw [← lintegral_const_mul _ (measurable_dnorm_integrand γ f),
    ← lintegral_const_mul _ (measurable_dnorm_integrand γ f)]
  constructor
  · refine lintegral_mono fun ξ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (h γ hγ ξ).1 _)
    ring
  · refine lintegral_mono fun ξ => ?_
    refine (mul_le_mul_right (h γ hγ ξ).2 _).trans (le_of_eq ?_)
    ring

/-- The double integral of a sum with bounded overlap. -/
private theorem gag_sum_le {γ : ℝ} {n N : ℕ} (g : Fin n → 𝓢(Plane, ℂ)) (S : Fin n → Set Plane)
    (hS : ∀ j, tsupport (g j) ⊆ S j) (hN : ∀ z, {j | z ∈ S j}.ncard ≤ N) (c : Fin n → ℂ) :
    gag γ (⇑(∑ j, c j • g j)) ≤ (2 * N : ℕ) * ∑ j, ‖c j‖ₑ ^ 2 * gag γ (g j) := by
  classical
  have hsum : ∀ y, (∑ j, c j • g j) y = ∑ j, c j * g j y := by
    intro y
    simp [sum_apply]
  have hinner : ∀ (j) (h : Plane), Measurable fun x => ‖g j (x + h) - g j x‖ₑ ^ 2 := by
    intro j h
    exact ((((g j).continuous.comp (continuous_add_const h)).sub
      (g j).continuous).measurable.enorm.pow_const 2)
  have houter : ∀ j, Measurable fun h : Plane =>
      weight γ h * ∫⁻ x, ‖g j (x + h) - g j x‖ₑ ^ 2 := by
    intro j
    refine (measurable_weight γ).mul (Measurable.lintegral_prod_right'
      (f := fun p : Plane × Plane => ‖g j (p.2 + p.1) - g j p.2‖ₑ ^ 2) ?_)
    exact ((((g j).continuous.comp (continuous_snd.add continuous_fst)).sub
      ((g j).continuous.comp continuous_snd)).measurable.enorm.pow_const 2)
  have hpt : ∀ h x : Plane, ‖(∑ j, c j • g j) (x + h) - (∑ j, c j • g j) x‖ₑ ^ 2 ≤
      (2 * N : ℕ) * ∑ j, ‖c j‖ₑ ^ 2 * ‖g j (x + h) - g j x‖ₑ ^ 2 := by
    intro h x
    have e : (∑ j, c j • g j) (x + h) - (∑ j, c j • g j) x =
        ∑ j, c j * (g j (x + h) - g j x) := by
      rw [hsum, hsum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
    set s : Finset (Fin n) := Finset.univ.filter (fun j => x + h ∈ S j) ∪
      Finset.univ.filter (fun j => x ∈ S j) with hs
    have hzero : ∀ j ∉ s, c j * (g j (x + h) - g j x) = 0 := by
      intro j hj
      simp only [hs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
      have h1 : g j (x + h) = 0 := image_eq_zero_of_notMem_tsupport fun hm => hj.1 (hS j hm)
      have h2 : g j x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hj.2 (hS j hm)
      rw [h1, h2, sub_self, mul_zero]
    have hcount : ∀ z, (Finset.univ.filter fun j => z ∈ S j).card ≤ N := by
      intro z
      refine le_trans (le_of_eq ?_) (hN z)
      rw [← Set.ncard_coe_finset]
      simp
    have hcard : s.card ≤ 2 * N := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 := hcount (x + h)
      have h2 := hcount x
      omega
    rw [e]
    refine (enorm_sum_sq_le _ s hzero).trans ?_
    refine mul_le_mul' (Nat.cast_le.mpr hcard) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => by rw [enorm_mul, mul_pow]
  have hstep : ∀ h : Plane, weight γ h *
      ∫⁻ x, ‖(∑ j, c j • g j) (x + h) - (∑ j, c j • g j) x‖ₑ ^ 2 ≤
      (2 * N : ℕ) * ∑ j, ‖c j‖ₑ ^ 2 * (weight γ h * ∫⁻ x, ‖g j (x + h) - g j x‖ₑ ^ 2) := by
    intro h
    have h1 : ∫⁻ x, ‖(∑ j, c j • g j) (x + h) - (∑ j, c j • g j) x‖ₑ ^ 2 ≤
        (2 * N : ℕ) * ∑ j, ‖c j‖ₑ ^ 2 * ∫⁻ x, ‖g j (x + h) - g j x‖ₑ ^ 2 := by
      refine (lintegral_mono (hpt h)).trans_eq ?_
      rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
        lintegral_finsetSum _ fun j _ => (hinner j h).const_mul _]
      congr 1
      exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hinner j h)
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold gag
  refine (lintegral_mono hstep).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_finsetSum _ fun j _ => (houter j).const_mul _]
  congr 1
  exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (houter j)

/-- The square norm in `L²` of a sum with bounded overlap. -/
private theorem l2_sum_le {n N : ℕ} (g : Fin n → 𝓢(Plane, ℂ)) (S : Fin n → Set Plane)
    (hS : ∀ j, tsupport (g j) ⊆ S j) (hN : ∀ z, {j | z ∈ S j}.ncard ≤ N) (c : Fin n → ℂ) :
    ∫⁻ x, ‖(∑ j, c j • g j) x‖ₑ ^ 2 ≤ N * ∑ j, ‖c j‖ₑ ^ 2 * ∫⁻ x, ‖g j x‖ₑ ^ 2 := by
  classical
  have hm : ∀ j, Measurable fun x => ‖g j x‖ₑ ^ 2 := fun j =>
    (g j).continuous.measurable.enorm.pow_const 2
  have hpt : ∀ x, ‖(∑ j, c j • g j) x‖ₑ ^ 2 ≤ N * ∑ j, ‖c j‖ₑ ^ 2 * ‖g j x‖ₑ ^ 2 := by
    intro x
    have e : (∑ j, c j • g j) x = ∑ j, c j * g j x := by simp [sum_apply]
    set s : Finset (Fin n) := Finset.univ.filter (fun j => x ∈ S j) with hs
    have hzero : ∀ j ∉ s, c j * g j x = 0 := by
      intro j hj
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [image_eq_zero_of_notMem_tsupport fun hm => hj (hS j hm), mul_zero]
    have hcard : s.card ≤ N := by
      refine le_trans (le_of_eq ?_) (hN x)
      rw [← Set.ncard_coe_finset]
      simp [hs]
    rw [e]
    refine (enorm_sum_sq_le _ s hzero).trans ?_
    refine mul_le_mul' (Nat.cast_le.mpr hcard) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => by rw [enorm_mul, mul_pow]
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_finsetSum _ fun j _ => (hm j).const_mul _]
  congr 1
  exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hm j)

/-- The square of the norm of `Ḣ^{1+γ}` through the two derivatives. -/
private theorem four_pi_sq_mul_hom {γ : ℝ} (hγ : 0 ≤ γ) (f : 𝓢(Plane, ℂ)) :
    ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 f ξ‖ₑ ^ 2 =
      ∑ i : Fin 2, dnorm γ (∂_{EuclideanSpace.single i (1 : ℝ)} f) := by
  unfold dnorm
  have hm : Measurable fun ξ : Plane => ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 f ξ‖ₑ ^ 2 :=
    measurable_dnorm_integrand (1 + γ) f
  rw [← lintegral_const_mul _ hm,
    ← lintegral_finsetSum _ fun i _ => measurable_dnorm_integrand γ _]
  refine lintegral_congr fun ξ => ?_
  have hd : ∀ i : Fin 2, ‖𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} f) ξ‖ ^ 2 =
      4 * Real.pi ^ 2 * ξ i ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
    intro i
    have ht : (inner ℝ · (EuclideanSpace.single i (1 : ℝ)) : Plane → ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ))).hasTemperateGrowth
    have hin : inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) = ξ i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht, hin, norm_smul, norm_smul]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    rw [← sq_abs (ξ i)]
    ring
  have hsum : ∑ i : Fin 2, ‖𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} f) ξ‖ₑ ^ 2 =
      ENNReal.ofReal (4 * Real.pi ^ 2) * ‖ξ‖ₑ ^ 2 * ‖𝓕 f ξ‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hn : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sq_abs]
    rw [Fin.sum_univ_two, hd, hd, hn]
    ring
  have hpow : ‖ξ‖ₑ ^ (2 * (1 + γ)) = ‖ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (2 * γ) := by
    rw [mul_add, mul_one, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith),
      ENNReal.rpow_two]
  rw [← Finset.mul_sum, hsum, hpow]
  ring

/-- The norm of `Ḣ^{1+γ}` of a sum with bounded overlap, for Schwartz functions. -/
private theorem exists_hom_sum_le {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ γ ∈ Icc b (1 - b), ∀ (n N : ℕ) (g : Fin n → 𝓢(Plane, ℂ))
      (S : Fin n → Set Plane), (∀ j, IsCompact (S j)) → (∀ j, tsupport (g j) ⊆ S j) →
      (∀ z, {j | z ∈ S j}.ncard ≤ N) → ∀ c : Fin n → ℂ,
      ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 (∑ j, c j • g j) ξ‖ₑ ^ 2 ≤
        K * N * ∑ j, ‖c j‖ₑ ^ 2 *
          ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 (g j) ξ‖ₑ ^ 2 := by
  obtain ⟨A, B, hA0, hA, hB, h⟩ := exists_gag_bounds hb
  refine ⟨A⁻¹ * B * 2, ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hA0) hB)
    (by norm_num), fun γ hγ n N g S hSc hS hN c => ?_⟩
  have hγ0 : 0 ≤ γ := (hb.trans_le hγ.1).le
  have hcs : ∀ (j) (v : Plane), HasCompactSupport (⇑(∂_{v} (g j) : 𝓢(Plane, ℂ))) := fun j v =>
    HasCompactSupport.of_support_subset_isCompact (hSc j)
      ((subset_tsupport _).trans ((tsupport_lineDerivOp_subset v (g j)).trans (hS j)))
  set P : ℝ≥0∞ := ENNReal.ofReal (4 * Real.pi ^ 2) with hP
  have hP0 : P ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hPt : P ≠ ∞ := ENNReal.ofReal_ne_top
  set D : 𝓢(Plane, ℂ) → ℝ≥0∞ := fun f => ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 f ξ‖ₑ ^ 2 with hD
  have hderiv : ∀ v : Plane, ∂_{v} (∑ j, c j • g j) = ∑ j, c j • ∂_{v} (g j) := by
    intro v
    change lineDerivOpCLM ℂ 𝓢(Plane, ℂ) v (∑ j, c j • g j) =
      ∑ j, c j • lineDerivOpCLM ℂ 𝓢(Plane, ℂ) v (g j)
    simp [map_sum, map_smul]
  have hone : ∀ i : Fin 2,
      A * dnorm γ (∂_{EuclideanSpace.single i (1 : ℝ)} (∑ j, c j • g j)) ≤
        (2 * N : ℕ) * (B * ∑ j, ‖c j‖ₑ ^ 2 *
          dnorm γ (∂_{EuclideanSpace.single i (1 : ℝ)} (g j))) := by
    intro i
    set v : Plane := EuclideanSpace.single i (1 : ℝ) with hv
    have hcsum : HasCompactSupport (∑ j, c j • ∂_{v} (g j) : 𝓢(Plane, ℂ)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_iUnion fun j => hSc j) fun x hx => ?_
      by_contra hxS
      refine hx ?_
      rw [sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : (∂_{v} (g j)) x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hxS (mem_iUnion.mpr ⟨j, hS j (tsupport_lineDerivOp_subset v (g j) hm)⟩)
      rw [smul_apply, this, smul_zero]
    rw [hderiv]
    refine ((h γ hγ _ hcsum).1).trans ?_
    refine (gag_sum_le (fun j => ∂_{v} (g j)) S
      (fun j => (tsupport_lineDerivOp_subset v (g j)).trans (hS j)) hN c).trans ?_
    refine mul_le_mul_right ?_ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (h γ hγ _ (hcs j v)).2 _
  have htot : A * (P * D (∑ j, c j • g j)) ≤
      (2 * N : ℕ) * (B * (P * ∑ j, ‖c j‖ₑ ^ 2 * D (g j))) := by
    have h1 : ∀ f, P * D f = ∑ i : Fin 2, dnorm γ (∂_{EuclideanSpace.single i (1 : ℝ)} f) :=
      fun f => four_pi_sq_mul_hom hγ0 f
    have h2 : P * ∑ j, ‖c j‖ₑ ^ 2 * D (g j) =
        ∑ i : Fin 2, ∑ j, ‖c j‖ₑ ^ 2 * dnorm γ (∂_{EuclideanSpace.single i (1 : ℝ)} (g j)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, h1, Finset.mul_sum]
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hone i
  have hcancel : A * D (∑ j, c j • g j) ≤
      (2 * N : ℕ) * (B * ∑ j, ‖c j‖ₑ ^ 2 * D (g j)) := by
    refine (ENNReal.mul_le_mul_iff_right hP0 hPt).mp ?_
    refine le_trans (le_of_eq (by ring)) (htot.trans (le_of_eq (by ring)))
  have := mul_le_mul_right hcancel A⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 hA, one_mul] at this
  refine this.trans (le_of_eq ?_)
  push_cast
  ring

private theorem rpow_weight_le {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ξ : Plane) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 + γ)) ≤ 4 * (1 + ‖ξ‖ₑ ^ (2 * (1 + γ))) ∧
      1 + ‖ξ‖ₑ ^ (2 * (1 + γ)) ≤ 2 * ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 + γ)) := by
  set a : ℝ := ‖ξ‖ ^ 2 with ha
  have ha0 : 0 ≤ a := sq_nonneg _
  have hpow : ‖ξ‖ₑ ^ (2 * (1 + γ)) = ENNReal.ofReal (a ^ (1 + γ)) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  have hx0 : 0 ≤ a ^ (1 + γ) := Real.rpow_nonneg ha0 _
  have h4 : (2 : ℝ) ^ (1 + γ) ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two
      (show 1 + γ ≤ 2 by linarith)).trans_eq ?_
    rw [Real.rpow_two]
    norm_num
  have hup : (1 + a) ^ (1 + γ) ≤ 4 * (1 + a ^ (1 + γ)) := by
    have hle : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → x ≤ y → (x + y) ^ (1 + γ) ≤ 4 * y ^ (1 + γ) := by
      intro x hx y hy hxy
      refine (Real.rpow_le_rpow (add_nonneg hx hy) (show x + y ≤ 2 * y by linarith)
        (by linarith)).trans ?_
      rw [Real.mul_rpow zero_le_two hy]
      exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hy _)
    rcases le_total a 1 with h | h
    · have := hle a ha0 1 zero_le_one h
      rw [Real.one_rpow, add_comm] at this
      linarith
    · have := hle 1 zero_le_one a ha0 h
      linarith
  have hlo1 : 1 ≤ (1 + a) ^ (1 + γ) := Real.one_le_rpow (by linarith) (by linarith)
  have hlo2 : a ^ (1 + γ) ≤ (1 + a) ^ (1 + γ) := Real.rpow_le_rpow ha0 (by linarith) (by linarith)
  rw [hpow, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hx0]
  constructor
  · rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hup
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The overlap bound of the proof of Lemma 4.4**: functions with norm at most one in `Ḣ^{1+γ}`,
resp. `H^{1+γ}`, such that no point lies in more than `N` supports: the square norm of `Σ t_j F_j`
is at most `C N |t|²`. -/
theorem exists_sobolev_sum_le (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ γ ∈ Icc b (1 - b), ∀ (n N : ℕ) (F : Fin n → Plane → ℝ),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) → (∀ j, HasCompactSupport (F j)) →
      (∀ z, {j | z ∈ tsupport (F j)}.ncard ≤ N) → ∀ t : Fin n → ℝ,
      ((∀ j, homSobolevSq (1 + γ) (F j) ≤ 1) →
        homSobolevSq (1 + γ) (fun x => ∑ j, t j * F j x) ≤
          ENNReal.ofReal (K * N * ∑ j, t j ^ 2)) ∧
      ((∀ j, sobolevSq (1 + γ) (F j) ≤ 1) →
        sobolevSq (1 + γ) (fun x => ∑ j, t j * F j x) ≤
          ENNReal.ofReal (K * N * ∑ j, t j ^ 2)) := by
  obtain ⟨K, hK, hhom⟩ := exists_hom_sum_le hb
  set K' : ℝ≥0∞ := 4 * (max K 1) * 2 with hK'
  have hK't : K' ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (max_lt hK.lt_top ENNReal.one_lt_top).ne)
      (by norm_num)
  refine ⟨K'.toReal + 1, by positivity, fun γ hγ n N F hF hFc hN t => ?_⟩
  have hγ0 : 0 ≤ γ := (hb.trans_le hγ.1).le
  have hγ1 : γ ≤ 1 := hγ.2.trans (by linarith)
  have hfs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealLI ∘ F j) := fun j =>
    Complex.ofRealLI.toContinuousLinearMap.contDiff.comp (hF j)
  have hfc : ∀ j, HasCompactSupport (Complex.ofRealLI ∘ F j) := fun j =>
    (hFc j).comp_left (map_zero _)
  set g : Fin n → 𝓢(Plane, ℂ) := fun j => (hfc j).toSchwartzMap (hfs j) with hg
  set c : Fin n → ℂ := fun j => (t j : ℂ) with hc
  have hsupp : ∀ j, tsupport (g j) ⊆ tsupport (F j) := fun j =>
    closure_mono (Function.support_comp_subset (map_zero Complex.ofRealLI) (F j))
  have hFg : ∀ j, (fun x => (F j x : ℂ)) = g j := fun j => rfl
  have hsum : (fun x => ((∑ j, t j * F j x : ℝ) : ℂ)) = ⇑(∑ j, c j • g j) := by
    funext x
    rw [sum_apply]
    push_cast
    rfl
  have hF4 : ∀ (s : ℝ) (j), ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖𝓕 (fun x => (F j x : ℂ)) ξ‖ₑ ^ 2 = sobolevSq s (F j) := fun s j => rfl
  have hco : ∀ (f : 𝓢(Plane, ℂ)) ξ, 𝓕 (⇑f) ξ = 𝓕 f ξ := fun f ξ => by
    rw [SchwartzMap.fourier_coe]
  have hhomF : ∀ j, homSobolevSq (1 + γ) (F j) =
      ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 (g j) ξ‖ₑ ^ 2 := by
    intro j
    unfold homSobolevSq
    simp_rw [hFg j, hco]
  have hhomS : homSobolevSq (1 + γ) (fun x => ∑ j, t j * F j x) =
      ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 (∑ j, c j • g j) ξ‖ₑ ^ 2 := by
    unfold homSobolevSq
    simp_rw [hsum, hco]
  have hcn : ∀ j, ‖c j‖ₑ ^ 2 = ENNReal.ofReal (t j ^ 2) := by
    intro j
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hc]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hfinal : ∀ X : ℝ≥0∞, X ≤ K' * N * ∑ j, ENNReal.ofReal (t j ^ 2) →
      X ≤ ENNReal.ofReal ((K'.toReal + 1) * N * ∑ j, t j ^ 2) := by
    intro X hX
    refine hX.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
    refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
    conv_lhs => rw [← ENNReal.ofReal_toReal hK't]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hKK' : K ≤ K' := by
    refine (le_max_left K 1).trans ?_
    rw [hK', mul_comm 4, mul_assoc]
    exact le_mul_of_one_le_right' (by norm_num)
  have hhomsum := hhom γ hγ n N g (fun j => tsupport (F j)) hFc hsupp hN c
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · refine hfinal _ ?_
    rw [hhomS]
    refine hhomsum.trans (mul_le_mul' (mul_le_mul' hKK' le_rfl)
      (Finset.sum_le_sum fun j _ => ?_))
    rw [hcn]
    refine (mul_le_mul_right ((hhomF j).symm.le.trans (h1 j)) _).trans_eq (mul_one _)
  · refine hfinal _ ?_
    set L : 𝓢(Plane, ℂ) → ℝ≥0∞ := fun f => ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 with hL
    set D : 𝓢(Plane, ℂ) → ℝ≥0∞ :=
      fun f => ∫⁻ ξ, ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 f ξ‖ₑ ^ 2 with hD
    have hmL : ∀ f : 𝓢(Plane, ℂ), Measurable fun ξ => ‖𝓕 f ξ‖ₑ ^ 2 := fun f =>
      (𝓕 f).continuous.measurable.enorm.pow_const 2
    have hmD : ∀ f : 𝓢(Plane, ℂ),
        Measurable fun ξ : Plane => ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 f ξ‖ₑ ^ 2 := fun f =>
      measurable_dnorm_integrand (1 + γ) f
    have hsplit : ∀ f : 𝓢(Plane, ℂ), ∫⁻ ξ, (1 + ‖ξ‖ₑ ^ (2 * (1 + γ))) * ‖𝓕 f ξ‖ₑ ^ 2 =
        L f + D f := by
      intro f
      rw [← lintegral_add_left (hmL f)]
      exact lintegral_congr fun ξ => by rw [add_mul, one_mul]
    have hup : sobolevSq (1 + γ) (fun x => ∑ j, t j * F j x) ≤
        4 * (L (∑ j, c j • g j) + D (∑ j, c j • g j)) := by
      unfold sobolevSq
      simp_rw [hsum, hco]
      rw [← hsplit, ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun ξ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (rpow_weight_le hγ0 hγ1 ξ).1 _
    have hlow : ∀ j, L (g j) + D (g j) ≤ 2 := by
      intro j
      have h2 : L (g j) + D (g j) ≤ 2 * sobolevSq (1 + γ) (F j) := by
        rw [← hsplit]
        unfold sobolevSq
        simp_rw [hFg j, hco]
        rw [← lintegral_const_mul' _ _ (by norm_num)]
        refine lintegral_mono fun ξ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_left (rpow_weight_le hγ0 hγ1 ξ).2 _
      exact h2.trans ((mul_le_mul_right (h1 j) _).trans_eq (mul_one _))
    have hL2 : L (∑ j, c j • g j) ≤ N * ∑ j, ‖c j‖ₑ ^ 2 * L (g j) := by
      simp only [hL, lintegral_enorm_sq_fourier]
      exact l2_sum_le g (fun j => tsupport (F j)) hsupp hN c
    have hsumle : L (∑ j, c j • g j) + D (∑ j, c j • g j) ≤
        max K 1 * N * ∑ j, ‖c j‖ₑ ^ 2 * (L (g j) + D (g j)) := by
      have e : max K 1 * N * ∑ j, ‖c j‖ₑ ^ 2 * (L (g j) + D (g j)) =
          max K 1 * N * (∑ j, ‖c j‖ₑ ^ 2 * L (g j)) +
            max K 1 * N * (∑ j, ‖c j‖ₑ ^ 2 * D (g j)) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        simp_rw [mul_add]
      rw [e]
      refine add_le_add (hL2.trans ?_) (hhomsum.trans ?_)
      · exact mul_le_mul_left (le_mul_of_one_le_left' (le_max_right K 1)) _
      · exact mul_le_mul_left (mul_le_mul_left (le_max_left K 1) _) _
    refine hup.trans ((mul_le_mul_right hsumle _).trans ?_)
    have h3 : ∑ j, ‖c j‖ₑ ^ 2 * (L (g j) + D (g j)) ≤ (∑ j, ENNReal.ofReal (t j ^ 2)) * 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by
        rw [hcn]
        exact mul_le_mul_right (hlow j) _
    refine (mul_le_mul_right (mul_le_mul_right h3 _) _).trans (le_of_eq ?_)
    rw [hK']
    ring

end PlanarASD.Decay
