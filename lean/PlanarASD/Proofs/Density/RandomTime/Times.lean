module

public import PlanarASD.Defs.RandomTime
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # The random times

The laws of the times of §12.3: integrals against an exponential
time and a sum of independent times, the mean, and the lower bound of the proof of Lemma 12.9 for
the density of `ϑ + ϑ'` on `[1/9, 4]`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD.RandomTime

theorem isProbabilityMeasure_expTime {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (expTime r) := by
  have := isProbabilityMeasure_expMeasure hr
  exact ⟨by rw [expTime, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem isProbabilityMeasure_timeFrom (k m : ℕ) : IsProbabilityMeasure (timeFrom k m) := by
  induction m generalizing k with
  | zero => rw [timeFrom]; infer_instance
  | succ m ih =>
    have := ih (k + 1)
    have := isProbabilityMeasure_expTime (r := 4 ^ k) (by positivity)
    rw [timeFrom]
    infer_instance

theorem isProbabilityMeasure_timeLaw (ν : ℝ) : IsProbabilityMeasure (timeLaw ν) :=
  isProbabilityMeasure_timeFrom _ _

/-- The integral against an exponential time. -/
theorem lintegral_expTime (r : ℝ) {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂(expTime r) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r * t))) * F t.toNNReal := by
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hF' : Measurable fun t : ℝ => F t.toNNReal := hF.comp measurable_real_toNNReal
  rw [expTime, lintegral_map hF measurable_real_toNNReal]
  change ∫⁻ t, F t.toNNReal ∂(volume.withDensity (exponentialPDF r)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hF', ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · rw [Pi.mul_apply, exponentialPDF_of_neg h, zero_mul,
      indicator_of_notMem (show t ∉ Ioi 0 from not_lt.2 h.le)]
  · rw [Pi.mul_apply, exponentialPDF_of_nonneg h.le, indicator_of_mem (show t ∈ Ioi 0 from h)]

/-- The integral against the sum of two independent times. -/
theorem lintegral_conv {θ θ' : Measure ℝ≥0} [SFinite θ] [SFinite θ'] {F : ℝ≥0 → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ t, F t ∂(θ.conv θ') = ∫⁻ s, ∫⁻ t, F (s + t) ∂θ' ∂θ :=
  Measure.lintegral_conv hF

theorem expTime_zero {r : ℝ} : expTime r {0} = 0 := by
  have h := lintegral_expTime r (F := ({0} : Set ℝ≥0).indicator 1)
    (measurable_one.indicator (measurableSet_singleton 0))
  rw [lintegral_indicator_one (measurableSet_singleton 0)] at h
  rw [h, setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0), lintegral_zero]
  intro t ht
  have h1 : t.toNNReal ≠ 0 := (Real.toNNReal_pos.2 ht).ne'
  simp [h1]

theorem conv_zero_left {θ θ' : Measure ℝ≥0} [SFinite θ] [SFinite θ'] (h : θ {0} = 0) :
    (θ.conv θ') {0} = 0 := by
  have h0 := lintegral_conv (θ := θ) (θ' := θ') (F := ({0} : Set ℝ≥0).indicator 1)
    (measurable_one.indicator (measurableSet_singleton 0))
  rw [lintegral_indicator_one (measurableSet_singleton 0)] at h0
  rw [h0]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have h1 : ∀ᵐ s ∂θ, s ∉ ({0} : Set ℝ≥0) := measure_eq_zero_iff_ae_notMem.1 h
  filter_upwards [h1] with s hs
  refine (lintegral_congr fun t => ?_).trans lintegral_zero
  refine indicator_of_notMem (fun h2 => hs ?_) _
  exact (add_eq_zero.1 (mem_singleton_iff.1 h2)).1

theorem timeFrom_zero (k m : ℕ) : timeFrom k (m + 1) {0} = 0 := by
  have := isProbabilityMeasure_timeFrom (k + 1) m
  have := isProbabilityMeasure_expTime (r := 4 ^ k) (by positivity)
  rw [timeFrom]
  exact conv_zero_left expTime_zero

theorem timeLaw_zero (ν : ℝ) : timeLaw ν {0} = 0 := timeFrom_zero _ _

/-- The mean of an exponential time. -/
theorem lintegral_id_expTime {r : ℝ} (hr : 0 < r) :
    ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂(expTime r) = ENNReal.ofReal r⁻¹ := by
  rw [lintegral_expTime r measurable_coe_nnreal_ennreal]
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hr
  norm_num at h1
  have hi : Integrable (fun t : ℝ => t * Real.exp (-(r * t))) (volume.restrict (Ioi 0)) := by
    by_contra h
    rw [integral_undef h] at h1
    have : 0 < (r ^ 2)⁻¹ := by positivity
    linarith
  calc _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (r * (t * Real.exp (-(r * t)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht' : 0 < t := ht
        change ENNReal.ofReal _ * ENNReal.ofReal t = _
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), r * (t * Real.exp (-(r * t)))) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hi.const_mul r)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht' : 0 < t := ht
        positivity
    _ = _ := by
        rw [integral_const_mul, h1]
        congr 1
        field_simp

theorem lintegral_id_timeFrom (k m : ℕ) :
    ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂(timeFrom k m) ≤ ENNReal.ofReal (4 / 3 * ((4 : ℝ) ^ k)⁻¹) := by
  induction m generalizing k with
  | zero =>
    rw [timeFrom, lintegral_dirac' _ measurable_coe_nnreal_ennreal]
    simp
  | succ m ih =>
    have := isProbabilityMeasure_timeFrom (k + 1) m
    have := isProbabilityMeasure_expTime (r := 4 ^ k) (by positivity)
    rw [timeFrom, lintegral_conv measurable_coe_nnreal_ennreal]
    simp only [ENNReal.coe_add]
    have h1 : ∀ s : ℝ≥0, ∫⁻ t : ℝ≥0, ((s : ℝ≥0∞) + t) ∂(timeFrom (k + 1) m) =
        s + ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂(timeFrom (k + 1) m) := fun s => by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    simp only [h1]
    rw [lintegral_add_left measurable_coe_nnreal_ennreal, lintegral_const, measure_univ, mul_one,
      lintegral_id_expTime (by positivity)]
    refine (add_le_add le_rfl (ih (k + 1))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [pow_succ]
    field_simp
    norm_num

/-- If both terms are small, the sum is small. -/
theorem conv_Iic_ge {θ θ' : Measure ℝ≥0} [SFinite θ] [SFinite θ'] (a b : ℝ≥0) :
    θ (Iic a) * θ' (Iic b) ≤ (θ.conv θ') (Iic (a + b)) := by
  have e : (θ.conv θ') (Iic (a + b)) =
      ∫⁻ s, ∫⁻ t, (Iic (a + b)).indicator 1 (s + t) ∂θ' ∂θ := by
    rw [← lintegral_indicator_one measurableSet_Iic,
      lintegral_conv (measurable_one.indicator measurableSet_Iic)]
  rw [e]
  calc θ (Iic a) * θ' (Iic b) = ∫⁻ s, (Iic a).indicator (fun _ => θ' (Iic b)) s ∂θ := by
        rw [lintegral_indicator_const measurableSet_Iic, mul_comm]
    _ ≤ _ := by
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ Iic a
        · rw [indicator_of_mem hs, ← lintegral_indicator_one measurableSet_Iic]
          refine lintegral_mono fun t => ?_
          by_cases ht : t ∈ Iic b
          · have : s + t ∈ Iic (a + b) := add_le_add hs ht
            rw [indicator_of_mem ht, indicator_of_mem this]
            rfl
          · rw [indicator_of_notMem ht]
            exact zero_le
        · rw [indicator_of_notMem hs]
          exact zero_le

theorem expTime_Iic_pos {r : ℝ} (hr : 0 < r) {a : ℝ≥0} (ha : 0 < a) : 0 < expTime r (Iic a) := by
  have := isProbabilityMeasure_expMeasure hr
  have h1 : expTime r (Iic a) = expMeasure r (Iic (a : ℝ)) := by
    rw [expTime, Measure.map_apply measurable_real_toNNReal measurableSet_Iic]
    congr 1
    ext t
    exact Real.toNNReal_le_iff_le_coe
  have h2 := cdf_expMeasure_eq hr a
  rw [cdf_eq_real, ite_eq_left a.coe_nonneg] at h2
  rw [h1, pos_iff_ne_zero]
  intro h3
  rw [Measure.real, h3, ENNReal.toReal_zero] at h2
  have h4 : Real.exp (-(r * a)) < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < r * (a : ℝ) := mul_pos hr ha
    linarith)
  linarith

private theorem lower_step {k : ℕ} {b : ℝ≥0} (h : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ m,
    c ≤ timeFrom (k + 1) m (Iic b)) {a : ℝ≥0} (ha : 0 < a) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ m, c ≤ timeFrom k m (Iic (a + b)) := by
  obtain ⟨c, hc, h⟩ := h
  have he := expTime_Iic_pos (r := 4 ^ k) (by positivity) ha
  have := isProbabilityMeasure_expTime (r := 4 ^ k) (by positivity)
  refine ⟨expTime (4 ^ k) (Iic a) * c, ENNReal.mul_pos he.ne' hc.ne', fun m => ?_⟩
  cases m with
  | zero =>
    have h0 := h 0
    rw [timeFrom] at h0 ⊢
    have h1 : Measure.dirac (0 : ℝ≥0) (Iic (a + b)) = 1 := by simp
    rw [h1]
    exact mul_le_one' prob_le_one (h0.trans prob_le_one)
  | succ m =>
    have := isProbabilityMeasure_timeFrom (k + 1) m
    rw [timeFrom]
    exact (mul_le_mul_right (h m) _).trans (conv_Iic_ge a b)

/-- The short terms are small with a probability that does not depend on their number, proof of
Lemma 12.9. -/
theorem exists_timeFrom_one : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ m, c ≤ timeFrom 1 m (Iic (5 / 108)) := by
  have h4 : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ m, c ≤ timeFrom 4 m (Iic (2 / 108)) := by
    refine ⟨2⁻¹, by simp, fun m => ?_⟩
    have := isProbabilityMeasure_timeFrom 4 m
    have h1 := (mul_meas_ge_le_lintegral₀ (μ := timeFrom 4 m)
      measurable_coe_nnreal_ennreal.aemeasurable ((2 / 108 : ℝ≥0) : ℝ≥0∞)).trans
      (lintegral_id_timeFrom 4 m)
    have h2 : timeFrom 4 m {t : ℝ≥0 | ((2 / 108 : ℝ≥0) : ℝ≥0∞) ≤ t} ≤ 2⁻¹ := by
      have h3 : ENNReal.ofReal (4 / 3 * ((4 : ℝ) ^ 4)⁻¹) ≤ ((2 / 108 : ℝ≥0) : ℝ≥0∞) * 2⁻¹ := by
        have e : ((2 / 108 : ℝ≥0) : ℝ≥0∞) * 2⁻¹ = ENNReal.ofReal (1 / 108) := by
          rw [ENNReal.ofReal, ← ENNReal.coe_two, ← ENNReal.coe_inv two_ne_zero, ← ENNReal.coe_mul]
          congr 1
          rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by norm_num)]
          push_cast
          norm_num
        rw [e]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      refine (ENNReal.mul_le_mul_iff_right (a := ((2 / 108 : ℝ≥0) : ℝ≥0∞)) ?_
        ENNReal.coe_ne_top).1 (h1.trans h3)
      exact ENNReal.coe_ne_zero.2 (by positivity)
    have h5 : (Iic (2 / 108 : ℝ≥0))ᶜ ⊆ {t : ℝ≥0 | ((2 / 108 : ℝ≥0) : ℝ≥0∞) ≤ t} := by
      intro t ht
      exact ENNReal.coe_le_coe.2 (not_le.1 ht).le
    have h6 := prob_add_prob_compl (μ := timeFrom 4 m) (measurableSet_Iic (a := (2 / 108 : ℝ≥0)))
    have h7 := (measure_mono h5).trans h2
    by_contra h8
    have h9 := ENNReal.add_lt_add_of_lt_of_le (by simp [measure_ne_top])
      (not_le.1 h8) h7
    rw [h6, ENNReal.inv_two_add_inv_two] at h9
    exact lt_irrefl _ h9
  have h3 := lower_step h4 (a := 1 / 108) (by positivity)
  have h2 := lower_step h3 (a := 1 / 108) (by positivity)
  have h1 := lower_step h2 (a := 1 / 108) (by positivity)
  have e : (1 / 108 + (1 / 108 + (1 / 108 + 2 / 108)) : ℝ≥0) = 5 / 108 := by
    rw [← NNReal.coe_inj]; push_cast; norm_num
  rwa [e] at h1

/-- The density of `ϑ + ϑ'` is bounded from below on `[1/9, 4]`, proof of Lemma 12.9. -/
theorem lintegral_Icc_le : ∃ C : ℝ, 0 < C ∧ ∀ (ν : ℝ) (F : ℝ≥0 → ℝ≥0∞), Measurable F →
    ∫⁻ s in Icc (1 / 9 : ℝ) 4, F s.toNNReal ≤
      ENNReal.ofReal C * ∫⁻ t, F t ∂((timeLaw ν).conv (timeLaw ν)) := by
  obtain ⟨c, hc, h⟩ := exists_timeFrom_one
  have he := expTime_Iic_pos (r := 4 ^ 0) (by positivity) (a := 1 / 108) (by positivity)
  set c' := c * (expTime (4 ^ 0) (Iic (1 / 108)) * c) with hc'
  have hc'0 : c' ≠ 0 := (ENNReal.mul_pos hc.ne' (ENNReal.mul_pos he.ne' hc.ne').ne').ne'
  have hp := isProbabilityMeasure_expTime (r := 4 ^ 0) (by positivity)
  have hc1 : c ≤ 1 := by
    have := isProbabilityMeasure_timeFrom 1 0
    exact (h 0).trans prob_le_one
  have hc't : c' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (mul_le_one' hc1 (mul_le_one' prob_le_one hc1))
  have hinv : (0 : ℝ) < c'.toReal := ENNReal.toReal_pos hc'0 hc't
  refine ⟨Real.exp 4 * c'.toReal⁻¹, by positivity, fun ν F hF => ?_⟩
  set m := sInf {n : ℕ | (4 : ℝ)⁻¹ ^ n ≤ ν} with hm
  have hA := isProbabilityMeasure_timeFrom 1 m
  have hθ := isProbabilityMeasure_timeLaw ν
  have hZ : c' ≤ (timeFrom 1 m).conv (timeLaw ν) (Iic (1 / 9)) := by
    have h1 := conv_Iic_ge (θ := timeFrom 1 m) (θ' := timeLaw ν) (5 / 108) (1 / 108 + 5 / 108)
    have h2 := conv_Iic_ge (θ := expTime (4 ^ 0)) (θ' := timeFrom 1 m) (1 / 108) (5 / 108)
    have h3 : c' ≤ timeFrom 1 m (Iic (5 / 108)) * timeLaw ν (Iic (1 / 108 + 5 / 108)) :=
      mul_le_mul' (h m) ((mul_le_mul_right (h m) _).trans h2)
    refine (h3.trans h1).trans (measure_mono (Iic_subset_Iic.2 ?_))
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have e1 : (timeLaw ν).conv (timeLaw ν) =
      (expTime (4 ^ 0)).conv ((timeFrom 1 m).conv (timeLaw ν)) := by
    rw [← Measure.conv_assoc]
    rfl
  rw [e1, lintegral_conv hF, lintegral_expTime _ (Measurable.lintegral_prod_right'
    (f := fun q : ℝ≥0 × ℝ≥0 => F (q.1 + q.2)) (hF.comp measurable_add))]
  set Z := (timeFrom 1 m).conv (timeLaw ν) with hZdef
  have hFm : Measurable fun q : ℝ × ℝ≥0 => F (q.1.toNNReal + q.2) :=
    hF.comp ((measurable_real_toNNReal.comp measurable_fst).add measurable_snd)
  have hem : Measurable fun t : ℝ => ENNReal.ofReal (4 ^ 0 * Real.exp (-(4 ^ 0 * t))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  -- the lower bound for one value of `Z`
  have hlow : ∀ z : ℝ≥0, z ≤ 1 / 9 → ENNReal.ofReal (Real.exp (-4)) *
      ∫⁻ s in Icc (1 / 9 : ℝ) 4, F s.toNNReal ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (4 ^ 0 * Real.exp (-(4 ^ 0 * t))) *
          F (t.toNNReal + z) := by
    intro z hz
    have hz' : (z : ℝ) ≤ 1 / 9 := by exact_mod_cast hz
    have h1 := (measurePreserving_add_right volume (z : ℝ)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (z : ℝ)) (fun s => F s.toNNReal) (Ioc (1 / 9 : ℝ) 4)
    have e2 : ∫⁻ s in Icc (1 / 9 : ℝ) 4, F s.toNNReal = ∫⁻ s in Ioc (1 / 9 : ℝ) 4, F s.toNNReal :=
      setLIntegral_congr Ioc_ae_eq_Icc.symm
    rw [e2, ← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsub : (fun s => s + (z : ℝ)) ⁻¹' Ioc (1 / 9 : ℝ) 4 ⊆ Ioi 0 := fun s hs => by
      have : 1 / 9 < s + z := hs.1
      exact (show (0 : ℝ) < s by linarith)
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine setLIntegral_mono' ((measurable_add_const _) measurableSet_Ioc) fun s hs => ?_
    have hs0 : 0 < s := hsub hs
    have hs4 : s + z ≤ 4 := hs.2
    have e3 : (s + (z : ℝ)).toNNReal = s.toNNReal + z := by
      rw [Real.toNNReal_add hs0.le z.coe_nonneg, Real.toNNReal_coe]
    rw [e3]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [pow_zero, one_mul, one_mul]
    exact Real.exp_le_exp.2 (by linarith [z.coe_nonneg])
  have hmain : ENNReal.ofReal (Real.exp (-4)) * (∫⁻ s in Icc (1 / 9 : ℝ) 4, F s.toNNReal) * c' ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (4 ^ 0 * Real.exp (-(4 ^ 0 * t))) *
        ∫⁻ z, F (t.toNNReal + z) ∂Z := by
    have e4 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (4 ^ 0 * Real.exp (-(4 ^ 0 * t))) *
        ∫⁻ z, F (t.toNNReal + z) ∂Z = ∫⁻ z, (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (4 ^ 0 * Real.exp (-(4 ^ 0 * t))) * F (t.toNNReal + z)) ∂Z := by
      rw [lintegral_lintegral_swap ((hem.comp measurable_snd).mul
        (hFm.comp measurable_swap)).aemeasurable]
      refine lintegral_congr fun t => ?_
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    rw [e4]
    calc _ ≤ ENNReal.ofReal (Real.exp (-4)) * (∫⁻ s in Icc (1 / 9 : ℝ) 4, F s.toNNReal) *
          Z (Iic (1 / 9)) := mul_le_mul_right hZ _
      _ = ∫⁻ _ in Iic (1 / 9 : ℝ≥0), ENNReal.ofReal (Real.exp (-4)) *
          (∫⁻ s in Icc (1 / 9 : ℝ) 4, F s.toNNReal) ∂Z := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ z in Iic (1 / 9 : ℝ≥0), (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (4 ^ 0 * Real.exp (-(4 ^ 0 * t))) * F (t.toNNReal + z)) ∂Z :=
          setLIntegral_mono' measurableSet_Iic fun z hz => hlow z hz
      _ ≤ _ := setLIntegral_le_lintegral _ _
  calc ∫⁻ s in Icc (1 / 9 : ℝ) 4, F s.toNNReal
      = ENNReal.ofReal (Real.exp 4 * c'.toReal⁻¹) * (ENNReal.ofReal (Real.exp (-4)) *
          (∫⁻ s in Icc (1 / 9 : ℝ) 4, F s.toNNReal) * c') := by
        nth_rw 2 [← ENNReal.ofReal_toReal hc't]
        rw [mul_comm (ENNReal.ofReal (Real.exp (-4))), mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm,
          ← ENNReal.ofReal_mul (by positivity)]
        have : Real.exp 4 * c'.toReal⁻¹ * (Real.exp (-4) * c'.toReal) = 1 := by
          rw [Real.exp_neg]
          field_simp
        rw [this, ENNReal.ofReal_one, mul_one]
    _ ≤ _ := mul_le_mul_right hmain _

end PlanarASD.RandomTime
