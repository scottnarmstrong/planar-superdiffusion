module

public import PlanarASD.Proofs.PDE.Means.H1Slices
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The fractional energy on lines through the `L²` norms of the increments, and the inclusion
`H¹ ⊂ H^s` on lines (proof of Proposition 9.2). -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarASD.Means

/-- The integral of the squared increment of length `τ` in the first variable. -/
@[expose] noncomputable def incr (a l : ℝ) (J : Set ℝ) (f : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ≥0∞ :=
  ∫⁻ q in Ioo a (a + l - τ) ×ˢ J, ENNReal.ofReal (|f (q.1 + τ, q.2) - f q| ^ 2)

/-- A symmetric kernel which vanishes on the diagonal, on one line. -/
lemma lintegral_symm_line {a l p : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ x in Ioo a (a + l), ∫⁻ x' in Ioo a (a + l),
        ENNReal.ofReal (|g x - g x'| ^ 2 / |x - x'| ^ p) =
      2 * ∫⁻ τ in Ioo 0 l, ENNReal.ofReal ((τ ^ p)⁻¹) *
        ∫⁻ x in Ioo a (a + l - τ), ENNReal.ofReal (|g (x + τ) - g x| ^ 2) := by
  set I := Ioo a (a + l) with hI
  set K : ℝ → ℝ → ℝ≥0∞ := fun x x' => ENNReal.ofReal (|g x - g x'| ^ 2 / |x - x'| ^ p) with hK
  have hKm : Measurable (Function.uncurry K) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · exact (continuous_abs.measurable.comp
        ((hg.comp measurable_fst).sub (hg.comp measurable_snd))).pow_const 2
    · exact (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const p
  have hKs : ∀ x x', K x x' = K x' x := by
    intro x x'
    simp only [hK]
    rw [abs_sub_comm (g x), abs_sub_comm x]
  set F : ℝ → ℝ → ℝ≥0∞ := fun x x' => (Ioi x).indicator (K x) x' with hF
  have hFm : Measurable (Function.uncurry F) := by
    have : Function.uncurry F = {z : ℝ × ℝ | z.1 < z.2}.indicator (Function.uncurry K) := by
      funext z
      simp [hF, indicator_apply, Function.uncurry]
    rw [this]
    exact hKm.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hsplit : ∀ x x', K x x' = F x x' + F x' x := by
    intro x x'
    rcases lt_trichotomy x x' with h | h | h
    · simp [hF, h, h.le.not_gt]
    · subst h
      simp [hF, hK]
    · simp [hF, h, h.le.not_gt, hKs x x']
  have h1 : ∫⁻ x in I, ∫⁻ x' in I, K x x' = 2 * ∫⁻ x in I, ∫⁻ x' in I, F x x' := by
    have hsw : ∫⁻ x in I, ∫⁻ x' in I, F x' x = ∫⁻ x in I, ∫⁻ x' in I, F x x' :=
      lintegral_lintegral_swap (f := fun x x' => F x' x)
        (hFm.comp measurable_swap).aemeasurable
    have ha : ∫⁻ x in I, ∫⁻ x' in I, K x x' =
        ∫⁻ x in I, ((∫⁻ x' in I, F x x') + ∫⁻ x' in I, F x' x) := by
      refine lintegral_congr fun x => ?_
      rw [← lintegral_add_left (show Measurable fun x' => F x x' from
        hFm.comp measurable_prodMk_left)]
      exact lintegral_congr fun x' => hsplit x x'
    rw [ha, lintegral_add_left (show Measurable fun x => ∫⁻ x' in I, F x x' from
      hFm.lintegral_prod_right'), hsw, two_mul]
  set G : ℝ → ℝ → ℝ≥0∞ := fun x τ =>
    (Ioo 0 l).indicator (fun τ => (Ioo a (a + l - τ)).indicator
      (fun x => ENNReal.ofReal ((τ ^ p)⁻¹) * ENNReal.ofReal (|g (x + τ) - g x| ^ 2)) x) τ
    with hG
  have hGm : Measurable (Function.uncurry G) := by
    have : Function.uncurry G =
        {z : ℝ × ℝ | (0 < z.2 ∧ z.2 < l) ∧ a < z.1 ∧ z.1 < a + l - z.2}.indicator
          (fun z => ENNReal.ofReal ((z.2 ^ p)⁻¹) *
            ENNReal.ofReal (|g (z.1 + z.2) - g z.1| ^ 2)) := by
      funext z
      simp only [hG, Function.uncurry, indicator_apply, mem_Ioo, mem_ofPred_eq]
      by_cases h1 : 0 < z.2 ∧ z.2 < l <;> by_cases h2 : a < z.1 ∧ z.1 < a + l - z.2 <;>
        simp [h1, h2]
    rw [this]
    refine Measurable.indicator ?_ ?_
    · exact (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const p).inv).mul
        (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
          ((hg.comp (measurable_fst.add measurable_snd)).sub
            (hg.comp measurable_fst))).pow_const 2))
    · exact ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)).inter
          ((measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_fst (measurable_const.sub measurable_snd)))
  have h2 : ∀ x, I.indicator (fun x => ∫⁻ x' in I, F x x') x = ∫⁻ τ, G x τ := by
    intro x
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx, ← lintegral_indicator (show MeasurableSet I from measurableSet_Ioo),
        ← lintegral_add_left_eq_self (fun x' => I.indicator (fun x' => F x x') x') x]
      refine lintegral_congr fun τ => ?_
      have hx1 : a < x := hx.1
      have hx2 : x < a + l := hx.2
      by_cases h : 0 < τ ∧ x + τ < a + l
      · have e1 : x + τ ∈ I := ⟨by linarith [h.1], h.2⟩
        have e2 : τ ∈ Ioo 0 l := ⟨h.1, by linarith [h.2]⟩
        have e3 : x ∈ Ioo a (a + l - τ) := ⟨hx1, by linarith [h.2]⟩
        have e4 : x + τ ∈ Ioi x := lt_add_of_pos_right x h.1
        simp only [hF, hG, indicator_of_mem e1, indicator_of_mem e2, indicator_of_mem e3,
          indicator_of_mem e4, hK]
        rw [show x - (x + τ) = -τ by ring, abs_neg, abs_of_pos h.1, abs_sub_comm,
          div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg h.1.le p))]
      · have l1 : I.indicator (fun x' => F x x') (x + τ) = 0 := by
          by_cases e1 : x + τ ∈ I
          · rw [indicator_of_mem e1]
            refine indicator_of_notMem (fun e4 => h ⟨?_, e1.2⟩) _
            have : x < x + τ := e4
            linarith
          · exact indicator_of_notMem e1 _
        have l2 : G x τ = 0 := by
          simp only [hG]
          by_cases e2 : τ ∈ Ioo 0 l
          · rw [indicator_of_mem e2]
            refine indicator_of_notMem (fun e3 => h ⟨e2.1, ?_⟩) _
            linarith [e3.2]
          · exact indicator_of_notMem e2 _
        rw [l1, l2]
    · rw [indicator_of_notMem hx, eq_comm]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun τ => ?_)
      simp only [hG, Pi.zero_apply]
      by_cases e2 : τ ∈ Ioo 0 l
      · rw [indicator_of_mem e2]
        refine indicator_of_notMem (fun e3 => hx ⟨e3.1, ?_⟩) _
        linarith [e3.2, e2.1]
      · exact indicator_of_notMem e2 _
  have h3 : ∫⁻ x in I, ∫⁻ x' in I, F x x' = ∫⁻ τ, ∫⁻ x, G x τ := by
    rw [← lintegral_indicator (show MeasurableSet I from measurableSet_Ioo), lintegral_congr h2]
    exact lintegral_lintegral_swap hGm.aemeasurable
  have h4 : ∀ τ, ∫⁻ x, G x τ = (Ioo 0 l).indicator (fun τ => ENNReal.ofReal ((τ ^ p)⁻¹) *
      ∫⁻ x in Ioo a (a + l - τ), ENNReal.ofReal (|g (x + τ) - g x| ^ 2)) τ := by
    intro τ
    by_cases e2 : τ ∈ Ioo 0 l
    · rw [indicator_of_mem e2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun x => by simp only [hG, indicator_of_mem e2]
    · rw [indicator_of_notMem e2]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
      simp only [hG, indicator_of_notMem e2, Pi.zero_apply]
  rw [h1, h3, lintegral_congr h4, lintegral_indicator measurableSet_Ioo]

lemma measurable_incr_fixed {f : ℝ × ℝ → ℝ} (hf : Measurable f) (τ : ℝ) :
    Measurable fun q : ℝ × ℝ => ENNReal.ofReal (|f (q.1 + τ, q.2) - f q| ^ 2) :=
  ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
    ((hf.comp ((measurable_fst.add_const τ).prodMk measurable_snd)).sub hf)).pow_const 2)

/-- The energy on the lines of `(a, a+l) × J` through the increments. -/
theorem lintegral_lines_eq {a l p : ℝ} {J : Set ℝ} {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ y in J, ∫⁻ x in Ioo a (a + l), ∫⁻ x' in Ioo a (a + l),
        ENNReal.ofReal (|f (x, y) - f (x', y)| ^ 2 / |x - x'| ^ p) =
      2 * ∫⁻ τ in Ioo 0 l, ENNReal.ofReal ((τ ^ p)⁻¹) * incr a l J f τ := by
  have h1 : ∀ y, ∫⁻ x in Ioo a (a + l), ∫⁻ x' in Ioo a (a + l),
        ENNReal.ofReal (|f (x, y) - f (x', y)| ^ 2 / |x - x'| ^ p) =
      2 * ∫⁻ τ in Ioo 0 l, ENNReal.ofReal ((τ ^ p)⁻¹) *
        ∫⁻ x in Ioo a (a + l - τ), ENNReal.ofReal (|f (x + τ, y) - f (x, y)| ^ 2) := fun y =>
    lintegral_symm_line (g := fun x => f (x, y)) (hf.comp measurable_prodMk_right)
  have hm : Measurable fun z : ℝ × ℝ => ∫⁻ x in Ioo a (a + l - z.2),
      ENNReal.ofReal (|f (x + z.2, z.1) - f (x, z.1)| ^ 2) := by
    have e : (fun z : ℝ × ℝ => ∫⁻ x in Ioo a (a + l - z.2),
          ENNReal.ofReal (|f (x + z.2, z.1) - f (x, z.1)| ^ 2)) =
        fun z => ∫⁻ x, {w : (ℝ × ℝ) × ℝ | a < w.2 ∧ w.2 < a + l - w.1.2}.indicator
          (fun w => ENNReal.ofReal (|f (w.2 + w.1.2, w.1.1) - f (w.2, w.1.1)| ^ 2)) (z, x) := by
      funext z
      rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun x => by simp [indicator_apply]
    rw [e]
    refine Measurable.lintegral_prod_right' (Measurable.indicator ?_ ?_)
    · exact ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
        ((hf.comp ((measurable_snd.add measurable_fst.snd).prodMk measurable_fst.fst)).sub
          (hf.comp (measurable_snd.prodMk measurable_fst.fst)))).pow_const 2)
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst.snd))
  have hm' : Measurable (Function.uncurry fun y τ : ℝ => ENNReal.ofReal ((τ ^ p)⁻¹) *
      ∫⁻ x in Ioo a (a + l - τ), ENNReal.ofReal (|f (x + τ, y) - f (x, y)| ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const p).inv).mul hm
  rw [lintegral_congr h1, lintegral_const_mul' _ _ (by simp),
    lintegral_lintegral_swap hm'.aemeasurable]
  congr 1
  refine lintegral_congr fun τ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [incr, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm]
  exact (measurable_incr_fixed hf τ).aemeasurable

/-- A bound `M τ^q` for the increments gives a bound for the energy on the lines. -/
theorem lintegral_lines_le {a l s M q : ℝ} (hl : 0 < l) (hM : 0 ≤ M) (hq : 2 * s < q)
    {J : Set ℝ} {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (h : ∀ τ ∈ Ioo 0 l, incr a l J f τ ≤ ENNReal.ofReal (M * τ ^ q)) :
    ∫⁻ y in J, ∫⁻ x in Ioo a (a + l), ∫⁻ x' in Ioo a (a + l),
        ENNReal.ofReal (|f (x, y) - f (x', y)| ^ 2 / |x - x'| ^ (1 + 2 * s)) ≤
      ENNReal.ofReal (2 * M * l ^ (q - 2 * s) / (q - 2 * s)) := by
  rw [lintegral_lines_eq hf]
  have hr : -1 < q - 1 - 2 * s := by linarith
  have hint : IntegrableOn (fun τ : ℝ => τ ^ (q - 1 - 2 * s)) (Ioo 0 l) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := l) hr).1
    exact this.mono_set Ioo_subset_Ioc_self
  have hval : ∫ τ in Ioo 0 l, τ ^ (q - 1 - 2 * s) = l ^ (q - 2 * s) / (q - 2 * s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl.le,
      integral_rpow (Or.inl hr), show q - 1 - 2 * s + 1 = q - 2 * s by ring,
      Real.zero_rpow (by linarith : q - 2 * s ≠ 0), sub_zero]
  have hle : ∫⁻ τ in Ioo 0 l, ENNReal.ofReal ((τ ^ (1 + 2 * s))⁻¹) * incr a l J f τ ≤
      ∫⁻ τ in Ioo 0 l, ENNReal.ofReal (M * τ ^ (q - 1 - 2 * s)) := by
    refine setLIntegral_mono' measurableSet_Ioo fun τ hτ => ?_
    refine (mul_le_mul_right (h τ hτ) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg hτ.1.le _))]
    congr 1
    rw [show q - 1 - 2 * s = q - (1 + 2 * s) by ring, Real.rpow_sub hτ.1]
    ring
  refine (mul_le_mul_right hle 2).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul M)
      ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ =>
        mul_nonneg hM (Real.rpow_nonneg hτ.1.le _)),
    integral_const_mul, hval, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-! ### Functions of `H¹` -/

/-- The increments of a function with a line representation. -/
lemma ae_incr_eq {a l : ℝ} {f g : ℝ → ℝ} (h : LineAC a (a + l) f g) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ᵐ x ∂volume.restrict (Ioo a (a + l - τ)), f (x + τ) - f x = ∫ t in x..(x + τ), g t := by
  obtain ⟨c, hc⟩ := h.2
  rw [ae_restrict_iff' measurableSet_Ioo]
  rw [ae_restrict_iff' measurableSet_Ioo] at hc
  have hc' := (measurePreserving_add_right volume τ).quasiMeasurePreserving.ae hc
  filter_upwards [hc, hc'] with x h1 h2 hx
  have m1 : x ∈ Ioo a (a + l) := ⟨hx.1, by linarith [hx.2]⟩
  have m2 : x + τ ∈ Ioo a (a + l) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have haa : a ∈ Icc a (a + l) := ⟨le_rfl, m1.1.le.trans m1.2.le⟩
  rw [h1 m1, h2 m2, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left
      (h.intervalIntegrable haa (Ioo_subset_Icc_self m2))
      (h.intervalIntegrable haa (Ioo_subset_Icc_self m1))]

/-- The Cauchy-Schwarz inequality on a short interval. -/
lemma sq_setIntegral_Ioc_le {g : ℝ → ℝ} {x τ : ℝ} (hτ : 0 ≤ τ)
    (hg : MemLp g 2 (volume.restrict (Ioc x (x + τ)))) :
    (∫ t in Ioc x (x + τ), g t) ^ 2 ≤ τ * ∫ t in Ioc x (x + τ), g t ^ 2 := by
  have hv : volume.real (Ioc x (x + τ)) = τ := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]
    ring
  have hfin : IsFiniteMeasure (volume.restrict (Ioc x (x + τ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hgi : Integrable g (volume.restrict (Ioc x (x + τ))) := hg.integrable (by norm_num)
  have h2 := hg.integrable_sq
  set I := ∫ t in Ioc x (x + τ), g t with hI
  rcases eq_or_lt_of_le hτ with h0 | h0
  · simp [hI, ← h0]
  have key : 0 ≤ ∫ t in Ioc x (x + τ), (τ * g t - I) ^ 2 := integral_nonneg fun t => sq_nonneg _
  have e : ∫ t in Ioc x (x + τ), (τ * g t - I) ^ 2 =
      τ * (τ * (∫ t in Ioc x (x + τ), g t ^ 2) - I ^ 2) := by
    have : (fun t => (τ * g t - I) ^ 2) =
        fun t => τ ^ 2 * g t ^ 2 - 2 * τ * I * g t + I ^ 2 := by
      funext t
      ring
    have i1 : Integrable (fun t => τ ^ 2 * g t ^ 2 - 2 * τ * I * g t)
        (volume.restrict (Ioc x (x + τ))) :=
      (h2.const_mul (τ ^ 2)).sub (hgi.const_mul (2 * τ * I))
    rw [this, integral_add i1 (integrable_const _),
      integral_sub (h2.const_mul (τ ^ 2)) (hgi.const_mul (2 * τ * I)), integral_const_mul,
      integral_const_mul, setIntegral_const, hv, smul_eq_mul, ← hI]
    ring
  rw [e] at key
  have := nonneg_of_mul_nonneg_right key h0
  linarith

/-- The increments of a function of `H¹` on one line. -/
lemma lintegral_incr_line_le {a l τ : ℝ} (hτ : 0 ≤ τ) {f g : ℝ → ℝ} (h : LineAC a (a + l) f g)
    (hg : MemLp g 2 (volume.restrict (Ioo a (a + l)))) (hgm : Measurable g) :
    ∫⁻ x in Ioo a (a + l - τ), ENNReal.ofReal (|f (x + τ) - f x| ^ 2) ≤
      ENNReal.ofReal (τ ^ 2) * ∫⁻ t in Ioo a (a + l), ENNReal.ofReal (g t ^ 2) := by
  set I := Ioo a (a + l) with hI
  set G : ℝ → ℝ≥0∞ := I.indicator fun t => ENNReal.ofReal (g t ^ 2) with hG
  have hGm : Measurable G :=
    (ENNReal.measurable_ofReal.comp (hgm.pow_const 2)).indicator measurableSet_Ioo
  have h1 : ∫⁻ x in Ioo a (a + l - τ), ENNReal.ofReal (|f (x + τ) - f x| ^ 2) ≤
      ∫⁻ x in Ioo a (a + l - τ), ENNReal.ofReal τ * ∫⁻ t in Ioc 0 τ, G (x + t) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_incr_eq h hτ, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    have hsub : Ioc x (x + τ) ⊆ I := fun t ht =>
      ⟨hxm.1.trans ht.1, ht.2.trans_lt (by linarith [hxm.2])⟩
    have hg' : MemLp g 2 (volume.restrict (Ioc x (x + τ))) :=
      hg.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hcs := sq_setIntegral_Ioc_le hτ hg'
    have e1 : ∫⁻ t in Ioc x (x + τ), ENNReal.ofReal (g t ^ 2) =
        ∫⁻ t in Ioc 0 τ, G (x + t) := by
      rw [← lintegral_indicator measurableSet_Ioc,
        ← lintegral_add_left_eq_self
          ((Ioc x (x + τ)).indicator fun t => ENNReal.ofReal (g t ^ 2)) x,
        ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioc 0 τ
      · have m : x + t ∈ Ioc x (x + τ) :=
          ⟨lt_add_of_pos_right x ht.1, by linarith [ht.2]⟩
        rw [indicator_of_mem ht, indicator_of_mem m, hG, indicator_of_mem (hsub m)]
      · have m : x + t ∉ Ioc x (x + τ) := fun m =>
          ht ⟨by linarith [m.1], by linarith [m.2]⟩
        rw [indicator_of_notMem ht, indicator_of_notMem m]
    rw [← e1, ← ofReal_integral_eq_lintegral_ofReal hg'.integrable_sq
      (Eventually.of_forall fun t => sq_nonneg _), ← ENNReal.ofReal_mul hτ]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hx, sq_abs, intervalIntegral.integral_of_le (by linarith)]
    exact hcs
  refine h1.trans ?_
  have hm2 : Measurable fun w : ℝ × ℝ => G (w.1 + w.2) :=
    hGm.comp (measurable_fst.add measurable_snd)
  have h2 : ∫⁻ x in Ioo a (a + l - τ), ∫⁻ t in Ioc 0 τ, G (x + t) ≤
      ENNReal.ofReal τ * ∫⁻ t, G t := by
    rw [lintegral_lintegral_swap (f := fun x t => G (x + t)) hm2.aemeasurable]
    have h3 : ∀ t, ∫⁻ x in Ioo a (a + l - τ), G (x + t) ≤ ∫⁻ x, G x := fun t =>
      (setLIntegral_le_lintegral _ _).trans (lintegral_add_right_eq_self G t).le
    refine (lintegral_mono h3).trans (le_of_eq ?_)
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hτ, ← sq, hG, lintegral_indicator measurableSet_Ioo]

/-- The energy on the lines of a function of `H¹`. -/
theorem lintegral_lines_le_of_lineAC {a l s : ℝ} (hl : 0 < l) (hs : s < 1) {J : Set ℝ}
    {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hgm : Measurable g)
    (hg : MemLp g 2 ((volume.restrict (Ioo a (a + l))).prod (volume.restrict J)))
    (h : ∀ᵐ y ∂volume.restrict J, LineAC a (a + l) (fun x => f (x, y)) (fun x => g (x, y))) :
    ∫⁻ y in J, ∫⁻ x in Ioo a (a + l), ∫⁻ x' in Ioo a (a + l),
        ENNReal.ofReal (|f (x, y) - f (x', y)| ^ 2 / |x - x'| ^ (1 + 2 * s)) ≤
      ENNReal.ofReal (l ^ (2 - 2 * s) / (1 - s) *
        ∫ q, g q ^ 2 ∂(volume.restrict (Ioo a (a + l))).prod (volume.restrict J)) := by
  set μ := volume.restrict (Ioo a (a + l)) with hμ
  set ν := volume.restrict J with hν
  set N : ℝ := ∫ q, g q ^ 2 ∂μ.prod ν with hN
  have hN0 : 0 ≤ N := integral_nonneg fun q => sq_nonneg _
  have hg2 := hg.integrable_sq
  have hGm : Measurable fun q => ENNReal.ofReal (g q ^ 2) :=
    ENNReal.measurable_ofReal.comp (hgm.pow_const 2)
  have htot : ∫⁻ y, ∫⁻ x, ENNReal.ofReal (g (x, y) ^ 2) ∂μ ∂ν = ENNReal.ofReal N := by
    rw [hN, ofReal_integral_eq_lintegral_ofReal hg2 (Eventually.of_forall fun q => sq_nonneg _),
      lintegral_prod_symm _ hGm.aemeasurable]
  have hsec : ∀ᵐ y ∂ν, MemLp (fun x => g (x, y)) 2 μ := by
    filter_upwards [hg2.prod_left_ae] with y hy
    exact (memLp_two_iff_integrable_sq
      (hgm.comp measurable_prodMk_right).aestronglyMeasurable).2 hy
  have hinc : ∀ τ ∈ Ioo 0 l, incr a l J f τ ≤ ENNReal.ofReal (N * τ ^ (2 : ℝ)) := by
    intro τ hτ
    rw [incr, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ (measurable_incr_fixed hf τ).aemeasurable, ← hν]
    have hstep : ∀ᵐ y ∂ν, ∫⁻ x in Ioo a (a + l - τ),
        ENNReal.ofReal (|f (x + τ, y) - f (x, y)| ^ 2) ≤
          ENNReal.ofReal (τ ^ 2) * ∫⁻ x, ENNReal.ofReal (g (x, y) ^ 2) ∂μ := by
      filter_upwards [h, hsec] with y hy hy2
      exact lintegral_incr_line_le hτ.1.le hy hy2 (hgm.comp measurable_prodMk_right)
    refine (lintegral_mono_ae hstep).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htot,
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm, Real.rpow_two]
  refine (lintegral_lines_le hl hN0 (by linarith : 2 * s < 2) hf hinc).trans (le_of_eq ?_)
  congr 1
  have h1 : (1 : ℝ) - s ≠ 0 := by linarith
  have h2 : (2 : ℝ) - 2 * s ≠ 0 := by linarith
  field_simp

end PlanarASD.Means

end
