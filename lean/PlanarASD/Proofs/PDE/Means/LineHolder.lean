module

public import PlanarASD.Statements.Contours.Lines
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev

/-! Proof of Lemma 9.3 (ii) and (iii) (`LineOsc.Stmt`, `LineYoung.Stmt`):
a continuous function with finite seminorm of `H^s`, `s > 1/2`, on an interval is Hölder
continuous, and the Young integral of a Hölder function against it is bounded. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PlanarASD.Means

/-- The mean of the difference of `w` on two small intervals. -/
lemma sq_mean_sub_le {s : ℝ} (hs : 1 / 2 < s) {w : ℝ → ℝ} {c d N : ℝ} (hN0 : 0 ≤ N)
    (hw : ContinuousOn w (Icc c d))
    (hN : lineSeminormSq s (Icc c d) w ≤ ENNReal.ofReal N) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (s₁ : Icc a₁ b₁ ⊆ Icc c d) (s₂ : Icc a₂ b₂ ⊆ Icc c d)
    {L : ℝ} (hL : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, |x - y| ≤ L) :
    ((⨍ x in Icc a₁ b₁, w x) - ⨍ y in Icc a₂ b₂, w y) ^ 2 ≤
      L ^ (1 + 2 * s) * N / ((b₁ - a₁) * (b₂ - a₂)) := by
  set μ := volume.restrict (Icc a₁ b₁) with hμ
  set ν := volume.restrict (Icc a₂ b₂) with hν
  have L0 : 0 ≤ L := (abs_nonneg _).trans (hL a₁ (left_mem_Icc.2 h₁.le) a₂ (left_mem_Icc.2 h₂.le))
  have v1 : volume.real (Icc a₁ b₁) = b₁ - a₁ := Real.volume_real_Icc_of_le h₁.le
  have v2 : volume.real (Icc a₂ b₂) = b₂ - a₂ := Real.volume_real_Icc_of_le h₂.le
  have i1 : Integrable w μ := (hw.mono s₁).integrableOn_Icc
  have i2 : Integrable w ν := (hw.mono s₂).integrableOn_Icc
  set g : ℝ × ℝ → ℝ := fun q => w q.1 - w q.2 with hg
  have hgc : ContinuousOn g (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    ((hw.mono s₁).comp continuousOn_fst fun q hq => hq.1).sub
      ((hw.mono s₂).comp continuousOn_snd fun q hq => hq.2)
  have hprod : μ.prod ν = volume.restrict (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
    rw [hμ, hν, Measure.volume_eq_prod, Measure.prod_restrict]
  have hK : IsCompact (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
  have gi : Integrable g (μ.prod ν) := by
    rw [hprod]
    exact hgc.integrableOn_compact hK
  have g2i : Integrable (fun q => g q ^ 2) (μ.prod ν) := by
    rw [hprod]
    exact (hgc.pow 2).integrableOn_compact hK
  have e1 : ∫ q, g q ∂μ.prod ν = (b₂ - a₂) * (∫ x, w x ∂μ) - (b₁ - a₁) * ∫ y, w y ∂ν := by
    have j1 : Integrable (fun q : ℝ × ℝ => w q.1) (μ.prod ν) := i1.comp_fst ν
    have j2 : Integrable (fun q : ℝ × ℝ => w q.2) (μ.prod ν) := i2.comp_snd μ
    have k1 : ∫ q, w q.1 ∂μ.prod ν = (b₂ - a₂) * ∫ x, w x ∂μ := by
      rw [integral_fun_fst, hν, measureReal_restrict_apply_univ, v2, smul_eq_mul]
    have k2 : ∫ q, w q.2 ∂μ.prod ν = (b₁ - a₁) * ∫ y, w y ∂ν := by
      rw [integral_fun_snd, hμ, measureReal_restrict_apply_univ, v1, smul_eq_mul]
    simp only [hg]
    rw [integral_sub j1 j2, k1, k2]
  have hvol : (μ.prod ν).real univ = (b₁ - a₁) * (b₂ - a₂) := by
    rw [← univ_prod_univ, measureReal_prod_prod, hμ, hν, measureReal_restrict_apply_univ,
      measureReal_restrict_apply_univ, v1, v2]
  have cs : (∫ q, g q ∂μ.prod ν) ^ 2 ≤ (b₁ - a₁) * (b₂ - a₂) * ∫ q, g q ^ 2 ∂μ.prod ν := by
    rw [← hvol]
    set V := (μ.prod ν).real univ with hV
    set G := ∫ q, g q ∂μ.prod ν with hG
    have V0 : 0 < V := by
      rw [hvol]
      exact mul_pos (sub_pos.2 h₁) (sub_pos.2 h₂)
    have h0 : 0 ≤ ∫ q, (g q - G / V) ^ 2 ∂μ.prod ν := integral_nonneg fun q => sq_nonneg _
    have e : (fun q => (g q - G / V) ^ 2) =
        fun q => g q ^ 2 - 2 * (G / V) * g q + (G / V) ^ 2 := by
      funext q
      ring
    have j1 : Integrable (fun q => 2 * (G / V) * g q) (μ.prod ν) := gi.const_mul _
    have j2 : Integrable (fun q => g q ^ 2 - 2 * (G / V) * g q) (μ.prod ν) := g2i.sub j1
    rw [e, integral_add j2 (integrable_const _), integral_sub g2i j1,
      integral_const_mul, integral_const, smul_eq_mul, ← hV, ← hG] at h0
    have h3 := mul_nonneg V0.le h0
    have e3 : V * ((∫ q, g q ^ 2 ∂μ.prod ν) - 2 * (G / V) * G + V * (G / V) ^ 2) =
        V * (∫ q, g q ^ 2 ∂μ.prod ν) - G ^ 2 := by
      field_simp
      ring
    rw [e3] at h3
    linarith
  -- the seminorm
  have hsemi : ∫ q, g q ^ 2 ∂μ.prod ν ≤ L ^ (1 + 2 * s) * N := by
    have h1 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (g (x, y) ^ 2) ∂ν ∂μ ≤
        ENNReal.ofReal (L ^ (1 + 2 * s)) * lineSeminormSq s (Icc c d) w := by
      unfold lineSeminormSq
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans ?_ (lintegral_mono_set s₁)
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans ?_ (lintegral_mono_set s₂)
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg L0 _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hg, sq_abs]
      rcases eq_or_ne x y with h | h
      · rw [h, sub_self, zero_pow two_ne_zero, zero_div, mul_zero]
      have h0 : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 h)
      have p0 := Real.rpow_pos_of_pos h0 (1 + 2 * s)
      rw [← mul_div_assoc, le_div_iff₀ p0, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow h0.le (hL x hx y hy) (by linarith)) (sq_nonneg _)
    have h2 : ENNReal.ofReal (∫ q, g q ^ 2 ∂μ.prod ν) ≤
        ENNReal.ofReal (L ^ (1 + 2 * s) * N) := by
      rw [ofReal_integral_eq_lintegral_ofReal g2i (Eventually.of_forall fun q => sq_nonneg _),
        lintegral_prod _ g2i.aemeasurable.ennreal_ofReal,
        ENNReal.ofReal_mul (Real.rpow_nonneg L0 _)]
      exact h1.trans (mul_le_mul_right hN _)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg L0 _) hN0)).1 h2
  have hb1 : 0 < b₁ - a₁ := sub_pos.2 h₁
  have hb2 : 0 < b₂ - a₂ := sub_pos.2 h₂
  have hdiff : (⨍ x in Icc a₁ b₁, w x) - ⨍ y in Icc a₂ b₂, w y =
      (∫ q, g q ∂μ.prod ν) / ((b₁ - a₁) * (b₂ - a₂)) := by
    rw [setAverage_eq, setAverage_eq, v1, v2, e1, smul_eq_mul, smul_eq_mul, ← hμ, ← hν]
    field_simp
  have hV := mul_pos hb1 hb2
  rw [hdiff, div_pow, div_le_div_iff₀ (pow_pos hV 2) hV]
  have := mul_le_mul_of_nonneg_left hsemi hV.le
  nlinarith [mul_le_mul_of_nonneg_right (cs.trans this) hV.le]

/-- The constant of the Hölder estimate. -/
noncomputable def holderC (s : ℝ) : ℝ := 8 / (1 - (2 : ℝ) ^ (1 / 2 - s)) ^ 2

lemma two_rpow_lt_one {s : ℝ} (hs : 1 / 2 < s) : (2 : ℝ) ^ (1 / 2 - s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

lemma holderC_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < holderC s :=
  div_pos (by norm_num) (pow_pos (sub_pos.2 (two_rpow_lt_one hs)) 2)

/-- The means over shrinking intervals around a point converge to the value there. -/
lemma tendsto_mean_shrink {w : ℝ → ℝ} {c d x : ℝ} (hcd : c < d) (hw : ContinuousOn w (Icc c d))
    (hx : x ∈ Icc c d) :
    Tendsto (fun k : ℕ => ⨍ t in Icc (x - (x - c) / 2 ^ k) (x + (d - x) / 2 ^ k), w t)
      atTop (𝓝 (w x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hw x hx) (ε / 2) (half_pos hε)
  have h0 : Tendsto (fun k : ℕ => (d - c) / 2 ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (d - c)
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    rw [div_pow, one_pow, mul_one_div]
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h0.eventually_lt_const hδ)
  refine ⟨K, fun k hk => ?_⟩
  set a := x - (x - c) / 2 ^ k with ha
  set b := x + (d - x) / 2 ^ k with hb
  have p1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have p0 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : (x - c) / 2 ^ k ≤ x - c := div_le_self (sub_nonneg.2 hx.1) p1
  have h2 : (d - x) / 2 ^ k ≤ d - x := div_le_self (sub_nonneg.2 hx.2) p1
  have hlen : b - a = (d - c) / 2 ^ k := by
    rw [ha, hb]
    ring
  have hab : a < b := by
    rw [← sub_pos, hlen]
    exact div_pos (sub_pos.2 hcd) p0
  have hsub : Icc a b ⊆ Icc c d := Icc_subset_Icc (by linarith) (by linarith)
  have hxa : x ∈ Icc a b := by
    have q1 : 0 ≤ (x - c) / 2 ^ k := div_nonneg (sub_nonneg.2 hx.1) p0.le
    have q2 : 0 ≤ (d - x) / 2 ^ k := div_nonneg (sub_nonneg.2 hx.2) p0.le
    exact ⟨by linarith, by linarith⟩
  have hv : volume.real (Icc a b) = b - a := Real.volume_real_Icc_of_le hab.le
  have iw : IntegrableOn w (Icc a b) := (hw.mono hsub).integrableOn_Icc
  have hbound : ‖∫ t in Icc a b, (w t - w x)‖ ≤ ε / 2 * volume.real (Icc a b) := by
    refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun t ht => ?_
    have htx : dist t x < δ := by
      rw [Real.dist_eq]
      refine lt_of_le_of_lt ?_ (hK k hk)
      rw [← hlen, abs_le]
      constructor <;> linarith [ht.1, ht.2, hxa.1, hxa.2]
    have := h (hsub ht) htx
    rw [Real.dist_eq] at this
    exact this.le
  have hmean : (⨍ t in Icc a b, w t) - w x = (∫ t in Icc a b, (w t - w x)) / (b - a) := by
    rw [integral_sub iw (integrable_const _), setIntegral_const, setAverage_eq, hv,
      smul_eq_mul, smul_eq_mul]
    have : b - a ≠ 0 := (sub_pos.2 hab).ne'
    field_simp
  rw [Real.dist_eq, hmean, abs_div, abs_of_pos (sub_pos.2 hab), div_lt_iff₀ (sub_pos.2 hab)]
  rw [hv, Real.norm_eq_abs] at hbound
  refine hbound.trans_lt ?_
  exact mul_lt_mul_of_pos_right (by linarith) (sub_pos.2 hab)

/-- The Hölder estimate for a finite seminorm. -/
theorem sq_sub_le_of_seminorm {s : ℝ} (hs : 1 / 2 < s) {w : ℝ → ℝ} {c d N : ℝ} (hcd : c < d)
    (hN0 : 0 ≤ N) (hw : ContinuousOn w (Icc c d))
    (hN : lineSeminormSq s (Icc c d) w ≤ ENNReal.ofReal N) {x y : ℝ} (hx : x ∈ Icc c d)
    (hy : y ∈ Icc c d) : (w x - w y) ^ 2 ≤ holderC s * (d - c) ^ (2 * s - 1) * N := by
  set l := d - c with hl
  have l0 : 0 < l := sub_pos.2 hcd
  set q : ℝ := (2 : ℝ) ^ (1 / 2 - s) with hq
  have q0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have q1 : q < 1 := two_rpow_lt_one hs
  set B : ℝ := √(2 * l ^ (2 * s - 1) * N) with hB
  have key : ∀ z ∈ Icc c d, |w z - ⨍ t in Icc c d, w t| ≤ B / (1 - q) := by
    intro z hz
    set f : ℕ → ℝ := fun k =>
      ⨍ t in Icc (z - (z - c) / 2 ^ k) (z + (d - z) / 2 ^ k), w t with hf
    have f0 : f 0 = ⨍ t in Icc c d, w t := by
      simp only [hf, pow_zero, div_one, sub_sub_cancel, add_sub_cancel]
    have hstep : ∀ k, dist (f k) (f (k + 1)) ≤ B * q ^ k := by
      intro k
      set h : ℝ := l / 2 ^ k with hh
      have h0 : 0 < h := div_pos l0 (by positivity)
      have len : ∀ j : ℕ, (z + (d - z) / 2 ^ j) - (z - (z - c) / 2 ^ j) = l / 2 ^ j := by
        intro j
        rw [hl]
        ring
      have sub : ∀ j : ℕ, Icc (z - (z - c) / 2 ^ j) (z + (d - z) / 2 ^ j) ⊆ Icc c d := by
        intro j
        have p1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        have h1 : (z - c) / 2 ^ j ≤ z - c := div_le_self (sub_nonneg.2 hz.1) p1
        have h2 : (d - z) / 2 ^ j ≤ d - z := div_le_self (sub_nonneg.2 hz.2) p1
        exact Icc_subset_Icc (by linarith) (by linarith)
      have lt : ∀ j : ℕ, z - (z - c) / 2 ^ j < z + (d - z) / 2 ^ j := by
        intro j
        rw [← sub_pos, len]
        exact div_pos l0 (by positivity)
      have nest : ∀ t ∈ Icc (z - (z - c) / 2 ^ (k + 1)) (z + (d - z) / 2 ^ (k + 1)),
          t ∈ Icc (z - (z - c) / 2 ^ k) (z + (d - z) / 2 ^ k) := by
        intro t ht
        have p : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
        have h1 : (z - c) / 2 ^ (k + 1) ≤ (z - c) / 2 ^ k :=
          div_le_div_of_nonneg_left (sub_nonneg.2 hz.1) (by positivity) p
        have h2 : (d - z) / 2 ^ (k + 1) ≤ (d - z) / 2 ^ k :=
          div_le_div_of_nonneg_left (sub_nonneg.2 hz.2) (by positivity) p
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hm := sq_mean_sub_le hs hN0 hw hN (lt (k + 1)) (lt k) (sub (k + 1)) (sub k)
        (L := h) (fun a ha b hb => by
          have ha' := nest a ha
          rw [hh, ← len k, abs_le]
          constructor <;> linarith [ha'.1, ha'.2, hb.1, hb.2])
      rw [len, len] at hm
      have e : h ^ (1 + 2 * s) * N / (l / 2 ^ (k + 1) * (l / 2 ^ k)) =
          2 * h ^ (2 * s - 1) * N := by
        have e1 : h ^ (1 + 2 * s) = h ^ (2 * s - 1) * h ^ 2 := by
          rw [← Real.rpow_natCast h 2, ← Real.rpow_add h0]
          congr 1
          push_cast
          ring
        have e2 : l / 2 ^ (k + 1) * (l / 2 ^ k) = h ^ 2 / 2 := by
          rw [hh, pow_succ]
          ring
        rw [e1, e2]
        have := h0.ne'
        field_simp
      have eq : h ^ (2 * s - 1) = l ^ (2 * s - 1) * (q ^ k) ^ 2 := by
        have a1 : (q ^ k) ^ 2 = ((2 : ℝ) ^ k) ^ (-(2 * s - 1)) := by
          have b1 : (q ^ k) ^ 2 = (2 : ℝ) ^ ((1 / 2 - s) * k * 2) := by
            rw [Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num), ← hq,
              Real.rpow_natCast, Real.rpow_two]
          have b2 : ((2 : ℝ) ^ k) ^ (-(2 * s - 1)) = (2 : ℝ) ^ ((k : ℝ) * (-(2 * s - 1))) := by
            rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [b1, b2]
          congr 1
          ring
        rw [a1, Real.rpow_neg (by positivity), hh, Real.div_rpow l0.le (by positivity),
          div_eq_mul_inv]
      rw [e] at hm
      have hm' : (f (k + 1) - f k) ^ 2 ≤ (B * q ^ k) ^ 2 := by
        refine hm.trans (le_of_eq ?_)
        rw [eq, mul_pow, hB, Real.sq_sqrt
          (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg l0.le _)) hN0)]
        ring
      have B0 : 0 ≤ B * q ^ k := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg q0.le _)
      rw [Real.dist_eq, abs_sub_comm]
      exact abs_le_of_sq_le_sq hm' B0
    have := dist_le_of_le_geometric_of_tendsto₀ q B q1 hstep (tendsto_mean_shrink hcd hw hz)
    rwa [f0, Real.dist_eq, abs_sub_comm] at this
  have h1 := key x hx
  have h2 := key y hy
  have h3 : |w x - w y| ≤ 2 * (B / (1 - q)) := by
    have := abs_sub_le (w x) (⨍ t in Icc c d, w t) (w y)
    rw [abs_sub_comm (⨍ t in Icc c d, w t)] at this
    linarith
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at h4
  refine h4.trans (le_of_eq ?_)
  have B2 : B ^ 2 = 2 * l ^ (2 * s - 1) * N :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg l0.le _)) hN0)
  have : 1 - q ≠ 0 := (sub_pos.2 q1).ne'
  rw [holderC, ← hq, mul_pow, div_pow, B2]
  field_simp
  ring

/-- The seminorms on disjoint subintervals add up to at most the whole one. -/
lemma sum_lineSeminormSq_le {s : ℝ} {w : ℝ → ℝ} {S : Set ℝ} {ι : Type*} (t : Finset ι)
    {J : ι → Set ℝ} (hJm : ∀ i ∈ t, MeasurableSet (J i)) (hd : (t : Set ι).PairwiseDisjoint J)
    (hsub : ∀ i ∈ t, J i ⊆ S) :
    ∑ i ∈ t, lineSeminormSq s (J i) w ≤ lineSeminormSq s S w := by
  unfold lineSeminormSq
  refine (Finset.sum_le_sum (g := fun i => ∫⁻ x in J i, ∫⁻ y in S,
    ENNReal.ofReal (|w x - w y| ^ 2 / |x - y| ^ (1 + 2 * s))) fun i hi => ?_).trans ?_
  · exact lintegral_mono fun x => lintegral_mono_set (hsub i hi)
  · rw [← lintegral_biUnion_finset hd hJm]
    exact lintegral_mono_set (iUnion₂_subset hsub)

/-- The Young estimate on `[x, y]`, with base point `x`. -/
lemma abs_young_le {s β : ℝ} (hs : 1 / 2 < s) (hβ : 0 < β) (hsβ : 1 < s + β)
    {c d G N : ℝ} {w w' g : ℝ → ℝ} (hN0 : 0 ≤ N) (hG : 0 ≤ G) (hw' : ContinuousOn w' (Icc c d))
    (hw : ∀ t ∈ Icc c d, HasDerivWithinAt w (w' t) (Icc c d) t)
    (hg : ∀ t ∈ Icc c d, ∀ t' ∈ Icc c d, |g t - g t'| ≤ G * |t - t'| ^ β)
    (hN : lineSeminormSq s (Icc c d) w ≤ ENNReal.ofReal N) {x y : ℝ} (hx : x ∈ Icc c d)
    (hy : y ∈ Icc c d) (hxy : x < y) :
    |∫ t in x..y, (g t - g x) * w' t| ≤
      G * √(holderC s * N) * (y - x) ^ (s + β - 1 / 2) / (1 - (2 : ℝ) ^ (1 - s - β)) := by
  set L := y - x with hL
  have L0 : 0 < L := sub_pos.2 hxy
  have hsub : Icc x y ⊆ Icc c d := Icc_subset_Icc hx.1 hy.2
  have hcw : ContinuousOn w (Icc c d) := fun t ht => (hw t ht).continuousWithinAt
  have hcg : ContinuousOn g (Icc c d) := by
    intro t ht
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun u => G * |u - t| ^ β) (𝓝[Icc c d] t) (𝓝 0) := by
      have h2 : Continuous fun u : ℝ => G * |u - t| ^ β :=
        continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
          fun _ => Or.inr hβ.le)
      have h3 := (h2.tendsto t).mono_left (nhdsWithin_le_nhds (s := Icc c d))
      simpa [Real.zero_rpow hβ.ne'] using h3
    refine squeeze_zero' (Eventually.of_forall fun u => norm_nonneg _) ?_ h1
    exact eventually_mem_nhdsWithin.mono fun u hu => hg u hu t ht
  set h : ℕ → ℝ := fun n => L / 2 ^ n with hh
  have h0 : ∀ n, 0 < h n := fun n => div_pos L0 (by positivity)
  set ξ : ℕ → ℕ → ℝ := fun n i => x + i * h n with hξ
  have hξx : ∀ n, ξ n 0 = x := fun n => by simp [hξ]
  have hξy : ∀ n, ξ n (2 ^ n) = y := by
    intro n
    have : ((2 ^ n : ℕ) : ℝ) * h n = L := by
      push_cast
      exact mul_div_cancel₀ L (by positivity)
    simp only [hξ, this, hL]
    ring
  have hξsucc : ∀ n i, ξ n (i + 1) = ξ n i + h n := by
    intro n i
    simp only [hξ]
    push_cast
    ring
  have hξmono : ∀ n, Monotone (ξ n) := by
    intro n i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this (h0 n).le)
  have hξmem : ∀ n i, i ≤ 2 ^ n → ξ n i ∈ Icc x y := by
    intro n i hi
    exact ⟨(hξx n).symm.le.trans (hξmono n (Nat.zero_le i)),
      (hξmono n hi).trans (hξy n).le⟩
  have hpiece : ∀ n i, i < 2 ^ n → Icc (ξ n i) (ξ n (i + 1)) ⊆ Icc x y := by
    intro n i hi
    exact Icc_subset_Icc (hξmem n i hi.le).1 (hξmem n (i + 1) hi).2
  set Y : ℕ → ℝ := fun n =>
    ∑ i ∈ Finset.range (2 ^ n), g (ξ n i) * (w (ξ n (i + 1)) - w (ξ n i)) with hY
  -- fundamental theorem of calculus on a subinterval
  have hint : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc c d → IntervalIntegrable w' volume a b := by
    intro a b hab hs'
    exact (hw'.mono hs').intervalIntegrable_of_Icc hab
  have hftc : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc c d → ∫ t in a..b, w' t = w b - w a := by
    intro a b hab hs'
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hcw.mono hs')
      (fun t ht => ?_) (hint a b hab hs')
    have htm : t ∈ Ioo c d :=
      ⟨(hs' (left_mem_Icc.2 hab)).1.trans_lt ht.1, ht.2.trans_le (hs' (right_mem_Icc.2 hab)).2⟩
    exact ((hw t (Ioo_subset_Icc_self htm)).hasDerivAt (Icc_mem_nhds htm.1 htm.2)).hasDerivWithinAt
  have hgw : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc c d →
      IntervalIntegrable (fun t => g t * w' t) volume a b := by
    intro a b hab hs'
    exact ((hcg.mono hs').mul (hw'.mono hs')).intervalIntegrable_of_Icc hab
  set I := ∫ t in x..y, g t * w' t with hI
  have hIsum : ∀ n, I = ∑ i ∈ Finset.range (2 ^ n), ∫ t in ξ n i..ξ n (i + 1), g t * w' t := by
    intro n
    rw [intervalIntegral.sum_integral_adjacent_intervals, hξx, hξy]
    intro i hi
    exact hgw _ _ (hξmono n (Nat.le_succ i)) ((hpiece n i hi).trans hsub)
  have hw'abs : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc c d →
      IntervalIntegrable (fun t => |w' t|) volume a b := fun a b hab hs' => (hint a b hab hs').abs
  have hlim : Tendsto Y atTop (𝓝 I) := by
    have hbound : ∀ n, ‖Y n - I‖ ≤ G * h n ^ β * ∫ t in x..y, |w' t| := by
      intro n
      have hsum : ∫ t in x..y, |w' t| =
          ∑ i ∈ Finset.range (2 ^ n), ∫ t in ξ n i..ξ n (i + 1), |w' t| := by
        rw [intervalIntegral.sum_integral_adjacent_intervals, hξx, hξy]
        intro i hi
        exact hw'abs _ _ (hξmono n (Nat.le_succ i)) ((hpiece n i hi).trans hsub)
      rw [hsum, Finset.mul_sum, hIsum n, hY]
      dsimp only
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      have hab := hξmono n (Nat.le_succ i)
      have hs' := (hpiece n i hi').trans hsub
      rw [← hftc _ _ hab hs', ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hint _ _ hab hs').const_mul _) (hgw _ _ hab hs'),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hab
        (Eventually.of_forall fun t ht => ?_) ((hw'abs _ _ hab hs').const_mul _)
      have htm : t ∈ Icc (ξ n i) (ξ n (i + 1)) := Ioc_subset_Icc_self ht
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine (hg _ (hs' (left_mem_Icc.2 hab)) t (hs' htm)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ hβ.le) hG)
      have := hξsucc n i
      rw [abs_le]
      constructor <;> linarith [htm.1, htm.2, h0 n]
    have h1 : Tendsto (fun n => G * h n ^ β * ∫ t in x..y, |w' t|) atTop (𝓝 0) := by
      have h2 : Tendsto h atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul L
        rw [mul_zero] at this
        refine this.congr fun k => ?_
        rw [hh, div_pow, one_pow, mul_one_div]
      have h3 := ((h2.rpow_const (p := β) (Or.inr hβ.le)).const_mul G).mul_const
        (∫ t in x..y, |w' t|)
      rwa [Real.zero_rpow hβ.ne', mul_zero, zero_mul] at h3
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) hbound h1)
  set q : ℝ := (2 : ℝ) ^ (1 - s - β) with hq
  have q0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have q1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set A := G * √(holderC s * N) * L ^ (s + β - 1 / 2) with hA
  have hstep : ∀ n, dist (Y n) (Y (n + 1)) ≤ A * q ^ n := by
    intro n
    set m : ℕ → ℝ := fun i => ξ (n + 1) (2 * i + 1) with hm
    have hhalf : h (n + 1) = h n / 2 := by
      simp only [hh, pow_succ]
      ring
    have he : ∀ i, ξ (n + 1) (2 * i) = ξ n i := by
      intro i
      simp only [hξ, hhalf]
      push_cast
      ring
    have he2 : ∀ i, ξ (n + 1) (2 * i + 1 + 1) = ξ n (i + 1) := by
      intro i
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, he]
    have hsplit : ∀ (F : ℕ → ℝ) (M : ℕ), ∑ i ∈ Finset.range (2 * M), F i =
        ∑ i ∈ Finset.range M, (F (2 * i) + F (2 * i + 1)) := by
      intro F M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
    have hdiff : Y (n + 1) - Y n = ∑ i ∈ Finset.range (2 ^ n),
        (g (m i) - g (ξ n i)) * (w (ξ n (i + 1)) - w (m i)) := by
      simp only [hY]
      rw [pow_succ', hsplit, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he, he2]
      simp only [hm]
      ring
    -- the seminorms of the pieces
    set P : ℕ → Set ℝ := fun i => Ioo (ξ n i) (ξ n (i + 1)) with hP
    set M : ℕ → ℝ := fun i => (lineSeminormSq s (Icc (ξ n i) (ξ n (i + 1))) w).toReal with hM
    have hsum : ∑ i ∈ Finset.range (2 ^ n), lineSeminormSq s (Icc (ξ n i) (ξ n (i + 1))) w ≤
        ENNReal.ofReal N := by
      have e : ∀ i, lineSeminormSq s (Icc (ξ n i) (ξ n (i + 1))) w = lineSeminormSq s (P i) w := by
        intro i
        rw [lineSeminormSq, lineSeminormSq, hP]
        simp only [restrict_Ioo_eq_restrict_Icc]
      simp only [e]
      refine (sum_lineSeminormSq_le (S := Icc c d) _ (fun i _ => measurableSet_Ioo) ?_ ?_).trans hN
      · intro i _ j _ hij
        have key : ∀ i j : ℕ, i < j → Disjoint (P i) (P j) := by
          intro i j hij
          refine disjoint_left.2 fun t ht ht' => ?_
          exact absurd ((ht.2.trans_le (hξmono n hij)).trans ht'.1) (lt_irrefl _)
        rcases lt_or_gt_of_ne hij with h | h
        · exact key _ _ h
        · exact (key _ _ h).symm
      · intro i hi
        exact Ioo_subset_Icc_self.trans ((hpiece n i (Finset.mem_range.1 hi)).trans hsub)
    have hfin : ∀ i ∈ Finset.range (2 ^ n),
        lineSeminormSq s (Icc (ξ n i) (ξ n (i + 1))) w ≠ ∞ := by
      intro i hi
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ hsum)
      exact Finset.single_le_sum (f := fun i => lineSeminormSq s (Icc (ξ n i) (ξ n (i + 1))) w)
        (fun _ _ => zero_le) hi
    have hMsum : ∑ i ∈ Finset.range (2 ^ n), M i ≤ N := by
      rw [hM, ← ENNReal.toReal_sum hfin]
      exact ENNReal.toReal_le_of_le_ofReal hN0 hsum
    have hterm : ∀ i ∈ Finset.range (2 ^ n),
        |(g (m i) - g (ξ n i)) * (w (ξ n (i + 1)) - w (m i))| ≤
          G * h n ^ β * √(holderC s * h n ^ (2 * s - 1)) * √(M i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hab : ξ n i < ξ n (i + 1) := by
        rw [hξsucc]
        linarith [h0 n]
      have hs' := (hpiece n i hi').trans hsub
      have em : m i = ξ n i + h n / 2 := by
        simp only [hm, hξ, hhalf]
        push_cast
        ring
      have hmm : m i ∈ Icc (ξ n i) (ξ n (i + 1)) := by
        rw [em, hξsucc]
        exact ⟨by linarith [h0 n], by linarith [h0 n]⟩
      have b1 : |g (m i) - g (ξ n i)| ≤ G * h n ^ β := by
        refine (hg _ (hs' hmm) _ (hs' (left_mem_Icc.2 hab.le))).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ hβ.le) hG)
        rw [em, add_sub_cancel_left, abs_of_pos (half_pos (h0 n))]
        linarith [h0 n]
      have b2 : |w (ξ n (i + 1)) - w (m i)| ≤ √(holderC s * h n ^ (2 * s - 1)) * √(M i) := by
        have := sq_sub_le_of_seminorm hs (N := M i) hab ENNReal.toReal_nonneg (hcw.mono hs')
          (ENNReal.ofReal_toReal (hfin i hi)).ge (right_mem_Icc.2 hab.le) hmm
        rw [show ξ n (i + 1) - ξ n i = h n by rw [hξsucc]; ring] at this
        rw [← Real.sqrt_mul (mul_nonneg (holderC_pos hs).le (Real.rpow_nonneg (h0 n).le _))]
        exact Real.abs_le_sqrt this
      rw [abs_mul]
      refine (mul_le_mul b1 b2 (abs_nonneg _)
        (mul_nonneg hG (Real.rpow_nonneg (h0 n).le _))).trans (le_of_eq ?_)
      ring
    have hcs : ∑ i ∈ Finset.range (2 ^ n), √(M i) ≤ √(2 ^ n) * √N := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range (2 ^ n)) (f := fun i => √(M i))
      have h2 : ∑ i ∈ Finset.range (2 ^ n), √(M i) ^ 2 = ∑ i ∈ Finset.range (2 ^ n), M i :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt ENNReal.toReal_nonneg
      rw [h2, Finset.card_range] at h1
      push_cast at h1
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le
        (h1.trans (mul_le_mul_of_nonneg_left hMsum (by positivity)))
    rw [Real.dist_eq, abs_sub_comm, hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    have K0 : 0 ≤ G * h n ^ β * √(holderC s * h n ^ (2 * s - 1)) :=
      mul_nonneg (mul_nonneg hG (Real.rpow_nonneg (h0 n).le _)) (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_left hcs K0).trans (le_of_eq ?_)
    -- the powers
    have e1 : √(holderC s * h n ^ (2 * s - 1)) = √(holderC s) * h n ^ (s - 1 / 2) := by
      rw [Real.sqrt_mul (holderC_pos hs).le, Real.sqrt_eq_rpow (h n ^ (2 * s - 1)),
        ← Real.rpow_mul (h0 n).le]
      congr 2
      ring
    have e2 : h n ^ β * h n ^ (s - 1 / 2) = h n ^ (s + β - 1 / 2) := by
      rw [← Real.rpow_add (h0 n)]
      congr 1
      ring
    have e3 : h n ^ (s + β - 1 / 2) * √(2 ^ n) = L ^ (s + β - 1 / 2) * q ^ n := by
      have p2 : (0 : ℝ) ≤ 2 ^ n := by positivity
      have a1 : √((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) * (1 / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have a2 : ((2 : ℝ) ^ n) ^ (s + β - 1 / 2) = (2 : ℝ) ^ ((n : ℝ) * (s + β - 1 / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have a3 : q ^ n = (2 : ℝ) ^ ((1 - s - β) * n) := by
        rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [hh]
      dsimp only
      rw [Real.div_rpow L0.le p2, a1, a2, a3, div_mul_eq_mul_div, mul_div_assoc,
        ← Real.rpow_sub (by norm_num)]
      congr 2
      ring
    rw [e1, hA, Real.sqrt_mul (holderC_pos hs).le]
    have : G * h n ^ β * (√(holderC s) * h n ^ (s - 1 / 2)) * (√(2 ^ n) * √N) =
        G * (√(holderC s) * √N) * ((h n ^ β * h n ^ (s - 1 / 2)) * √(2 ^ n)) := by ring
    rw [this, e2, e3]
    ring
  have hfin := dist_le_of_le_geometric_of_tendsto₀ q A q1 hstep hlim
  have hY0 : Y 0 = g x * (w y - w x) := by
    have e1 : ξ 0 1 = y := hξy 0
    simp only [hY, pow_zero, Finset.sum_range_one, zero_add, e1, hξx]
  have hmain : ∫ t in x..y, (g t - g x) * w' t = I - Y 0 := by
    rw [hY0, hI, ← hftc x y hxy.le hsub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hgw x y hxy.le hsub) ((hint x y hxy.le hsub).const_mul _)]
    simp only [sub_mul]
  rw [hmain, ← Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
  exact hfin

end PlanarASD.Means

namespace PlanarASD

open Means

/-- **Lemma 9.3 (ii)**: the oscillation on an interval. -/
theorem LineOsc.proof : LineOsc.Stmt := by
  intro s hs
  refine ⟨holderC s, holderC_pos hs.1, fun c d w hcd hw x hx y hy => ?_⟩
  have C0 : 0 < holderC s * (d - c) ^ (2 * s - 1) :=
    mul_pos (holderC_pos hs.1) (Real.rpow_pos_of_pos (sub_pos.2 hcd) _)
  rcases eq_or_ne (lineSeminormSq s (Icc c d) w) ∞ with h | h
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 C0).ne']
    exact le_top
  have := sq_sub_le_of_seminorm hs.1 (N := (lineSeminormSq s (Icc c d) w).toReal) hcd
    ENNReal.toReal_nonneg hw (ENNReal.ofReal_toReal h).ge hx hy
  rw [sq_abs]
  refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul C0.le, ENNReal.ofReal_toReal h]

/-- **Lemma 9.3 (iii)**: the Young integral. -/
theorem LineYoung.proof : LineYoung.Stmt := by
  intro s hs β hβ hsβ
  set q : ℝ := (2 : ℝ) ^ (1 - s - β) with hq
  have q1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set D : ℝ := 1 / (1 - q) + 1 with hD
  have D0 : 0 < D := add_pos (div_pos one_pos (sub_pos.2 q1)) one_pos
  have C₂0 := holderC_pos hs.1
  refine ⟨holderC s * D ^ 2, mul_pos C₂0 (pow_pos D0 2),
    fun c d G w w' g hcd hw' hw hg x hx y hy => ?_⟩
  set l := d - c with hl
  have l0 : 0 < l := sub_pos.2 hcd
  have hG : 0 ≤ G := by
    have h := hg c (left_mem_Icc.2 hcd.le) d (right_mem_Icc.2 hcd.le)
    have p : 0 < |c - d| ^ β :=
      Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hcd.ne)) _
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) p
  rcases hG.lt_or_eq with hG0 | hG0
  swap
  · have hz : ∫ t in x..y, (g t - g x) * w' t = 0 := by
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht => ?_)
      have htm : t ∈ Icc c d :=
        uIcc_subset_Icc hx hy (uIoc_subset_uIcc ht)
      have := hg t htm x hx
      rw [← hG0, zero_mul] at this
      rw [abs_nonpos_iff.1 this, zero_mul]
    rw [hz, abs_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    exact zero_le
  have C0 : 0 < holderC s * D ^ 2 * G ^ 2 * l ^ (2 * s + 2 * β - 1) :=
    mul_pos (mul_pos (mul_pos C₂0 (pow_pos D0 2)) (pow_pos hG0 2)) (Real.rpow_pos_of_pos l0 _)
  rcases eq_or_ne (lineSeminormSq s (Icc c d) w) ∞ with h | h
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 C0).ne']
    exact le_top
  set N := (lineSeminormSq s (Icc c d) w).toReal with hNd
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hN : lineSeminormSq s (Icc c d) w ≤ ENNReal.ofReal N := (ENNReal.ofReal_toReal h).ge
  set E := G * √(holderC s * N) * l ^ (s + β - 1 / 2) with hE
  have E0 : 0 ≤ E :=
    mul_nonneg (mul_nonneg hG0.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg l0.le _)
  have hcw : ContinuousOn w (Icc c d) := fun t ht => (hw t ht).continuousWithinAt
  have main : ∀ a b : ℝ, a ∈ Icc c d → b ∈ Icc c d → a < b →
      |∫ t in a..b, (g t - g a) * w' t| ≤ E / (1 - q) := by
    intro a b ha hb hab
    refine (abs_young_le hs.1 hβ.1 hsβ hN0 hG0.le hw' hw hg hN ha hb hab).trans ?_
    refine div_le_div_of_nonneg_right ?_ (sub_pos.2 q1).le
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hG0.le (Real.sqrt_nonneg _))
    refine Real.rpow_le_rpow (sub_pos.2 hab).le ?_ (by linarith [hs.1, hβ.1])
    linarith [ha.1, hb.2]
  have hbound : |∫ t in x..y, (g t - g x) * w' t| ≤ E * D := by
    have E1 : E / (1 - q) ≤ E * D := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) E0
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact (main x y hx hy hxy).trans E1
    · rw [hxy, intervalIntegral.integral_same, abs_zero]
      exact mul_nonneg E0 D0.le
    · have hsub : uIcc y x ⊆ Icc c d := uIcc_subset_Icc hy hx
      have hcg : ContinuousOn g (Icc c d) := by
        intro t ht
        rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
        have h1 : Tendsto (fun u => G * |u - t| ^ β) (𝓝[Icc c d] t) (𝓝 0) := by
          have h2 : Continuous fun u : ℝ => G * |u - t| ^ β :=
            continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
              fun _ => Or.inr hβ.1.le)
          have h3 := (h2.tendsto t).mono_left (nhdsWithin_le_nhds (s := Icc c d))
          simpa [Real.zero_rpow hβ.1.ne'] using h3
        refine squeeze_zero' (Eventually.of_forall fun u => norm_nonneg _) ?_ h1
        exact eventually_mem_nhdsWithin.mono fun u hu => hg u hu t ht
      have i1 : IntervalIntegrable w' volume y x := (hw'.mono hsub).intervalIntegrable
      have i2 : IntervalIntegrable (fun t => (g t - g y) * w' t) volume y x :=
        (((hcg.mono hsub).sub continuousOn_const).mul (hw'.mono hsub)).intervalIntegrable
      have hftc : ∫ t in y..x, w' t = w x - w y := by
        have hs' : Icc y x ⊆ Icc c d := (uIcc_of_le hxy.le) ▸ hsub
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy.le (hcw.mono hs')
          (fun t ht => ?_) i1
        have htm : t ∈ Ioo c d := ⟨hy.1.trans_lt ht.1, ht.2.trans_le hx.2⟩
        exact ((hw t (Ioo_subset_Icc_self htm)).hasDerivAt
          (Icc_mem_nhds htm.1 htm.2)).hasDerivWithinAt
      have e : ∫ t in x..y, (g t - g x) * w' t =
          -((∫ t in y..x, (g t - g y) * w' t) + (g y - g x) * (w x - w y)) := by
        rw [intervalIntegral.integral_symm, ← hftc, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add i2 (i1.const_mul _)]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        ring
      have b1 := main y x hy hx hxy
      have b2 : |(g y - g x) * (w x - w y)| ≤ E := by
        have c1 : |g y - g x| ≤ G * l ^ β := by
          refine (hg y hy x hx).trans (mul_le_mul_of_nonneg_left ?_ hG0.le)
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hβ.1.le
          rw [hl, abs_le]
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
        have c2 : |w x - w y| ≤ √(holderC s * N) * l ^ (s - 1 / 2) := by
          have := sq_sub_le_of_seminorm hs.1 hcd hN0 hcw hN hx hy
          refine (Real.abs_le_sqrt this).trans (le_of_eq ?_)
          rw [← hl, mul_right_comm, Real.sqrt_mul (mul_nonneg C₂0.le hN0),
            Real.sqrt_eq_rpow (l ^ (2 * s - 1)), ← Real.rpow_mul l0.le]
          congr 2
          ring
        rw [abs_mul]
        refine (mul_le_mul c1 c2 (abs_nonneg _)
          (mul_nonneg hG0.le (Real.rpow_nonneg l0.le _))).trans (le_of_eq ?_)
        rw [hE, show s + β - 1 / 2 = β + (s - 1 / 2) by ring, Real.rpow_add l0]
        ring
      rw [e, abs_neg]
      refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
      rw [hD]
      ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  refine (ENNReal.ofReal_le_ofReal hsq).trans (le_of_eq ?_)
  have e : (E * D) ^ 2 = holderC s * D ^ 2 * G ^ 2 * l ^ (2 * s + 2 * β - 1) * N := by
    have p : (l ^ (s + β - 1 / 2)) ^ 2 = l ^ (2 * s + 2 * β - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul l0.le]
      congr 1
      push_cast
      ring
    rw [hE, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg C₂0.le hN0), p]
    ring
  rw [e, ENNReal.ofReal_mul C0.le, ENNReal.ofReal_toReal h]

end PlanarASD

end
