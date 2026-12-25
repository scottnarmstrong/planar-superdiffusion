module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PlanarASD.Defs.Units
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # One step of the iteration in Proposition 13.7, and the iteration

The deterministic facts behind the proof of Proposition 13.7: averages in time of a function that is
continuous in `(t, x)` for `t > 0`, the sum of (13.25) over the dyadic lengths, and the iteration
over the times `t 2^{-n}`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PlanarASD.DensityDecayTools

/-- The square of the `L²` norm. -/
theorem sq_eLpNorm_two {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- An `L²` norm is at most `c` if the integral of the square is at most `c²`. -/
theorem eLpNorm_two_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f : α → ℝ} {c : ℝ}
    (hf : AEStronglyMeasurable f μ) (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal (c ^ 2)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal c := by
  rw [← sq_eLpNorm_two hf, ENNReal.ofReal_pow hc] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

/-- The square of the `L²` norm on a product. -/
theorem sq_eLpNorm_two_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] {f : α × β → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm f 2 (μ.prod ν) ^ 2 = ∫⁻ a, ∫⁻ b, ENNReal.ofReal (f (a, b) ^ 2) ∂ν ∂μ := by
  rw [sq_eLpNorm_two hf]
  exact lintegral_prod _ (hf.aemeasurable.pow_const 2).ennreal_ofReal

/-- The averages in time are measurable in `(s, y)`. -/
theorem aestronglyMeasurable_timeMean {u : ℝ → Plane → ℝ} {Λ I : Set Plane} {J : Set ℝ}
    (hΛ : MeasurableSet Λ) (hJ : MeasurableSet J) (hI : MeasurableSet I) (hJ0 : J ⊆ Ioi 0)
    (hcont : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ Λ)) (hzero : ∀ t, ∀ y ∉ Λ, u t y = 0)
    {h : ℝ} :
    AEStronglyMeasurable (fun q : ℝ × Plane => timeMean h u q.1 q.2)
      ((volume.restrict J).prod (volume.restrict I)) := by
  classical
  set v : ℝ × Plane → ℝ := (Ioi 0 ×ˢ Λ).piecewise (Function.uncurry u) 0 with hv
  have hvm : Measurable v :=
    hcont.measurable_piecewise continuousOn_const (measurableSet_Ioi.prod hΛ)
  have hvu : ∀ τ y, 0 < τ → v (τ, y) = u τ y := by
    intro τ y hτ
    by_cases hy : y ∈ Λ
    · rw [hv, piecewise_eq_of_mem _ _ _ (mk_mem_prod (mem_Ioi.2 hτ) hy)]
      rfl
    · rw [hv, piecewise_eq_of_notMem _ _ _ fun h => hy h.2, hzero τ y hy]
      rfl
  have hS : MeasurableSet {p : (ℝ × Plane) × ℝ | p.2 ∈ Ioc p.1.1 (p.1.1 + h)} :=
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_fst.comp measurable_fst).add_const h))
  set F : (ℝ × Plane) × ℝ → ℝ :=
    {p : (ℝ × Plane) × ℝ | p.2 ∈ Ioc p.1.1 (p.1.1 + h)}.indicator fun p => v (p.2, p.1.2) with hF
  have hFm : StronglyMeasurable F :=
    ((hvm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator
      hS).stronglyMeasurable
  have hw : StronglyMeasurable fun q : ℝ × Plane => h⁻¹ * ∫ τ, F (q, τ) :=
    (hFm.integral_prod_right' (ν := volume)).const_mul _
  refine hw.aestronglyMeasurable.congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (hJ.prod hI)] with q hq
  have hs : 0 < q.1 := hJ0 hq.1
  change h⁻¹ * ∫ τ, F (q, τ) = h⁻¹ * ∫ τ in Ioc q.1 (q.1 + h), u τ q.2
  congr 1
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  change (Ioc q.1 (q.1 + h)).indicator (fun τ => v (τ, q.2)) τ =
    (Ioc q.1 (q.1 + h)).indicator (fun τ => u τ q.2) τ
  by_cases hτ : τ ∈ Ioc q.1 (q.1 + h)
  · rw [indicator_of_mem hτ, indicator_of_mem hτ, hvu τ q.2 (hs.trans hτ.1)]
  · rw [indicator_of_notMem hτ, indicator_of_notMem hτ]

/-- The averages over short intervals converge to the function. -/
theorem tendsto_timeMean {u : ℝ → Plane → ℝ} {y : Plane} (hcont : ContinuousOn (u · y) (Ioi 0))
    {s : ℝ} (hs : 0 < s) : Tendsto (fun h => timeMean h u s y) (𝓝[>] 0) (𝓝 (u s y)) := by
  have hat : ContinuousAt (u · y) s := hcont.continuousAt (Ioi_mem_nhds hs)
  have hint : ∀ b, 0 < b → IntervalIntegrable (u · y) volume s b := fun b hb =>
    (hcont.mono fun τ hτ => (lt_min hs hb).trans_le hτ.1).intervalIntegrable
  have hd : HasDerivAt (fun b => ∫ τ in s..b, u τ y) (u s y) s :=
    intervalIntegral.integral_hasDerivAt_right (hint s hs)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi s hs) hat
  refine hd.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : 0 < h := hh
  rw [intervalIntegral.integral_same, sub_zero, smul_eq_mul, timeMean,
    intervalIntegral.integral_of_le (by linarith)]

/-- The sum of (13.25) over the lengths `2^{-j} h₀`, proof of Proposition 13.7. -/
theorem eLpNorm_sub_timeMean_le {u : ℝ → Plane → ℝ} {Λ : Set Plane} {J : Set ℝ}
    (hΛ : MeasurableSet Λ) (hJ : MeasurableSet J) (hJ0 : J ⊆ Ioi 0)
    (hcont : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ Λ)) (hzero : ∀ t, ∀ y ∉ Λ, u t y = 0)
    {h₀ M : ℝ} (hh₀ : 0 < h₀) (hM : 0 ≤ M)
    (hhalf : ∀ h, 0 < h → h ≤ h₀ →
      eLpNorm (fun q : ℝ × Plane => timeMean h u q.1 q.2 - timeMean (2 * h) u q.1 q.2) 2
        ((volume.restrict J).prod (volume.restrict Λ)) ≤
      ENNReal.ofReal (M * (h / h₀) ^ (1 / 3 : ℝ))) :
    eLpNorm (fun q : ℝ × Plane => u q.1 q.2 - timeMean h₀ u q.1 q.2) 2
      ((volume.restrict J).prod (volume.restrict Λ)) ≤ ENNReal.ofReal (4 * M) := by
  set ν := (volume.restrict J).prod (volume.restrict Λ) with hν
  set G : ℕ → ℝ × Plane → ℝ := fun j q => timeMean (h₀ / 2 ^ j) u q.1 q.2 with hG
  have hGm : ∀ j, AEStronglyMeasurable (G j) ν := fun j =>
    aestronglyMeasurable_timeMean hΛ hJ hΛ hJ0 hcont hzero
  have hG0 : ∀ q : ℝ × Plane, G 0 q = timeMean h₀ u q.1 q.2 := fun q => by
    rw [hG]
    simp
  have hum : AEStronglyMeasurable (Function.uncurry u) ν := by
    rw [hν, Measure.prod_restrict]
    exact (hcont.mono (prod_mono hJ0 Subset.rfl)).aestronglyMeasurable (hJ.prod hΛ)
  have hmem : ∀ᵐ q ∂ν, q.1 ∈ J ∧ q.2 ∈ Λ := by
    rw [hν, Measure.prod_restrict]
    exact ae_restrict_mem (hJ.prod hΛ)
  have hlim : ∀ᵐ q ∂ν, Tendsto (fun n => G n q - G 0 q) atTop
      (𝓝 (u q.1 q.2 - timeMean h₀ u q.1 q.2)) := by
    filter_upwards [hmem] with q hq
    have hc : ContinuousOn (u · q.2) (Ioi 0) :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ => ⟨hτ, hq.2⟩
    have h0 : Tendsto (fun n : ℕ => h₀ / 2 ^ n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      · exact div_pos hh₀ (by positivity)
    simp only [hG0]
    exact ((tendsto_timeMean hc (hJ0 hq.1)).comp h0).sub_const _
  set x : ℝ := (1 / 2 : ℝ) ^ (1 / 3 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx45 : x ≤ 4 / 5 := by
    refine (pow_le_pow_iff_left₀ hx0 (by norm_num) three_ne_zero).1 ?_
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    norm_num
  have hstep : ∀ j : ℕ, eLpNorm (G (j + 1) - G j) 2 ν ≤ ENNReal.ofReal (M * x ^ (j + 1)) := by
    intro j
    have e2 : 2 * (h₀ / 2 ^ (j + 1)) = h₀ / 2 ^ j := by
      rw [pow_succ]
      ring
    have h := hhalf (h₀ / 2 ^ (j + 1)) (div_pos hh₀ (by positivity))
      (div_le_self hh₀.le (one_le_pow₀ one_le_two))
    rw [e2] at h
    have e : (h₀ / 2 ^ (j + 1) / h₀) ^ (1 / 3 : ℝ) = x ^ (j + 1) := by
      rw [div_div_cancel_left' hh₀.ne', hx, ← inv_pow, ← one_div,
        ← Real.rpow_pow_comm (by norm_num)]
    rw [e] at h
    exact h
  have hsum : ∀ n, eLpNorm (fun q => G n q - G 0 q) 2 ν ≤ ENNReal.ofReal (4 * M) := by
    intro n
    have e : (fun q => G n q - G 0 q) = ∑ j ∈ Finset.range n, (G (j + 1) - G j) := by
      rw [Finset.sum_range_sub G]
      rfl
    rw [e]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine (Finset.sum_le_sum fun j _ => hstep j).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hM (pow_nonneg hx0 _),
      ← Finset.mul_sum, mul_comm 4 M]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM)
    have h1 : ∑ j ∈ Finset.range n, x ^ (j + 1) = x * ∑ j ∈ Finset.range n, x ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => pow_succ' x j
    have h2 : ∑ j ∈ Finset.range n, x ^ j ≤ 5 := by
      clear h1 e
      induction n with
      | zero => simp
      | succ n ih =>
        rw [geom_sum_succ]
        have := mul_le_mul hx45 ih (Finset.sum_nonneg fun j _ => pow_nonneg hx0 _) (by norm_num)
        linarith
    rw [h1]
    exact (mul_le_mul hx45 h2 (Finset.sum_nonneg fun j _ => pow_nonneg hx0 _)
      (by norm_num)).trans_eq (by norm_num)
  have hlm : AEStronglyMeasurable (fun q : ℝ × Plane => u q.1 q.2 - timeMean h₀ u q.1 q.2) ν :=
    hum.sub (aestronglyMeasurable_timeMean hΛ hJ hΛ hJ0 hcont hzero)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hGm n).sub (hGm 0)) _ hlm hlim).trans ?_
  exact liminf_le_of_le (h := fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hsum n))

/-- The iteration of the proof of Proposition 13.7: a gain `1/8` against a loss `2`, and a crude
bound for small times. -/
theorem iteration {a b : ℕ → ℝ} {K : ℝ} (hb0 : 0 ≤ b 0)
    (hstep : ∀ n, a n ≤ 1 / 8 * a (n + 1) + b n) (hb : ∀ n, b n ≤ 2 ^ n * b 0)
    (htail : ∀ n, a n ≤ K * 2 ^ n) : a 0 ≤ 2 * b 0 := by
  have hind : ∀ n, a 0 ≤ (2 - 2 * (1 / 4) ^ n) * b 0 + (1 / 8) ^ n * a n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      refine ih.trans ?_
      have h1 := mul_le_mul_of_nonneg_left ((hstep n).trans
        (add_le_add_right (hb n) _)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) n)
      have h2 : (1 / 8 : ℝ) ^ n * 2 ^ n = (1 / 4) ^ n := by
        rw [← mul_pow]
        norm_num
      have h3 := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n) hb0
      rw [mul_add, ← mul_assoc ((1 / 8 : ℝ) ^ n) (2 ^ n), h2] at h1
      rw [pow_succ (1 / 4 : ℝ), pow_succ (1 / 8 : ℝ)]
      linear_combination h1 + (1 / 2) * h3
  have hlim : Tendsto (fun n : ℕ => 2 * b 0 + K * (1 / 4) ^ n) atTop (𝓝 (2 * b 0 + K * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).const_mul K)
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n => (hind n).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hb0
  · refine (mul_le_mul_of_nonneg_left (htail n) (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← mul_pow]
    norm_num

end PlanarASD.DensityDecayTools
