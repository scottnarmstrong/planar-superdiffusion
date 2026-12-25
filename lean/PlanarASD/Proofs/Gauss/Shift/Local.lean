module

public import PlanarASD.Statements.Background.Gauss.Shift
import PlanarASD.Proofs.Gauss.Shift.Average
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Prod

/-! # Localized shifts

Proof of `LocalShift.Stmt` (Lemma 4.4 (iv)). The function `h` is given by the formula of
the paper, with the whole mass of `μ` for `μ₀`. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD

open Shift

/-- Lemma 4.4 (iv). -/
theorem LocalShift.proof : LocalShift.Stmt := by
  intro φ μ _ hφ hμ γ hγ F hF hFc m A₀ hA ε hε
  have hφc : Continuous φ := hφ.contDiff.continuous
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.hasCompactSupport
  have hFcont : Continuous F := hF.continuous
  have hμ0 : 0 < μ.real univ := by
    have : NeZero μ := ⟨hμ.ne_zero⟩
    exact measureReal_univ_pos
  set Z : ℝ := μ.real univ * ∫ v, φ v with hZ
  have hZ0 : Z ≠ 0 := mul_ne_zero hμ0.ne' hφ.integral_ne_zero
  have hμI : ∀ᵐ u ∂μ, u ∈ Icc (1 / 3 : ℝ) 1 := mem_ae_iff.2 hμ.concentrated
  have hμ01 : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1 :=
    hμI.mono fun u hu => ⟨le_trans (by norm_num) hu.1, hu.2⟩
  have hA0 : 0 < A₀ := by
    by_contra h
    refine hφ.integral_ne_zero ?_
    have : φ = 0 := funext fun x => hA x (le_trans (not_lt.1 h) (norm_nonneg x))
    simp [this]
  have hDj : ∀ j : ℕ, ∃ L : ℝ≥0, LipschitzWith L (iteratedFDeriv ℝ j F) := by
    intro j
    have hs : ContDiff ℝ 1 (iteratedFDeriv ℝ j F) :=
      hF.iteratedFDeriv_right (i := j) (m := 1) (by exact_mod_cast le_top)
    exact hs.lipschitzWith_of_hasCompactSupport (hFc.iteratedFDeriv j) one_ne_zero
  choose L hL using hDj
  set K : ℝ := |Z⁻¹| * (μ.real univ * ∫ v, ‖φ v‖) with hK
  have hK0 : 0 ≤ K :=
    mul_nonneg (abs_nonneg _) (mul_nonneg hμ0.le (integral_nonneg fun _ => norm_nonneg _))
  set B : ℝ := K * (∑ j ∈ Finset.range (m + 1), (L j : ℝ)) * A₀ with hB
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg hK0 (Finset.sum_nonneg fun j _ => (L j).coe_nonneg)) hA0.le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 3 : ℝ) ^ N < ε / (B + 1) :=
    exists_pow_lt_of_lt_one (div_pos hε (by linarith)) (by norm_num)
  refine ⟨-(N : ℤ), by omega, fun n hn => ?_⟩
  set r : ℝ := (3 : ℝ) ^ n with hr
  have hr0 : 0 < r := zpow_pos (by norm_num) n
  have hrN : r ≤ (1 / 3 : ℝ) ^ N := by
    have : (1 / 3 : ℝ) ^ N = (3 : ℝ) ^ (-(N : ℤ)) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [this]
    exact zpow_le_zpow_right₀ (by norm_num) hn
  have hrB : B * r ≤ ε := by
    have h1 : r * (B + 1) ≤ ε := (le_div_iff₀ (by linarith)).1 (hrN.trans hN.le)
    nlinarith
  obtain ⟨BF, hBF⟩ := hFcont.bounded_above_of_compact_support hFc
  obtain ⟨Bφ, hBφ⟩ := hφc.bounded_above_of_compact_support hφ.hasCompactSupport
  obtain ⟨R, hR⟩ : ∃ R : ℝ, tsupport F ⊆ Metric.closedBall 0 R :=
    hFc.isCompact.isBounded.subset_closedBall 0
  set T : Set NoisePoint := ({n} : Set ℤ) ×ˢ (Icc (1 / 3 : ℝ) 1 ×ˢ (univ : Set Plane)) with hT
  set h0 : NoisePoint → ℝ :=
    T.indicator fun p => Z⁻¹ * scale p ^ (-γ) * F (physicalPoint p) with hh0
  have hTm : MeasurableSet T :=
    (measurableSet_singleton n).prod (measurableSet_Icc.prod MeasurableSet.univ)
  have h3 : Measurable fun p : NoisePoint => (3 : ℝ) ^ p.1 :=
    (measurable_from_top (f := fun k : ℤ => (3 : ℝ) ^ k)).comp measurable_fst
  have hs : Measurable scale := h3.mul (measurable_fst.comp measurable_snd)
  have hpp : Measurable physicalPoint := hs.smul (measurable_snd.comp measurable_snd)
  have hh0m : Measurable h0 :=
    ((measurable_const.mul (hs.pow_const _)).mul (hFcont.measurable.comp hpp)).indicator hTm
  set S : Set NoisePoint := ({n} : Set ℤ) ×ˢ
    (Icc (1 / 3 : ℝ) 1 ×ˢ Metric.closedBall (0 : Plane) (R / (r / 3))) with hS
  have hSm : MeasurableSet S :=
    (measurableSet_singleton n).prod (measurableSet_Icc.prod measurableSet_closedBall)
  have hSfin : noiseMeasure μ S ≠ ∞ := by
    rw [hS, noiseMeasure, Measure.prod_prod, Measure.prod_prod, Measure.count_singleton, one_mul]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne
  have hscale : ∀ p ∈ T, r / 3 ≤ scale p ∧ 0 < scale p := by
    intro p hp
    have h1 : p.1 = n := hp.1
    have h2 : p.2.1 ∈ Icc (1 / 3 : ℝ) 1 := hp.2.1
    have h3 : r / 3 ≤ scale p := by
      rw [scale, h1, ← hr, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left h2.1 hr0.le
    exact ⟨h3, lt_of_lt_of_le (by positivity) h3⟩
  have hsupp : ∀ p ∈ T, F (physicalPoint p) ≠ 0 → p ∈ S := by
    intro p hp hne
    refine ⟨hp.1, hp.2.1, ?_⟩
    have h1 : ‖physicalPoint p‖ ≤ R := by
      simpa using hR (subset_tsupport F hne)
    have h2 := (hscale p hp)
    rw [physicalPoint, norm_smul, Real.norm_of_nonneg h2.2.le] at h1
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right h2.1 (norm_nonneg _)).trans h1
  set Bh : ℝ := |Z⁻¹| * (r / 3) ^ (-γ) * BF with hBh
  have hBF0 : 0 ≤ BF := (norm_nonneg _).trans (hBF 0)
  have hBh0 : 0 ≤ Bh :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)) hBF0
  have hh0L : MemLp h0 2 (noiseMeasure μ) := by
    refine MemLp.of_le (memLp_indicator_const 2 hSm Bh (Or.inr hSfin)) hh0m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ T
    swap
    · simp [hh0, indicator_of_notMem hp]
    by_cases hF0 : F (physicalPoint p) = 0
    · simp [hh0, indicator_of_mem hp, hF0]
    have h1 := hscale p hp
    rw [indicator_of_mem (hsupp p hp hF0), Real.norm_of_nonneg hBh0]
    simp only [hh0, indicator_of_mem hp]
    rw [norm_mul, norm_mul, Real.norm_eq_abs Z⁻¹,
      Real.norm_of_nonneg (Real.rpow_nonneg h1.2.le _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) h1.1 (by linarith [hγ.1])) (abs_nonneg _))
      (hBF _) (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
  set F' : Plane → ℝ := fun x => Z⁻¹ * translateMean μ φ r F x with hF'
  have hF's : ContDiff ℝ (⊤ : ℕ∞) F' :=
    contDiff_const.mul (contDiff_translateMean hφi hφc hF hFc)
  refine ⟨hh0L.toLp h0, F', ?_, ?_, hF's, ?_, ?_⟩
  · refine hh0L.coeFn_toLp.mono fun p hp hne => ?_
    rw [hp] at hne
    have h1 : p ∈ T := mem_of_indicator_ne_zero hne
    rw [hh0, indicator_of_mem h1] at hne
    exact ⟨h1.1, subset_tsupport F (right_ne_zero_of_mul hne)⟩
  · intro x
    set g : NoisePoint → ℝ := fun p => tildeKernel γ φ x p * h0 p with hg
    have hn0 : ¬ 0 < n := by omega
    have hgT : ∀ p ∈ T, g p = Z⁻¹ * (φ ((scale p)⁻¹ • x - p.2.2) * F (physicalPoint p)) := by
      intro p hp
      have h1 : ¬ 0 < p.1 := by
        rw [show p.1 = n from hp.1]
        exact hn0
      have h2 := (hscale p hp).2
      have h4 : scale p ^ γ * scale p ^ (-γ) = 1 := by
        rw [← Real.rpow_add h2, add_neg_cancel, Real.rpow_zero]
      simp only [hg, hh0, indicator_of_mem hp, tildeKernel, ite_eq_right h1, sub_zero,
        shellKernel]
      linear_combination
        (Z⁻¹ * φ ((scale p)⁻¹ • x - p.2.2) * F (physicalPoint p)) * h4
    have hg0 : ∀ p ∉ T, g p = 0 := fun p hp => by simp [hg, hh0, indicator_of_notMem hp]
    have hgm : Measurable g := by
      have h1 : Measurable (shellKernel γ φ x) :=
        (hs.pow_const γ).mul (hφc.measurable.comp
          ((hs.inv.smul_const x).sub (measurable_snd.comp measurable_snd)))
      have h2 : Measurable (shellKernel γ φ 0) :=
        (hs.pow_const γ).mul (hφc.measurable.comp
          ((hs.inv.smul_const 0).sub (measurable_snd.comp measurable_snd)))
      have h4 : Measurable fun p : NoisePoint => if 0 < p.1 then shellKernel γ φ 0 p else 0 :=
        Measurable.ite (measurable_fst (MeasurableSet.of_discrete (s := Ioi (0 : ℤ)))) h2
          measurable_const
      exact (h1.sub h4).mul hh0m
    have hgi : Integrable g (noiseMeasure μ) := by
      refine Integrable.mono' (g := S.indicator fun _ => |Z⁻¹| * (Bφ * BF))
        ((integrable_indicator_iff hSm).2 (integrableOn_const hSfin)) hgm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      have hBφ0 : 0 ≤ Bφ := (norm_nonneg _).trans (hBφ 0)
      have hnn : 0 ≤ S.indicator (fun _ => |Z⁻¹| * (Bφ * BF)) p :=
        indicator_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg hBφ0 hBF0)) _
      by_cases hp : p ∈ T
      swap
      · rw [hg0 p hp, norm_zero]
        exact hnn
      by_cases hF0 : F (physicalPoint p) = 0
      · rw [hgT p hp, hF0, mul_zero, mul_zero, norm_zero]
        exact hnn
      rw [indicator_of_mem (hsupp p hp hF0), hgT p hp, norm_mul, norm_mul,
        Real.norm_eq_abs Z⁻¹]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hBφ _) (hBF _) (norm_nonneg _) hBφ0)
        (abs_nonneg _)
    have h1 : ∫ p, tildeKernel γ φ x p * (hh0L.toLp h0 : NoiseSpace μ) p ∂noiseMeasure μ =
        ∫ p, g p ∂noiseMeasure μ :=
      integral_congr_ae (hh0L.coeFn_toLp.mono fun p hp => by simp only [hg, hp])
    have hfib : Integrable (fun q : ℝ × Plane => g (n, q)) (μ.prod volume) :=
      Measure.ae_count_iff.1 (Integrable.prod_right_ae hgi) n
    have h2 : ∫ p, g p ∂noiseMeasure μ = ∫ q : ℝ × Plane, g (n, q) ∂μ.prod volume := by
      rw [noiseMeasure] at hgi ⊢
      rw [integral_prod _ hgi, integral_countable hgi.integral_prod_left,
        tsum_eq_single n fun k hk => ?_]
      · rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      · have : ∀ q : ℝ × Plane, g (k, q) = 0 := fun q => hg0 _ fun h => hk h.1
        simp [this]
    have h4 : ∀ᵐ u ∂μ, ∫ y : Plane, g (n, u, y) =
        Z⁻¹ * ∫ v : Plane, φ v * F (x - (r * u) • v) := by
      filter_upwards [hμI] with u hu
      have h5 : ∀ y : Plane, g (n, u, y) =
          Z⁻¹ * (φ ((r * u)⁻¹ • x - y) * F ((r * u) • y)) := fun y =>
        hgT (n, u, y) ⟨rfl, hu, mem_univ _⟩
      have hru : r * u ≠ 0 :=
        (mul_pos hr0 (lt_of_lt_of_le (by norm_num) hu.1)).ne'
      have h6 := integral_sub_left_eq_self (fun v : Plane => φ v * F (x - (r * u) • v))
        volume ((r * u)⁻¹ • x)
      have h7 : ∀ y : Plane, x - (r * u) • ((r * u)⁻¹ • x - y) = (r * u) • y := fun y => by
        rw [smul_sub, smul_inv_smul₀ hru, sub_sub_cancel]
      simp only [h7] at h6
      simp only [h5]
      rw [integral_const_mul, h6]
    have h8 : translateMean μ φ r F x = ∫ u, ∫ v : Plane, φ v * F (x - (r * u) • v) ∂volume ∂μ :=
      integral_prod _ (integrable_translate hφi hφc hFcont hFc x)
    rw [h1, h2, integral_prod _ hfib, integral_congr_ae h4, integral_const_mul, ← h8]
  · intro j hj x
    refine (norm_iteratedFDeriv_translateMean_sub_le hφi hφc hA hr0.le hμ01 hZ hZ0 hF hFc j
      (hL j) x).trans (le_trans ?_ hrB)
    have h1 : (L j : ℝ) ≤ ∑ i ∈ Finset.range (m + 1), (L i : ℝ) :=
      Finset.single_le_sum (f := fun i => (L i : ℝ)) (fun i _ => (L i).coe_nonneg)
        (Finset.mem_range.2 (by omega))
    calc K * (L j) * (A₀ * r) ≤ K * (∑ i ∈ Finset.range (m + 1), (L i : ℝ)) * (A₀ * r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hK0)
            (mul_nonneg hA0.le hr0.le)
      _ = B * r := by rw [hB]; ring
  · refine closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening
    by_contra hxn
    refine hx ?_
    have h1 : translateMean μ φ r F x = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hae : ∀ᵐ q : ℝ × Plane ∂μ.prod volume, q.1 ∈ Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae hμ01
      filter_upwards [hae] with q hq
      simp only [Pi.zero_apply, smul_eq_mul]
      by_contra h
      have hv : ‖q.2‖ ≤ A₀ := (not_le.1 fun h' => left_ne_zero_of_mul h (hA _ h')).le
      refine hxn (Metric.mem_cthickening_of_dist_le x (x - (r * q.1) • q.2) _ _
        (subset_tsupport F (right_ne_zero_of_mul h)) ?_)
      rw [dist_self_sub_right, norm_smul, Real.norm_of_nonneg (mul_nonneg hr0.le hq.1),
        mul_comm A₀]
      exact mul_le_mul (mul_le_of_le_one_right hr0.le hq.2) hv (norm_nonneg _) hr0.le
    simp only [hF', h1, mul_zero]

end PlanarASD
