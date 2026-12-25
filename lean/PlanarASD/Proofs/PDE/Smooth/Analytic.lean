module

public import PlanarASD.Statements.Background.PDE.Analysis
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Sequences

/-! The quantitative identity theorem of the proof of Lemma 11.4, for real power series. A
function which is given near each grid point `k δ`, `|k δ| ≤ 2`, by a power series with
`|a m| ≤ B δ⁻¹ ^ m`, and which is `1` at the origin, has a mean square on `[1, 2]` and on
`[-2, -1]` that is bounded below by a constant depending only on `δ` and `B`. The proof is by
compactness of the coefficients. -/

public section

open Filter Topology Set
open scoped ENNReal

namespace PlanarASD

/-- The functions of the identity theorem: near each grid point a power series with
controlled coefficients. -/
private def GridSeries (δ B : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℤ, |k * δ| ≤ 2 → ∃ a : ℕ → ℝ, (∀ m, |a m| ≤ B * δ⁻¹ ^ m) ∧
    ∀ t, |t - k * δ| < δ → HasSum (fun m => a m * (t - k * δ) ^ m) (f t)

/-- A power series with `|a m| ≤ B δ⁻¹ ^ m` is analytic on the interval of radius `δ`. -/
private theorem analyticOnNhd_of_coeff {δ B c : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (ha : ∀ m, |a m| ≤ B * δ⁻¹ ^ m) {g : ℝ → ℝ}
    (hg : ∀ t, |t - c| < δ → HasSum (fun m => a m * (t - c) ^ m) (g t)) :
    AnalyticOnNhd ℝ g (Metric.ball c δ) := by
  set p := FormalMultilinearSeries.ofScalars ℝ a with hp
  have hrad : ENNReal.ofReal δ ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr' : (r : ℝ) < δ := by
      rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hr
      exact Real.lt_toNNReal_iff_coe_lt.mp hr
    refine p.le_radius_of_bound B fun n => ?_
    have hn : ‖p n‖ = |a n| := by
      rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    rw [hn]
    have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (ha 0)
    calc |a n| * (r : ℝ) ^ n ≤ B * δ⁻¹ ^ n * δ ^ n :=
          mul_le_mul (ha n) (pow_le_pow_left₀ r.coe_nonneg hr'.le n) (by positivity)
            ((abs_nonneg _).trans (ha n))
      _ = B := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, mul_one]
  have hball : HasFPowerSeriesOnBall g p c (ENNReal.ofReal δ) := by
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hδ, fun {y} hy => ?_⟩
    rw [Metric.eball_ofReal, mem_ball_zero_iff, Real.norm_eq_abs] at hy
    have h := hg (c + y) (by simpa using hy)
    simp only [add_sub_cancel_left] at h
    simpa only [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h
  have := hball.analyticOnNhd
  rwa [Metric.eball_ofReal] at this

/-- The grid intervals cover `[-2, 2]` with a margin. -/
private theorem exists_grid_point {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, 0 ≤ r ∧ r < δ ∧ ∀ t : ℝ, |t| ≤ 2 → ∃ k : ℤ, |k * δ| ≤ 2 ∧ |t - k * δ| ≤ r := by
  set K : ℤ := ⌊2 / δ⌋ with hK
  have hK0 : 0 ≤ K := Int.floor_nonneg.mpr (by positivity)
  have hK1 : (K : ℝ) * δ ≤ 2 := (le_div_iff₀ hδ).mp (Int.floor_le _)
  have hK2 : 2 < ((K : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)
  have hK0' : (0 : ℝ) ≤ K := by exact_mod_cast hK0
  refine ⟨max (δ / 2) (2 - K * δ), le_max_of_le_left (by positivity),
    max_lt (by linarith) (by nlinarith), ?_⟩
  -- it is enough to treat `t ≥ 0`
  have main : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → ∃ k : ℤ, |k * δ| ≤ 2 ∧
      |t - k * δ| ≤ max (δ / 2) (2 - K * δ) := by
    intro t ht ht2
    have hround := abs_sub_round (t / δ)
    have hround0 : (0 : ℤ) ≤ round (t / δ) := by
      rw [round_eq]
      refine Int.floor_nonneg.mpr ?_
      have : (0 : ℝ) ≤ t / δ := by positivity
      linarith
    rcases le_or_gt (round (t / δ)) K with h | h
    · refine ⟨round (t / δ), ?_, le_max_of_le_left ?_⟩
      · have h1 : (0 : ℝ) ≤ round (t / δ) := by exact_mod_cast hround0
        have h2 : (round (t / δ) : ℝ) ≤ K := by exact_mod_cast h
        rw [abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right h2 hδ.le).trans hK1
      · have e : t - round (t / δ) * δ = (t / δ - round (t / δ)) * δ := by
          rw [sub_mul, div_mul_cancel₀ _ hδ.ne']
        rw [e, abs_mul, abs_of_pos hδ]
        nlinarith
    · refine ⟨K, ?_, le_max_of_le_right ?_⟩
      · rwa [abs_of_nonneg (by positivity)]
      · have h1 : (K : ℝ) + 1 ≤ round (t / δ) := by exact_mod_cast h
        have h2 := (abs_le.mp hround).1
        have h3 : (K : ℝ) ≤ t / δ := by linarith
        have h4 : (K : ℝ) * δ ≤ t := (le_div_iff₀ hδ).mp h3
        rw [abs_of_nonneg (by linarith)]
        linarith
  intro t ht
  rcases le_total 0 t with h | h
  · exact main t h (le_of_abs_le ht)
  · obtain ⟨k, hk1, hk2⟩ := main (-t) (by linarith) (by rwa [abs_of_nonpos h] at ht)
    refine ⟨-k, by simp [neg_mul] at hk1 ⊢; exact hk1, ?_⟩
    rw [← abs_neg]
    simpa [neg_mul, neg_sub, add_comm, sub_eq_add_neg] using hk2

/-- The lower bound on one interval of length one inside `[-2, 2]`. -/
private theorem exists_lower_bound_interval (δ B : ℝ) (hδ : 0 < δ) (α : ℝ) (hα : -2 ≤ α)
    (hα' : α + 1 ≤ 2) : ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, GridSeries δ B f → f 0 = 1 →
      c ≤ ∫ t in α..(α + 1), f t ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ n : ℕ, ∃ f : ℝ → ℝ, GridSeries δ B f ∧ f 0 = 1 ∧
      ∫ t in α..(α + 1), f t ^ 2 < 1 / ((n : ℝ) + 1) := fun n => hcon _ (by positivity)
  choose f hf hf0 hfint using hstep
  -- the coefficients, and a convergent subsequence
  let ι := {k : ℤ // |k * δ| ≤ 2}
  choose a ha hsum using fun (n : ℕ) (i : ι) => hf n i.1 i.2
  have hcpt : IsCompact (univ.pi fun q : ι × ℕ =>
      Icc (-(B * δ⁻¹ ^ q.2)) (B * δ⁻¹ ^ q.2)) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun n q => a n q.1 q.2)
    fun n q _ => abs_le.mp (ha n q.1 q.2)
  have hcoef : ∀ (i : ι) (m : ℕ), Tendsto (fun n => a (φ n) i m) atTop (𝓝 (b (i, m))) :=
    fun i m => tendsto_pi_nhds.mp hlim (i, m)
  have hbb : ∀ (i : ι) (m : ℕ), |b (i, m)| ≤ B * δ⁻¹ ^ m := fun i m =>
    abs_le.mpr (hb (i, m) (mem_univ _))
  have hB : 0 ≤ B := by
    have h0 : |(0 : ℤ) * δ| ≤ 2 := by simp
    simpa using (abs_nonneg _).trans (ha 0 ⟨0, by simp⟩ 0)
  have hmaj : ∀ (i : ι) (t : ℝ) (c : ℕ → ℝ), (∀ m, |c m| ≤ B * δ⁻¹ ^ m) → ∀ m,
      ‖c m * (t - i.1 * δ) ^ m‖ ≤ B * (|t - i.1 * δ| / δ) ^ m := by
    intro i t c hc m
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, div_pow]
    calc |c m| * |t - i.1 * δ| ^ m ≤ B * δ⁻¹ ^ m * |t - i.1 * δ| ^ m := by gcongr; exact hc m
      _ = B * (|t - i.1 * δ| ^ m / δ ^ m) := by rw [inv_pow]; ring
  -- the limit function
  set g : ℝ → ℝ := fun t => limUnder atTop fun n => f (φ n) t with hg
  have hconv : ∀ (i : ι) (t : ℝ), |t - i.1 * δ| < δ →
      Tendsto (fun n => f (φ n) t) atTop (𝓝 (∑' m, b (i, m) * (t - i.1 * δ) ^ m)) := by
    intro i t ht
    have hq : |t - i.1 * δ| / δ < 1 := (div_lt_one hδ).mpr ht
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun n m => a (φ n) i m * (t - i.1 * δ) ^ m)
      (g := fun m => b (i, m) * (t - i.1 * δ) ^ m)
      (bound := fun m => B * (|t - i.1 * δ| / δ) ^ m)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left B)
      (fun m => (hcoef i m).mul_const _)
      (Eventually.of_forall fun n m => hmaj i t _ (ha (φ n) i) m)
    exact h.congr fun n => (hsum (φ n) i t ht).tsum_eq
  have hgsum : ∀ (i : ι) (t : ℝ), |t - i.1 * δ| < δ →
      HasSum (fun m => b (i, m) * (t - i.1 * δ) ^ m) (g t) := by
    intro i t ht
    have hq : |t - i.1 * δ| / δ < 1 := (div_lt_one hδ).mpr ht
    have hs : Summable fun m => b (i, m) * (t - i.1 * δ) ^ m :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hq).mul_left B)
        (hmaj i t _ (hbb i))
    have : g t = ∑' m, b (i, m) * (t - i.1 * δ) ^ m := (hconv i t ht).limUnder_eq
    rw [this]
    exact hs.hasSum
  obtain ⟨r, hr0, hr, hgrid⟩ := exists_grid_point hδ
  have hcover : ∀ t ∈ Icc (-2 : ℝ) 2, ∃ i : ι, |t - i.1 * δ| ≤ r := by
    intro t ht
    obtain ⟨k, hk, hk'⟩ := hgrid t (abs_le.mpr ht)
    exact ⟨⟨k, hk⟩, hk'⟩
  have hga : AnalyticOnNhd ℝ g (Icc (-2) 2) := by
    intro t ht
    obtain ⟨i, hi⟩ := hcover t ht
    exact analyticOnNhd_of_coeff hδ (hbb i) (fun s hs => hgsum i s hs) t
      (by rw [Metric.mem_ball, Real.dist_eq]; exact hi.trans_lt hr)
  have hsub : Icc α (α + 1) ⊆ Icc (-2 : ℝ) 2 := Icc_subset_Icc hα hα'
  have hle : α ≤ α + 1 := by linarith
  have hfc : ∀ n, ContinuousOn (f n) (Icc α (α + 1)) := by
    intro n t ht
    obtain ⟨i, hi⟩ := hcover t (hsub ht)
    exact ((analyticOnNhd_of_coeff hδ (ha n i) (fun s hs => hsum n i s hs) t
      (by rw [Metric.mem_ball, Real.dist_eq]; exact hi.trans_lt hr)).continuousAt
      ).continuousWithinAt
  have hrq : r / δ < 1 := (div_lt_one hδ).mpr hr
  have hbound : ∀ n, ∀ t ∈ Icc α (α + 1), ‖f n t ^ 2‖ ≤ (B * (1 - r / δ)⁻¹) ^ 2 := by
    intro n t ht
    obtain ⟨i, hi⟩ := hcover t (hsub ht)
    have hs := hsum n i t (hi.trans_lt hr)
    have hgeo : HasSum (fun m => B * (r / δ) ^ m) (B * (1 - r / δ)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hrq).mul_left B
    have h1 : ‖f n t‖ ≤ B * (1 - r / δ)⁻¹ := by
      rw [← hs.tsum_eq]
      refine tsum_of_norm_bounded hgeo fun m => (hmaj i t _ (ha n i) m).trans ?_
      gcongr
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have huIoc : uIoc α (α + 1) ⊆ Icc α (α + 1) := by
    rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self
  have hint : Tendsto (fun n => ∫ t in α..(α + 1), f (φ n) t ^ 2) atTop
      (𝓝 (∫ t in α..(α + 1), g t ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (B * (1 - r / δ)⁻¹) ^ 2) (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => Eventually.of_forall fun t ht => hbound _ t (huIoc ht))
      intervalIntegrable_const (Eventually.of_forall fun t ht => ?_)
    · exact (((hfc (φ n)).pow 2).mono huIoc).aestronglyMeasurable measurableSet_uIoc
    · obtain ⟨i, hi⟩ := hcover t (hsub (huIoc ht))
      have h := hconv i t (hi.trans_lt hr)
      rw [(hgsum i t (hi.trans_lt hr)).tsum_eq] at h
      exact h.pow 2
  have hzero : ∫ t in α..(α + 1), g t ^ 2 = 0 := by
    refine tendsto_nhds_unique hint ?_
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg hle fun t _ => sq_nonneg _)
      (fun n => (hfint (φ n)).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hg0 : ∀ t ∈ Ioo α (α + 1), g t = 0 := by
    intro t ht
    by_contra hne
    have hpos := intervalIntegral.integral_pos (f := fun s => g s ^ 2) (a := α) (b := α + 1)
      (by linarith) ((hga.continuousOn.mono hsub).pow 2) (fun s _ => sq_nonneg _)
      ⟨t, Ioo_subset_Icc_self ht, by positivity⟩
    exact hpos.ne' hzero
  have hmid : α + 1 / 2 ∈ Ioo α (α + 1) := ⟨by linarith, by linarith⟩
  have hev : g =ᶠ[𝓝 (α + 1 / 2)] 0 :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hmid) hg0
  have hall := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
    (hsub (Ioo_subset_Icc_self hmid)) hev
  have h0 : g 0 = 0 := hall ⟨by norm_num, by norm_num⟩
  have h1 : g 0 = 1 := by
    rw [hg]
    exact (tendsto_const_nhds.congr fun n => (hf0 (φ n)).symm).limUnder_eq
  exact zero_ne_one (h0.symm.trans h1)

/-- The quantitative identity theorem of the proof of Lemma 11.4, for real power series. -/
theorem exists_analytic_lower_bound (δ B : ℝ) (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ,
    (∀ k : ℤ, |k * δ| ≤ 2 → ∃ a : ℕ → ℝ, (∀ m, |a m| ≤ B * δ⁻¹ ^ m) ∧
      ∀ t, |t - k * δ| < δ → HasSum (fun m => a m * (t - k * δ) ^ m) (f t)) → f 0 = 1 →
    c ≤ (∫ t in (1 : ℝ)..2, f t ^ 2) ∧ c ≤ ∫ t in (-2 : ℝ)..(-1), f t ^ 2 := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_lower_bound_interval δ B hδ 1 (by norm_num) (by norm_num)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_lower_bound_interval δ B hδ (-2) (by norm_num) (by norm_num)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun f hf h0 => ⟨(min_le_left _ _).trans ?_,
    (min_le_right _ _).trans ?_⟩⟩
  · simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h₁ f hf h0
  · simpa [show (-2 : ℝ) + 1 = -1 by norm_num] using h₂ f hf h0

/-- `AnalyticLowerBound.Stmt`, from `exists_analytic_lower_bound`. -/
theorem AnalyticLowerBound.proof : AnalyticLowerBound.Stmt :=
  fun δ B hδ => exists_analytic_lower_bound δ B hδ

end PlanarASD
