module

public import PlanarASD.Statements.Counting.Dimension
public import PlanarASD.Statements.Counting.OneSquare
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Field.Shells
public import PlanarASD.Statements.Background.Gauss.Shift
public import PlanarASD.Statements.Background.Topology.Paths
public import PlanarASD.Proofs.Counting.AssemblyCounts
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Assembly of Proposition 7.1: Lipschitz paths from the many scales, and the case `D ≤ 1`. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- A Lipschitz path that is not constant has a point with a derivative that is not zero, proof of
Proposition 7.1. -/
theorem exists_hasDerivAt_ne_zero {g : ℝ → Plane} {K : ℝ≥0} (hg : LipschitzWith K g) {a b : ℝ}
    (hab : g a ≠ g b) : ∃ (u : ℝ) (v : Plane), HasDerivAt g v u ∧ v ≠ 0 := by
  by_contra! h
  have h1 : ∀ᵐ x : ℝ, HasDerivAt g 0 x := by
    filter_upwards [hg.ae_differentiableAt_real] with x hx
    have := hx.hasDerivAt
    rwa [h x _ this] at this
  have h2 := (hg.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  obtain ⟨C, hC⟩ := h2.const_of_ae_hasDerivAt_zero (h1.mono fun x hx _ => hx)
  exact hab ((hC a left_mem_uIcc).trans (hC b right_mem_uIcc).symm)

/-- A point of the grid `3^{-n} ℤ²` near `x`. -/
theorem exists_grid_point (n : ℕ) (x : Plane) : ∃ m : Fin 2 → ℤ,
    ‖x - ((3 : ℝ) ^ n)⁻¹ • (WithLp.toLp 2 fun i => (m i : ℝ) : Plane)‖ ≤ 2 * ((3 : ℝ) ^ n)⁻¹ := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  refine ⟨fun i => ⌊3 ^ n * x i⌋, ?_⟩
  have h1 : ∀ i, |(x - ((3 : ℝ) ^ n)⁻¹ • (WithLp.toLp 2 fun i => ((⌊3 ^ n * x i⌋ : ℤ) : ℝ) :
      Plane)) i| ≤ ((3 : ℝ) ^ n)⁻¹ := by
    intro i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have h2 : x i - ((3 : ℝ) ^ n)⁻¹ * ⌊3 ^ n * x i⌋ =
        ((3 : ℝ) ^ n)⁻¹ * Int.fract (3 ^ n * x i) := by
      rw [Int.fract]
      field_simp
    rw [h2, abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h2 := mul_self_le_mul_self (abs_nonneg _) (h1 0)
  have h4 := mul_self_le_mul_self (abs_nonneg _) (h1 1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith

/-- "Lipschitz paths", proof of Proposition 7.1: near a point with a derivative the event `ℒ_δ(y,s)`
occurs if `y` is close to the point in the scale `s`. -/
theorem mem_alignedLevel {g : ℝ → Plane} {u : ℝ} {v : Plane} (hg : HasDerivAt g v u) (hv : v ≠ 0)
    {f : C(Plane, ℝ)} {h : ℝ} (hf : ∀ t, f (g t) = h) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ → ∀ y : Plane, ‖g u - y‖ ≤ δ / 2 * s →
      f ∈ alignedLevel k δ y s := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 hg).def (show 0 < δ * ‖v‖ / 4 by positivity)
  obtain ⟨τ, hτ, h1⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨τ * ‖v‖ / 2, by positivity, fun s hs hs₀ y hy => ?_⟩
  refine ⟨‖v‖⁻¹ • v, fun i => g (u + (1 + (i + 1) / (k + 1) : ℝ) * s / ‖v‖), ?_, fun i => ?_,
    fun i j => (hf _).trans (hf _).symm⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
  set a : ℝ := 1 + (i + 1) / (k + 1) with ha
  have ha0 : 0 < a := by positivity
  have ha2 : a ≤ 2 := by
    have : ((i : ℕ) : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ i.2.le
    have : ((i : ℕ) + 1 : ℝ) / (k + 1) ≤ 1 := (div_le_one (by positivity)).2 this
    linarith
  have hτ' : a * s / ‖v‖ < τ := by
    rw [div_lt_iff₀ hv0]
    nlinarith
  have hpos : 0 < a * s / ‖v‖ := by positivity
  have h2 := h1 (y := a * s / ‖v‖) (by rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos])
  rw [Real.norm_eq_abs, abs_of_pos hpos] at h2
  have h3 : δ * ‖v‖ / 4 * (a * s / ‖v‖) ≤ δ / 2 * s := by
    have : δ * ‖v‖ / 4 * (a * s / ‖v‖) = δ / 4 * s * a := by field_simp
    rw [this]
    nlinarith [mul_pos hδ hs]
  have h4 : g (u + a * s / ‖v‖) - (y + (a * s) • ‖v‖⁻¹ • v) =
      (g (u + a * s / ‖v‖) - g u - (a * s / ‖v‖) • v) + (g u - y) := by
    rw [smul_smul, ← div_eq_mul_inv]
    abel
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **Assembly of Proposition 7.1, second part**. -/
theorem NoLipschitzLevel.proof_of (hM : ManyScales.Stmt) : NoLipschitzLevel.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ
  obtain ⟨k, δ, hδ, -, hM⟩ := hM φ μ hφ hμ γ hγ
  filter_upwards [hM Ω P ψ hψ] with ω hω c ⟨K, hK⟩ ⟨h, hh⟩ s t
  by_contra hst
  set g : ℝ → Plane := fun u => c (projIcc 0 1 zero_le_one u) with hg
  have hgL : LipschitzWith K g := by
    have := hK.comp (LipschitzWith.projIcc (zero_le_one' ℝ))
    rwa [mul_one] at this
  obtain ⟨u, v, huv, hv⟩ := exists_hasDerivAt_ne_zero hgL (a := s) (b := t)
    (by simpa [hg] using hst)
  obtain ⟨s₀, hs₀, hlev⟩ := mem_alignedLevel huv hv (f := ψ ω) (h := h) (fun t => hh _) k hδ
  obtain ⟨R, hR⟩ := exists_nat_ge (‖g u‖ + 2)
  have h3 : Tendsto (fun n : ℕ => ((3 : ℝ) ^ (1 / 3 : ℝ))⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num)))
  obtain ⟨n, hn, hn1, hn2⟩ := ((hω R).and ((h3.eventually_lt_const hs₀).and
    (h3.eventually_lt_const (show 0 < δ / 4 by positivity)))).exists
  obtain ⟨m, hm⟩ := exists_grid_point n (g u)
  set y : Plane := ((3 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 fun i => (m i : ℝ) with hy
  have h3n : ((3 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨j, hj1, hj2, hj⟩ := hn m (by
    have := norm_sub_norm_le y (g u)
    rw [norm_sub_rev] at this
    linarith)
  -- the powers of `3`
  have hpow : ∀ i : ℕ, n ≤ 3 * i → ((3 : ℝ) ^ i)⁻¹ ≤ ((3 : ℝ) ^ (1 / 3 : ℝ))⁻¹ ^ n := by
    intro i hi
    rw [inv_pow]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (n : ℝ) ≤ 3 * i := by exact_mod_cast hi
    linarith
  refine hj (hlev _ (by positivity) ((hpow j hj1).trans_lt hn1) y (hm.trans ?_))
  have h4 := (hpow (n - j) (by lia)).trans hn2.le
  have h5 : ((3 : ℝ) ^ n)⁻¹ = ((3 : ℝ) ^ (n - j))⁻¹ * ((3 : ℝ) ^ j)⁻¹ := by
    rw [← mul_inv, ← pow_add]
    congr 2
    lia
  rw [h5, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The function that gives the event `𝒪` of the proof of Proposition 7.1. -/
theorem exists_well : ∃ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
    (∀ x, ‖x‖ ≤ 1 / 4 → F x - F 0 = 0) ∧ ∀ x, 1 / 2 ≤ ‖x‖ → F x - F 0 = 4 := by
  let χ : ContDiffBump (0 : Plane) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have h0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  refine ⟨fun x => -4 * χ x, contDiff_const.mul χ.contDiff, χ.hasCompactSupport.mul_left,
    fun x hx => ?_, fun x hx => ?_⟩
  · have : χ x = 1 := χ.one_of_mem_closedBall (by simpa [χ] using hx)
    simp only [h0, this]
    norm_num
  · have : χ x = 0 := χ.zero_of_le_dist (by simpa [χ] using hx)
    simp only [h0, this]
    norm_num

/-- The mean number of counted squares in `[-1,1]²`, proof of Proposition 7.1. -/
theorem lintegral_armCount_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} (hm : Measurable ψ) {γ α C : ℝ} (hC : 0 < C)
    (hα : 1 ≤ γ + α) (n : ℕ)
    (h : ∀ k : Fin 2 → ℤ, ∫⁻ ω, ∫⁻ h : ℝ, {h : ℝ | HasArms (ψ ω) (triSide n) (1 / 8) k
        (h - 3 * triSide n ^ γ) (h + 3 * triSide n ^ γ)}.indicator
        (fun _ => ENNReal.ofReal (roughness γ (ψ ω) (triSide n) k ^ 0)) h ∂volume ∂P ≤
      ENNReal.ofReal (C * triSide n ^ (γ + α))) :
    ∫⁻ p, ENNReal.ofReal (triSide n) * (armCount (ψ p.1) (triSide n) (1 / 8) (closedSquare 0 2)
      (p.2 - 3 * triSide n ^ γ) (p.2 + 3 * triSide n ^ γ) : ℝ≥0∞) ∂P.prod volume ≤
      ENNReal.ofReal (16 * C) := by
  classical
  have hr := triSide_pos n
  have hr1 : triSide n ≤ 1 := three_zpow_neg_le_one n
  let A : (Fin 2 → ℤ) → Set (Ω × ℝ) := fun k => {p | HasArms (ψ p.1) (triSide n) (1 / 8) k
    (p.2 - 3 * triSide n ^ γ) (p.2 + 3 * triSide n ^ γ)}
  have hA : ∀ k, MeasurableSet (A k) := fun k => by
    have h1 : MeasurableSet {p : C(Plane, ℝ) × ℝ | HasArms p.1 (triSide n) (1 / 8) k
        (p.2 - 3 * triSide n ^ γ) (p.2 + 3 * triSide n ^ γ)} :=
      ((isOpen_hasArms (triSide n) (1 / 8) k).preimage
        (show Continuous fun a : C(Plane, ℝ) × ℝ =>
          (a.1, a.2 - 3 * triSide n ^ γ, a.2 + 3 * triSide n ^ γ) by fun_prop)).measurableSet
    exact ((hm.comp measurable_fst).prodMk measurable_snd) h1
  have hAint : ∀ k, ∫⁻ p, (A k).indicator 1 p ∂P.prod volume ≤
      ENNReal.ofReal (C * triSide n ^ (γ + α)) := by
    intro k
    rw [lintegral_prod _ (measurable_one.indicator (hA k)).aemeasurable]
    refine le_trans (le_of_eq ?_) (h k)
    refine lintegral_congr fun ω => lintegral_congr fun h => ?_
    simp only [indicator_apply, pow_zero, ENNReal.ofReal_one, Pi.one_apply]
    rfl
  have hle : ∀ p : Ω × ℝ, (armCount (ψ p.1) (triSide n) (1 / 8) (closedSquare 0 2)
      (p.2 - 3 * triSide n ^ γ) (p.2 + 3 * triSide n ^ γ) : ℝ≥0∞) ≤
      ∑ k ∈ bigMesh n, (A k).indicator 1 p := by
    intro p
    simp only [indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
    have h2 : {k : Fin 2 → ℤ | meshSquare (triSide n) k ⊆ closedSquare 0 2 ∧
        HasArms (ψ p.1) (triSide n) (1 / 8) k (p.2 - 3 * triSide n ^ γ)
          (p.2 + 3 * triSide n ^ γ)}.encard ≤
        (((bigMesh n).filter fun k => p ∈ A k : Finset _) : Set (Fin 2 → ℤ)).encard := by
      refine encard_le_encard fun k hk => Finset.mem_filter.2 ⟨?_, hk.2⟩
      have hc := meshCentre_mem_self hr.le k
      exact mem_bigMesh (hk.1 hc) hc
    rw [encard_coe_eq_coe_finsetCard] at h2
    have h3 := ENat.toENNReal_mono h2
    rwa [ENat.toENNReal_coe] at h3
  refine (lintegral_mono fun p => mul_le_mul' le_rfl (hle p)).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun k _ =>
    measurable_one.indicator (hA k)), lintegral_finsetSum _ fun k _ =>
    measurable_one.indicator (hA k)]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => hAint k)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : triSide n ^ (γ + α) ≤ triSide n := by
    have := Real.rpow_le_rpow_of_exponent_ge hr hr1 hα
    rwa [Real.rpow_one] at this
  have h5 : triSide n ^ (-2 : ℤ) * (triSide n * triSide n) = 1 := by
    rw [zpow_neg, zpow_ofNat, ← pow_two]
    exact inv_mul_cancel₀ (by positivity)
  calc triSide n * (((bigMesh n).card : ℝ) * (C * triSide n ^ (γ + α)))
      ≤ triSide n * (16 * triSide n ^ (-2 : ℤ) * (C * triSide n)) := by
        gcongr
        exact card_bigMesh_le n
    _ = 16 * C * (triSide n ^ (-2 : ℤ) * (triSide n * triSide n)) := by ring
    _ = _ := by rw [h5, mul_one]

/-- "A curve of finite length", proof of Proposition 7.1: a level with a small count contains a
Lipschitz path that is not constant. Deterministic. -/
theorem exists_level_path (hH : HeightContours.Stmt) (hL : LongContour.Stmt)
    (hP : LipschitzPaths.Stmt) {f : C(Plane, ℝ)} {γ h : ℝ}
    (h1 : ∀ x, ‖x‖ ≤ 1 / 4 → f x < 1 / 2) (h2 : ∀ x, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 2 → 3 / 2 < f x)
    (hh : h ∈ Ioo (1 / 2 : ℝ) (3 / 2))
    (hfin : liminf (fun n : ℕ => ENNReal.ofReal (triSide (n + 4)) * (armCount f (triSide (n + 4))
      (1 / 8) (closedSquare 0 2) (h - 3 * triSide (n + 4) ^ γ)
        (h + 3 * triSide (n + 4) ^ γ) : ℝ≥0∞)) atTop < ⊤) :
    ∃ c : unitInterval → Plane, (∃ K, LipschitzWith K c) ∧ (∀ t, f (c t) = h) ∧
      c 0 ≠ c 1 := by
  obtain ⟨Γ, hΓS, hΓc, hΓ, hΓh, hdiam⟩ := hH f h1 h2 h hh
  obtain ⟨M, hM1, hM2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hfin
  obtain ⟨σ, hσ, hσM⟩ := extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hM1)
  have hsmall : ∀ n : ℕ, triSide (n + 4) ≤ 1 / 81 := fun n => by
    have h3 : triSide 4 = 1 / 81 := by norm_num [triSide]
    rw [← h3, triSide, triSide]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; lia)
  -- the contour lies in the disk of radius `1/2`
  have hball : ∀ x ∈ Γ, ∀ i, |x i| ≤ 1 / 2 := by
    intro x hx i
    by_contra! hxi
    have h3 : 1 / 2 ≤ ‖x‖ := hxi.le.trans (PiLp.norm_apply_le x i)
    have h4 : ‖x‖ ≤ 2 := by
      have h5 := hΓS hx 0
      have h6 := hΓS hx 1
      simp only [PiLp.zero_apply, sub_zero] at h5 h6
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      have h7 := mul_self_le_mul_self (abs_nonneg _) h5
      have h8 := mul_self_le_mul_self (abs_nonneg _) h6
      nlinarith
    have := h2 x h3 h4
    rw [hΓh x hx] at this
    linarith [hh.2]
  have hcount : ∀ n : ℕ, ((({k | (Γ ∩ meshSquare (triSide (n + 4)) k).Nonempty} :
      Set (Fin 2 → ℤ)).encard : ℕ∞) : ℝ≥0∞) ≤ armCount f (triSide (n + 4)) (1 / 8)
        (closedSquare 0 2) (h - 3 * triSide (n + 4) ^ γ) (h + 3 * triSide (n + 4) ^ γ) := by
    intro n
    have hr := triSide_pos (n + 4)
    refine ENat.toENNReal_mono (encard_le_encard ?_)
    rintro k ⟨x, hx, hxk⟩
    refine ⟨fun y hy i => ?_, ?_⟩
    · have h3 := abs_le.1 (hball x hx i)
      have h4 := abs_le.1 (hxk i)
      have h5 := abs_le.1 (hy i)
      have h6 := hsmall n
      simp only [PiLp.zero_apply, sub_zero]
      rw [abs_le]
      constructor <;> linarith
    · refine hL f _ (1 / 8) (triSide (n + 4) ^ γ) h k Γ hr ((hsmall n).trans (by norm_num))
        (by positivity) hΓ ?_ (fun y hy => ?_) ⟨x, hxk, hx⟩ h (by simp; positivity)
      · rw [← ENNReal.ofReal_toReal hΓc.isBounded.ediam_ne_top]
        exact ENNReal.ofReal_le_ofReal (le_trans (by norm_num) hdiam)
      · rw [hΓh y hy, sub_self, abs_zero]
        positivity
  have hrσ : Tendsto (fun n => triSide (σ n + 4)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine (h3.comp ((tendsto_add_atTop_nat 4).comp hσ.tendsto_atTop)).congr fun n => ?_
    simp only [Function.comp_apply, triSide, one_div, inv_pow, zpow_neg, zpow_natCast]
  have hncard : ∀ n, (({k | (Γ ∩ meshSquare (triSide (σ n + 4)) k).Nonempty} :
      Set (Fin 2 → ℤ)).ncard : ℝ) ≤ M / triSide (σ n + 4) := by
    intro n
    have hr := triSide_pos (σ n + 4)
    have h3 := (mul_le_mul' le_rfl (hcount (σ n))).trans (hσM n).le
    set N : ℕ∞ := encard _
    have hN : N ≠ ⊤ := by
      intro htop
      rw [htop, ENat.toENNReal_top, ENNReal.mul_top (by simpa using hr)] at h3
      exact absurd h3 (by simp)
    have h4 : ((N.toNat : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) := by
      rw [← ENat.toENNReal_coe, ENat.natCast_toNat hN]
    rw [← h4, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hr.le,
      ← ENNReal.ofReal_coe_nnreal] at h3
    have h3 := (ENNReal.ofReal_le_ofReal_iff M.2).1 h3
    rw [le_div_iff₀ hr, mul_comm]
    exact h3
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ Γ, ∃ y ∈ Γ, x ≠ y := by
    by_contra! h3
    have : Γ.Subsingleton := fun x hx y hy => h3 x hx y hy
    rw [Metric.diam_subsingleton this] at hdiam
    norm_num at hdiam
  obtain ⟨g, L, hg, hg0, hg1, hgΓ⟩ := hP Γ hΓc hΓ.isPreconnected M _
    (fun n => triSide_pos (σ n + 4)) hrσ hncard x hx y hy
  refine ⟨fun t => g t, ⟨L * 1, hg.comp (LipschitzWith.subtype_val _)⟩,
    fun t => hΓh _ (hgΓ t t.2), ?_⟩
  simpa [hg0, hg1] using hxy

/-- **Assembly of Proposition 7.1, first part**. -/
theorem DimensionGtOne.proof_of (hX : StreamExists.Stmt) (hS : StreamSupport.Stmt)
    (hO : OneSquare.Stmt) (hN : NoLipschitzLevel.Stmt) (hH : HeightContours.Stmt)
    (hL : LongContour.Stmt) (hP : LipschitzPaths.Stmt) : DimensionGtOne.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα
  by_contra! hcon
  obtain ⟨Ω, _, P, ψ, _, hψ⟩ := (hX φ μ hφ hμ γ hγ).1
  have hm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  obtain ⟨C, hC, hO⟩ := hO φ μ hφ hμ γ hγ α hα (1 / 8) ⟨by norm_num, by norm_num⟩ 0
  obtain ⟨F, hF, hF', hF1, hF2⟩ := exists_well
  have hpos := hS φ μ hφ hμ γ hγ Ω P ψ hψ F hF hF' 2 (1 / 4) (by norm_num)
  let G : ℕ → Ω × ℝ → ℝ≥0∞ := fun n p => ENNReal.ofReal (triSide (n + 4)) *
    (armCount (ψ p.1) (triSide (n + 4)) (1 / 8) (closedSquare 0 2)
      (p.2 - 3 * triSide (n + 4) ^ γ) (p.2 + 3 * triSide (n + 4) ^ γ) : ℝ≥0∞)
  have hG : ∀ n, Measurable (G n) := fun n =>
    ((measurable_armCount_margin (triSide (n + 4)) (1 / 8) (3 * triSide (n + 4) ^ γ) _).comp
      ((hm.comp measurable_fst).prodMk measurable_snd)).const_mul _
  have hGle : ∀ n, ∫⁻ p, G n p ∂P.prod volume ≤ ENNReal.ofReal (16 * C) := by
    intro n
    refine lintegral_armCount_le hm hC (by linarith) (n + 4) fun k =>
      hO Ω P ψ hψ (triSide (n + 4)) (isTriadic_neg _) ?_ k
    have h3 : triSide 4 = 1 / 81 := by norm_num [triSide]
    have h4 : triSide (n + 4) ≤ triSide 4 := by
      rw [triSide, triSide]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; lia)
    linarith
  have hfatou : ∫⁻ p, liminf (fun n => G n p) atTop ∂P.prod volume ≠ ⊤ := by
    refine ((lintegral_liminf_le hG).trans ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := 16 * C)) |>.ne
    exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hGle n)
  have hae := Measure.ae_ae_of_ae_prod (ae_lt_top (Measurable.liminf hG) hfatou)
  obtain ⟨ω, hω, hω1, hω2⟩ := ((frequently_ae_mem_iff.2 hpos.ne').and_eventually
    (hae.and (hN φ μ hφ hμ γ hγ Ω P ψ hψ))).exists
  have hvol : volume (Ioo (1 / 2 : ℝ) (3 / 2)) ≠ 0 := by
    rw [Real.volume_Ioo]
    norm_num
  obtain ⟨h, hh, hhfin⟩ := ((frequently_ae_mem_iff.2 hvol).and_eventually hω1).exists
  have hin : ∀ x, ‖x‖ ≤ 1 / 4 → ψ ω x < 1 / 2 := fun x hx => by
    have h3 := (abs_lt.1 (hω x (by rw [mem_closedBall_zero_iff]; linarith))).2
    linarith [hF1 x hx]
  have hout : ∀ x, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 2 → 3 / 2 < ψ ω x := fun x hx hx2 => by
    have h3 := (abs_lt.1 (hω x (by rwa [mem_closedBall_zero_iff]))).1
    linarith [hF2 x hx]
  obtain ⟨c, hcL, hc, hne⟩ := exists_level_path hH hL hP hin hout hh hhfin
  exact hne (hω2 c hcL ⟨h, hc⟩ 0 1)

end PlanarASD
