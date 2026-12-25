module

public import PlanarASD.Proofs.Density.StreamTools
public import PlanarASD.Proofs.Exits.UnitsTools
public import PlanarASD.Proofs.Main.TheoremC
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Exits.Density
public import PlanarASD.Statements.Exits.Spreading
public import PlanarASD.Statements.Section3.Motion
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The assembly of Proposition 3.7(iii), for `F ≥ 0` and for `F < 0`. Every hypothesis is a
statement by name. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-! ## The times `t_k` -/

theorem one_le_spreadTimes (η : ℝ) (k : ℕ) : 1 ≤ spreadTimes η k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have : 0 ≤ spreadTimes η k ^ (1 - η) := Real.rpow_nonneg (by linarith) _
    rw [spreadTimes]; linarith

theorem spreadTimes_succ_le {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    spreadTimes η (k + 1) ≤ 2 * spreadTimes η k := by
  have h := Real.rpow_le_rpow_of_exponent_le (one_le_spreadTimes η k) (by linarith : 1 - η ≤ 1)
  rw [Real.rpow_one] at h
  rw [spreadTimes]; linarith

theorem le_spreadTimes {η : ℝ} (hη : η ≤ 1) (k : ℕ) : (k : ℝ) ≤ spreadTimes η k := by
  induction k with
  | zero => simp [spreadTimes]
  | succ k ih =>
    have := Real.one_le_rpow (one_le_spreadTimes η k) (by linarith : 0 ≤ 1 - η)
    rw [spreadTimes]; push_cast; linarith

/-- Every large time lies between two of the times `t_k`, proof of Proposition 3.7. -/
theorem eventually_between {η : ℝ} (hη : η ≤ 1) {p : ℕ → Prop} (h : ∀ᶠ k in atTop, p k) :
    ∀ᶠ t : ℝ≥0 in atTop, ∃ k, p k ∧ spreadTimes η k ≤ t ∧ (t : ℝ) < spreadTimes η (k + 1) := by
  classical
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  have hmono : Monotone (spreadTimes η) := monotone_nat_of_le_succ fun k => by
    have : 0 ≤ spreadTimes η k ^ (1 - η) :=
      Real.rpow_nonneg (by linarith [one_le_spreadTimes η k]) _
    rw [spreadTimes]; linarith
  filter_upwards [NNReal.tendsto_coe_atTop.2 tendsto_id |>.eventually_ge_atTop (spreadTimes η n)]
    with t ht
  have ht : spreadTimes η n ≤ t := ht
  have hex : ∃ j, (t : ℝ) < spreadTimes η j := by
    obtain ⟨j, hj⟩ := exists_nat_gt (t : ℝ)
    exact ⟨j, hj.trans_le (le_spreadTimes hη j)⟩
  have h1 := Nat.find_spec hex
  have h2 : n < Nat.find hex := by
    by_contra hc
    exact absurd (h1.trans_le (hmono (not_lt.1 hc))) (not_lt.2 ht)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hk] at h1 h2
  exact ⟨k, hn k (by omega), not_lt.1 (Nat.find_min hex (by omega)), h1⟩

/-- The bound (3.13) for one `ε`. -/
def SpreadFor (φ : Plane → ℝ) (μ : Measure ℝ) (γ α ν ε : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P, ∀ L, IsDiffusion ν (ψ ω) L →
    ∀ᶠ t : ℝ≥0 in atTop, ∀ y : Plane,
      L 0 {x | ‖x t - y‖ ≤ (t : ℝ) ^ (1 / walkExponent γ α - ε)} ≤ ENNReal.ofReal ((t : ℝ) ^ (-κ))

/-- The left side of (3.13) is nonincreasing in `ε`, proof of Proposition 3.7. -/
theorem SpreadFor.mono {φ : Plane → ℝ} {μ : Measure ℝ} {γ α ν ε ε' : ℝ} (hε : ε ≤ ε')
    (h : SpreadFor φ μ γ α ν ε) : SpreadFor φ μ γ α ν ε' := by
  obtain ⟨κ, hκ, h⟩ := h
  refine ⟨κ, hκ, fun Ω _ P _ ψ hψ => ?_⟩
  filter_upwards [h Ω P ψ hψ] with ω hω L hL
  filter_upwards [hω L hL, eventually_ge_atTop 1] with t ht h1 y
  refine (measure_mono fun X hX => ?_).trans (ht y)
  exact le_trans hX (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))

/-- The bound (3.13) for one `ε` in the case `F < 0`, proof of Proposition 3.7. -/
theorem spreadFor_neg (hD : DimensionGtOne.Stmt) (h1 : SpreadAtTimes.Stmt)
    (h2 : SpreadBetween.Stmt) : ForExponents fun φ μ γ α => ∀ ν ε : ℝ, 0 < ν → 0 < ε →
      ε < 1 / 4 → excess γ α < 0 → SpreadFor φ μ γ α ν ε := by
  intro φ μ _ hφ hμ γ hγ α hα ν ε hν hε hε4 hF
  obtain ⟨hz0, hz2⟩ := walkExponent_mem hγ (hD φ μ hφ hμ γ hγ α hα)
  have h1 := h1 φ μ hφ hμ γ hγ α hα hF ν ε hν hε hε4
  have h2 := h2 φ μ hφ hμ γ hγ α hα hF ν ε hν hε hε4
  have hz1 : 1 < walkExponent γ α := by
    rw [walkExponent]; linarith [hγ.2, le_max_right (excess γ α) 0]
  set z := walkExponent γ α
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  have hzi : 1 / 2 < 1 / z := one_div_lt_one_div_of_lt hz0 hz2
  have hzi1 : 1 / z < 1 := (div_lt_one hz0).2 hz1
  have hη0 : 0 ≤ 2 * z * ε := by positivity
  have hη1 : 2 * z * ε ≤ 1 := by nlinarith
  refine ⟨γ * ε / 16, by positivity, fun Ω _ P _ ψ hψ => ?_⟩
  filter_upwards [h1 Ω P ψ hψ, h2 Ω P ψ hψ] with ω h1 h2 L hL
  filter_upwards [eventually_between hη1 ((h1 L hL).and (h2 L hL)),
    eventually_mul_rpow_le (2 * 2 ^ (γ * ε / 8)) (-(γ * ε / 8)) (-(γ * ε / 16)) (by nlinarith),
    eventually_ge_atTop 1] with t ht h3 ht1 y
  obtain ⟨k, ⟨h4, h5⟩, h6, h7⟩ := ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
  simp only at h4 h5
  have hk1 := one_le_spreadTimes (2 * z * ε) k
  have hk2 := spreadTimes_succ_le hη0 k
  have hk3 : spreadTimes (2 * z * ε) (k + 1) =
    spreadTimes (2 * z * ε) k + spreadTimes (2 * z * ε) k ^ (1 - 2 * z * ε) := rfl
  generalize spreadTimes (2 * z * ε) (k + 1) = u at *
  generalize spreadTimes (2 * z * ε) k = s at *
  have hs0 : 0 < s := by linarith
  have hts : (t : ℝ) ^ (1 / z - ε) ≤ 2 * s ^ (1 / z - ε) := by
    calc (t : ℝ) ^ (1 / z - ε) ≤ (2 * s) ^ (1 / z - ε) :=
          Real.rpow_le_rpow ht0.le (by linarith) (by linarith)
      _ = 2 ^ (1 / z - ε) * s ^ (1 / z - ε) := Real.mul_rpow (by norm_num) hs0.le
      _ ≤ 2 ^ (1 : ℝ) * s ^ (1 / z - ε) := by
          gcongr
          · norm_num
          · linarith
      _ = _ := by rw [Real.rpow_one]
  have hsub : {X : Path | ‖X t - y‖ ≤ (t : ℝ) ^ (1 / z - ε)} ⊆
      {X | ‖X s.toNNReal - y‖ ≤ 3 * s ^ (1 / z - ε)} ∪
      {X | ∃ r : ℝ≥0, (r : ℝ) ≤ s ^ (1 - 2 * z * ε) ∧
        s ^ (1 / z - ε) ≤ ‖X (s.toNNReal + r) - X s.toNNReal‖} := by
    intro X hX
    have hX : ‖X t - y‖ ≤ (t : ℝ) ^ (1 / z - ε) := hX
    by_cases hc : s ^ (1 / z - ε) ≤ ‖X t - X s.toNNReal‖
    · refine Or.inr ⟨t - s.toNNReal, ?_, ?_⟩
      · rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 h6), Real.coe_toNNReal _ hs0.le]
        linarith
      · rwa [add_tsub_cancel_of_le (Real.toNNReal_le_iff_le_coe.2 h6)]
    · refine Or.inl ?_
      have h := norm_sub_le_norm_sub_add_norm_sub (X s.toNNReal) (X t) y
      rw [norm_sub_rev (X s.toNNReal) (X t)] at h
      change ‖X s.toNNReal - y‖ ≤ _
      linarith
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add (h4 y) h5).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ h3)
  have a1 : s⁻¹ ≤ s ^ (-(γ * ε / 8)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by nlinarith)
  have a2 : s ^ (-(γ * ε / 8)) ≤ 2 ^ (γ * ε / 8) * (t : ℝ) ^ (-(γ * ε / 8)) := by
    calc s ^ (-(γ * ε / 8)) ≤ ((t : ℝ) / 2) ^ (-(γ * ε / 8)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
            (by have := mul_pos hγ0 hε; linarith)
      _ = _ := by
          rw [Real.div_rpow ht0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul, mul_comm]
  linarith

/-- The Cauchy-Schwarz inequality for the density of the killed particle, proof of
Proposition 3.7. -/
theorem killed_ball_le {ν : ℝ} {f : Plane → ℝ} {L : Kernel Plane Path} {r : ℝ}
    {q : ℝ → Plane → ℝ} (h : IsKilledDensity ν f L (bigSquare r) 0 q) {s : ℝ≥0} (hs : 0 < s)
    (y : Plane) {b : ℝ} (hb : 0 ≤ b) :
    L 0 (stays (bigSquare r) s ∩ {X | ‖X s - y‖ ≤ b}) ≤
      ENNReal.ofReal (√Real.pi * b) * eLpNorm (q s) 2 (volume.restrict (bigSquare r)) := by
  have hU : MeasurableSet (bigSquare r) := by
    have : bigSquare r = ⋂ i, {x : Plane | |x i - (0 : Plane) i| < 2 * (r ^ 2)⁻¹ / 2} := by
      ext x; simp [bigSquare, openSquare]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
  set B := Metric.closedBall y b
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have e1 : L 0 (stays (bigSquare r) s ∩ {X | ‖X s - y‖ ≤ b}) =
      ∫⁻ v in B, ENNReal.ofReal (q s v) := by
    rw [← withDensity_apply _ hB, ← h.law s hs, Measure.map_apply (measurable_eval_path s) hB,
      Measure.restrict_apply ((measurable_eval_path s) hB), inter_comm]
    simp only [B, preimage, Metric.mem_closedBall, dist_eq_norm]
  have hq : AEStronglyMeasurable (q s) (volume.restrict (bigSquare r)) := by
    have hc : ContinuousOn (q s) (bigSquare r) :=
      h.continuousOn.comp (f := fun v => ((s : ℝ), v)) (by fun_prop) fun v hv =>
        ⟨NNReal.coe_pos.2 hs, hv⟩
    exact hc.aestronglyMeasurable hU
  have e2 : ∫⁻ v in B, ENNReal.ofReal (q s v) ≤ ∫⁻ v in B ∩ bigSquare r, ‖q s v‖ₑ := by
    rw [← lintegral_inter_add_sdiff _ _ hU]
    have h0 : ∫⁻ v in B \ bigSquare r, ENNReal.ofReal (q s v) = 0 := by
      rw [setLIntegral_congr_fun (hB.diff hU) (g := fun _ => 0) fun v hv => by
        simp [h.eq_zero s v hv.2]]
      simp
    rw [h0, add_zero]
    exact lintegral_mono fun v => Real.ofReal_le_enorm _
  rw [e1]
  refine e2.trans ?_
  have hle : volume.restrict (B ∩ bigSquare r) ≤ volume.restrict (bigSquare r) :=
    Measure.restrict_mono_set _ inter_subset_right
  rw [← eLpNorm_one_eq_lintegral_enorm (hq.mono_measure hle)]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num)
    (hq.mono_measure hle)).trans ?_
  rw [mul_comm]
  refine mul_le_mul' ?_ (eLpNorm_mono_measure _ hle)
  rw [Measure.restrict_apply_univ]
  have hv : volume (B ∩ bigSquare r) ≤ ENNReal.ofReal (b ^ 2 * Real.pi) := by
    refine (measure_mono inter_subset_left).trans (le_of_eq ?_)
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hb,
      ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.rpow_le_rpow hv (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  congr 1
  rw [show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hb, mul_comm]

/-- The bound (3.13) for one `ε` in the case `F ≥ 0`, proof of Proposition 3.7. -/
theorem spreadFor_nonneg (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hS : StreamSublinear.Stmt) (hE : DiffusionDensity.Stmt) (hkill : KilledDensity.Stmt)
    (hD : DimensionGtOne.Stmt) (hR : StreamRebase.Stmt) (hs : DiffusionScaling.Stmt)
    (h1 : DensityEveryTime.Stmt) (h2 : FarExit.Stmt) :
    ForExponents fun φ μ γ α => ∀ ν ε : ℝ, 0 < ν → 0 < ε → ε ≤ 1 →
      0 ≤ excess γ α → SpreadFor φ μ γ α ν ε := by
  intro φ μ _ hφ hμ γ hγ α hα ν ε hν hε hε1 hF
  obtain ⟨hz0, hz2⟩ := walkExponent_mem hγ (hD φ μ hφ hμ γ hγ α hα)
  set rs := physicalScale γ ν with hrs
  have hrs0 : 0 < rs := physicalScale_pos γ ν
  set F := max (excess γ α) 0 with hFdef
  have hzdef : walkExponent γ α = 2 - γ + F := rfl
  set z := walkExponent γ α
  have hrsF : 0 < rs ^ F := by positivity
  set C₀ := max 1 (rs ^ F) with hC₀
  set δ := z * ε / 20 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, r₁, hC, hr₁, h1⟩ := h1 φ μ hφ hμ γ hγ α hα hF C₀ δ (le_max_left _ _) hδ0 (by nlinarith)
  obtain ⟨C₂, hC₂, h2⟩ := h2 φ μ hφ hμ γ hγ α hα hF ν C₀ 8 hν (by positivity) (by norm_num)
  refine ⟨ε / 2, by positivity, fun Ω _ P _ ψ hψ => ?_⟩
  have hsub := hS φ μ hφ hμ γ hγ Ω P ψ hψ
  obtain ⟨K, hK⟩ := hK ν hν
  have hKm := hK.isMarkovKernel
  have hstr : ∀ n : ℕ, IsStream φ μ γ P fun ω => rebase γ 0 ((3 : ℝ) ^ n) (ψ ω) := fun n => by
    simpa only [zpow_natCast] using (hR φ μ hφ hμ γ hγ Ω P ψ hψ).1 0 (n : ℤ)
  have hsubn : ∀ᵐ ω ∂P, ∀ n : ℕ, IsSublinear (rebase γ 0 ((3 : ℝ) ^ n) (ψ ω)) :=
    ae_all_iff.2 fun n => hS φ μ hφ hμ γ hγ Ω P _ (hstr n)
  -- the exit from the large square
  have hfar : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, rebaseLaw γ 0 ((3 : ℝ) ^ n) (streamLaw K (ψ ω)) 0
      (stays (bigSquare (unitScale γ ν n)) (C₀ * unitTime γ α (unitScale γ ν n)).toNNReal)ᶜ ≤
        ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-2 : ℝ)) := by
    have hsum : Summable fun n : ℕ => C₂ * ((1 / 9 : ℝ)) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine (ae_eventually_notMem_of_le (s := fun n => {ω | ENNReal.ofReal
      (((3 : ℝ) ^ n) ^ (-2 : ℝ)) ≤ rebaseLaw γ 0 ((3 : ℝ) ^ n) (streamLaw K (ψ ω)) 0
      (stays (bigSquare (unitScale γ ν n)) (C₀ * unitTime γ α (unitScale γ ν n)).toNNReal)ᶜ})
      hsum (Eventually.of_forall fun n => ?_)).mono fun ω hω =>
        hω.mono fun n hn => (not_le.1 hn).le
    have hx0 : (0 : ℝ) < 3 ^ n := by positivity
    obtain ⟨hm, hb⟩ := h2 Ω P ψ hψ n (fun ω => rebaseLaw γ 0 ((3 : ℝ) ^ n) (streamLaw K (ψ ω))) (by
      filter_upwards [hsub] with ω hω using (hK.isDiffusion _ hω).rebase hs hν hx0 0)
    have ha : 0 < ((3 : ℝ) ^ n) ^ (-2 : ℝ) := by positivity
    refine (meas_ge_le_lintegral_div hm (by simp) ENNReal.ofReal_ne_top).trans
      ((ENNReal.div_le_div_right hb _).trans ?_)
    rw [← ENNReal.ofReal_div_of_pos ha]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [div_eq_iff ha.ne', mul_assoc]
    congr 1
    rw [one_div, inv_pow, Real.rpow_neg hx0.le, Real.rpow_two,
      show -((n : ℝ) * 8 / 2) = -(((4 * n : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg (by norm_num),
      Real.rpow_natCast, ← mul_inv]
    congr 1
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  -- the density at every time
  let good : ℕ → Ω → Prop := fun n ω => ∀ L, IsDiffusion (unitVisc γ ν n)
    (rebase γ 0 ((3 : ℝ) ^ n) (ψ ω)) L → ∀ x ∈ bigSquare (unitScale γ ν n), ∀ u,
      IsKilledDensity (unitVisc γ ν n) (rebase γ 0 ((3 : ℝ) ^ n) (ψ ω)) L
        (bigSquare (unitScale γ ν n)) x u → ∀ t : ℝ, 0 < t →
        t ≤ C₀ * unitTime γ α (unitScale γ ν n) →
          eLpNorm (u t) 2 (volume.restrict (bigSquare (unitScale γ ν n))) ≤
            ENNReal.ofReal (C * unitScale γ ν n ^ (-(5 * δ)) *
              (unitTime γ α (unitScale γ ν n) / t) ^ (1 / z))
  have hgood : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, good n ω := by
    have hsum : Summable fun n : ℕ => rs ^ 2 * ((1 / 9 : ℝ)) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine (ae_eventually_notMem_of_le (s := fun n => {ω | ¬ good n ω}) hsum ?_).mono
      fun ω hω => hω.mono fun n hn => not_not.1 hn
    filter_upwards [(tendsto_unitScale γ ν).eventually_le_const hr₁] with n hn
    obtain ⟨B, -, hB, hBg⟩ := h1 Ω P _ (hstr n) _ (unitScale_triadic hν n) hn _
      (unitVisc_mem_band hγ.1 hν n)
    refine (measure_mono fun ω hω => ?_).trans (hB.trans (le_of_eq ?_))
    · by_contra hc
      exact hω (hBg ω hc)
    · congr 1
      rw [unitScale, mul_pow, ← hrs, inv_pow, ← pow_mul, one_div, inv_pow, mul_comm n 2, pow_mul]
      norm_num [mul_comm]
  set A := √Real.pi * (C * (3 ^ (5 * δ) * rs ^ (-(5 * δ))) * (3 * (rs ^ F) ^ (-(1 / z)))) with hA
  have hA0 : 0 < A := by positivity
  filter_upwards [hsub, hsubn, hfar, hgood] with ω hω hωn hf hg L hL
  have hLK : L = streamLaw K (ψ ω) := hU ν _ _ _ hν (ψ ω).continuous hL (hK.isDiffusion _ hω)
  subst hLK
  have hβ : 0 < 1 / z := by positivity
  have hzi : 1 / 2 < 1 / z := one_div_lt_one_div_of_lt hz0 hz2
  filter_upwards [exists_three_pow hβ (hf.and hg), eventually_ge_atTop 1,
    eventually_mul_rpow_le (1 + A) (-(3 * ε / 4)) (-(ε / 2)) (by linarith)] with t ht ht1 hfin y
  obtain ⟨n, ⟨hf, hg⟩, hn1, hn2⟩ := ht
  have ht1 : (1 : ℝ) ≤ t := ht1
  have ht0 : (0 : ℝ) < t := by linarith
  set x : ℝ := (3 : ℝ) ^ n with hx
  have hx0 : 0 < x := by positivity
  have hxa : 0 < x ^ (2 - γ) := by positivity
  set H := unitTime γ α (unitScale γ ν n) with hHdef
  have hH0 : 0 < H := by
    rw [hHdef, unitTime]; exact Real.rpow_pos_of_pos (unitScale_pos γ ν n) _
  have hH : x ^ F = rs ^ F * H := pow_eq_unitTime γ α ν n
  obtain ⟨hr1, hr2⟩ := time_in_units (a := 2 - γ) (b := F) (t := (t : ℝ)) (x := x) hz0 ht0 hn1 hn2
  rw [hH] at hr1 hr2
  change 3 ^ (-z) * _ ≤ _ at hr1
  set s : ℝ≥0 := t / (x ^ (2 - γ)).toNNReal with hs'
  have hsc : (s : ℝ) = t / x ^ (2 - γ) := by
    rw [hs', NNReal.coe_div, Real.coe_toNNReal _ hxa.le]
  have hcs : (x ^ (2 - γ)).toNNReal * s = t := by
    have : (0 : ℝ≥0) < (x ^ (2 - γ)).toNNReal := Real.toNNReal_pos.2 hxa
    rw [hs']; field_simp
  rw [← hsc] at hr1 hr2
  have hs0 : (0 : ℝ) < s := by rw [hsc]; positivity
  have hs0' : 0 < s := NNReal.coe_pos.1 hs0
  have hsC : (s : ℝ) ≤ C₀ * H := hr2.trans (by gcongr; exact le_max_right _ _)
  set b := x⁻¹ * (t : ℝ) ^ (1 / z - ε) with hb
  have hb0 : 0 < b := by positivity
  have hbt : b ≤ (t : ℝ) ^ (-ε) := by
    rw [hb, inv_mul_le_iff₀ hx0, sub_eq_add_neg, Real.rpow_add ht0]
    gcongr
  -- the particle in the units of scale `n`
  have hL' := hL.rebase hs hν hx0 (γ := γ) 0
  set L' := rebaseLaw γ 0 x (streamLaw K (ψ ω)) with hL'def
  have hνn := unitVisc_pos γ hν n
  have h0 : (0 : Plane) ∈ bigSquare (unitScale γ ν n) := by
    have := unitScale_pos γ ν n
    intro i
    simp only [sub_self, abs_zero]
    positivity
  obtain ⟨_, _, hE⟩ := hE
  obtain ⟨p, hp, -⟩ := hE _ _ _ hνn (hωn n) hL'
  obtain ⟨q, hq, -⟩ := hkill _ (2 * (unitScale γ ν n ^ 2)⁻¹) _ _ p 0 0 hνn (hωn n) hL' hp
    (by have := unitScale_pos γ ν n; positivity) h0
  have hm : MeasurableSet {X : Path | ‖X s - x⁻¹ • y‖ ≤ b} :=
    measurableSet_le ((measurable_eval_path _).sub_const _).norm measurable_const
  have e : streamLaw K (ψ ω) 0 {X | ‖X t - y‖ ≤ (t : ℝ) ^ (1 / z - ε)} =
      L' 0 {X | ‖X s - x⁻¹ • y‖ ≤ b} := by
    rw [hL'def, rebaseLaw_zero 0 x _ hm]
    congr 1
    ext X
    simp only [mem_preimage, mem_ofPred_eq, rebasePath_apply]
    rw [hcs, sub_zero, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hx0.le, hb,
      mul_le_mul_iff_right₀ (by positivity)]
  rw [e]
  have hsplit : {X : Path | ‖X s - x⁻¹ • y‖ ≤ b} ⊆
      (stays (bigSquare (unitScale γ ν n)) (C₀ * H).toNNReal)ᶜ ∪
      (stays (bigSquare (unitScale γ ν n)) s ∩ {X | ‖X s - x⁻¹ • y‖ ≤ b}) := by
    intro X hX
    by_cases hc : X ∈ stays (bigSquare (unitScale γ ν n)) (C₀ * H).toNNReal
    · refine Or.inr ⟨fun u hu => hc u (hu.trans ?_), hX⟩
      exact NNReal.le_toNNReal_of_coe_le hsC
    · exact Or.inl hc
  refine ((measure_mono hsplit).trans (measure_union_le _ _)).trans ((add_le_add hf
    ((killed_ball_le hq hs0' _ hb0.le).trans
      (mul_le_mul_right (hg _ hL' 0 h0 q hq s hs0 hsC) _))).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by
    have := unitScale_pos γ ν n; positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hfin)
  have a1 : x ^ (-2 : ℝ) ≤ (t : ℝ) ^ (-(3 * ε / 4)) := by
    calc x ^ (-2 : ℝ) ≤ ((t : ℝ) ^ (1 / z)) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hn1 (by norm_num)
      _ = (t : ℝ) ^ (1 / z * (-2)) := by rw [← Real.rpow_mul ht0.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have a2 : unitScale γ ν n ^ (-(5 * δ)) ≤
      3 ^ (5 * δ) * rs ^ (-(5 * δ)) * (t : ℝ) ^ (ε / 4) := by
    rw [unitScale_rpow]
    calc x ^ (5 * δ) * rs ^ (-(5 * δ)) ≤
          (3 * (t : ℝ) ^ (1 / z)) ^ (5 * δ) * rs ^ (-(5 * δ)) := by gcongr
      _ = _ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht0.le,
            show 1 / z * (5 * δ) = ε / 4 by rw [hδ]; field_simp; norm_num]
          ring
  have a3 : (H / s) ^ (1 / z) ≤ 3 * (rs ^ F) ^ (-(1 / z)) := by
    have h3 : (0 : ℝ) < 3 ^ (-z) := by positivity
    calc (H / s) ^ (1 / z) ≤ (3 ^ z * (rs ^ F)⁻¹) ^ (1 / z) := by
          refine Real.rpow_le_rpow (by positivity) ?_ hβ.le
          rw [div_le_iff₀ hs0]
          calc H = 3 ^ z * (rs ^ F)⁻¹ * (3 ^ (-z) * (rs ^ F * H)) := by
                rw [Real.rpow_neg (by norm_num)]
                have : (0 : ℝ) < 3 ^ z := by positivity
                field_simp
            _ ≤ _ := by gcongr
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
            mul_one_div_cancel hz0.ne', Real.rpow_one, Real.inv_rpow hrsF.le, Real.rpow_neg hrsF.le]
  have hun := unitScale_pos γ ν n
  calc _ ≤ (t : ℝ) ^ (-(3 * ε / 4)) + √Real.pi * (t : ℝ) ^ (-ε) *
        (C * (3 ^ (5 * δ) * rs ^ (-(5 * δ)) * (t : ℝ) ^ (ε / 4)) *
          (3 * (rs ^ F) ^ (-(1 / z)))) := by
        gcongr
    _ = (t : ℝ) ^ (-(3 * ε / 4)) + A * ((t : ℝ) ^ (-ε) * (t : ℝ) ^ (ε / 4)) := by rw [hA]; ring
    _ = _ := by
        rw [← Real.rpow_add ht0, show -ε + ε / 4 = -(3 * ε / 4) by ring]; ring

/-- **Proposition 3.7(iii)**. -/
theorem MotionSpread.proof_of (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hS : StreamSublinear.Stmt) (hE : DiffusionDensity.Stmt) (hkill : KilledDensity.Stmt)
    (hD : DimensionGtOne.Stmt) (hR : StreamRebase.Stmt) (hs : DiffusionScaling.Stmt)
    (h1 : DensityEveryTime.Stmt) (h2 : FarExit.Stmt) (h3 : SpreadAtTimes.Stmt)
    (h4 : SpreadBetween.Stmt) : MotionSpread.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα ν ε hν hε
  rcases lt_or_ge (excess γ α) 0 with h | h
  · exact (spreadFor_neg hD h3 h4 φ μ hφ hμ γ hγ α hα ν (min ε (1 / 8)) hν (by positivity)
      ((min_le_right _ _).trans_lt (by norm_num)) h).mono (min_le_left _ _)
  · exact (spreadFor_nonneg hK hU hS hE hkill hD hR hs h1 h2 φ μ hφ hμ γ hγ α hα ν (min ε 1) hν
      (by positivity) (min_le_right _ _) h).mono (min_le_left _ _)

end PlanarASD
