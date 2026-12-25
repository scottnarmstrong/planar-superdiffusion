module

public import PlanarASD.Statements.Field.Shells
public import PlanarASD.Statements.Counting.OneSquare
public import PlanarASD.Proofs.Crossings.AssemblyMult
public import PlanarASD.Statements.Section3.Counts
import PlanarASD.Proofs.Section3.Measurable
import PlanarASD.Proofs.Section3.Shared
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Assembly of the power law and of the continuity of the exponent in Proposition 6.1 (i), and of
(7.1), §7.1. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

/-- The lemma of Fekete with an error, proof of Proposition 6.1. -/
private theorem exists_power {p : ℕ → ℝ} {C C₁ : ℝ} (hC : 1 ≤ C) (h0 : p 0 = 1)
    (hpos : ∀ n, 0 < p n) (hle : ∀ n, p n ≤ 1) (hlow : ∀ n : ℕ, 1 ≤ n → Real.exp (-(C₁ * n)) ≤ p n)
    (hmul : ∀ m n, 1 ≤ m → 1 ≤ n → C⁻¹ * p m * p n ≤ p (m + n) ∧ p (m + n) ≤ C * p m * p n) :
    ∃ α : ℝ, ∀ n : ℕ, 1 ≤ n →
      C⁻¹ * (3 : ℝ) ^ (-(α * n)) ≤ p n ∧ p n ≤ C * (3 : ℝ) ^ (-(α * n)) := by
  have hC0 : 0 < C := by linarith
  set K := Real.log C with hK
  have hK0 : 0 ≤ K := Real.log_nonneg hC
  set l : ℕ → ℝ := fun n => -Real.log (p n) with hl
  have hl0 : ∀ n, 0 ≤ l n := fun n => neg_nonneg.2 (Real.log_nonpos (hpos n).le (hle n))
  have hl00 : l 0 = 0 := by simp [hl, h0]
  have hsum : ∀ m n, l (m + n) ≤ l m + l n + K ∧ l m + l n ≤ l (m + n) + K := by
    intro m n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [zero_add, hl00]
      constructor <;> linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [add_zero, hl00]
      constructor <;> linarith
    obtain ⟨h1, h2⟩ := hmul m n hm hn
    have h3 := Real.log_le_log (by have := hpos m; have := hpos n; positivity) h1
    have h4 := Real.log_le_log (hpos _) h2
    rw [Real.log_mul (mul_pos (inv_pos.2 hC0) (hpos m)).ne' (hpos n).ne',
      Real.log_mul (inv_pos.2 hC0).ne' (hpos m).ne', Real.log_inv] at h3
    rw [Real.log_mul (mul_pos hC0 (hpos m)).ne' (hpos n).ne',
      Real.log_mul hC0.ne' (hpos m).ne'] at h4
    simp only [hl]
    constructor <;> linarith
  have hu : Subadditive fun n => l n + K := fun m n => by
    have := (hsum m n).1
    simp only
    linarith
  have hv : Subadditive fun n => K - l n := fun m n => by
    have := (hsum m n).2
    simp only
    linarith
  have hbu : BddBelow (range fun n : ℕ => (l n + K) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (add_nonneg (hl0 n) hK0) (Nat.cast_nonneg n)
  have hbv : BddBelow (range fun n : ℕ => (K - l n) / n) := by
    refine ⟨-|C₁|, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only
    rw [le_div_iff₀ hn0]
    have h1 := (Real.le_log_iff_exp_le (hpos n)).2 (hlow n hn)
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self C₁) hn0.le
    simp only [hl]
    linarith
  have hlim : hv.lim = -hu.lim := by
    have h1 := hu.tendsto_lim hbu
    have h2 := hv.tendsto_lim hbv
    have h3 : Tendsto (fun n : ℕ => (l n + K) / n + (K - l n) / n) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => 2 * K / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      refine this.congr fun n => ?_
      rw [← add_div]
      ring
    linarith [tendsto_nhds_unique (h1.add h2) h3]
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨hu.lim / Real.log 3, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (le_div_iff₀ hn0).1 (hu.lim_le_div hbu (by lia : n ≠ 0))
  have h2 := (le_div_iff₀ hn0).1 (hv.lim_le_div hbv (by lia : n ≠ 0))
  rw [hlim] at h2
  have h3 : (3 : ℝ) ^ (-(hu.lim / Real.log 3 * n)) = Real.exp (-(hu.lim * n)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
  have h4 : C = Real.exp K := (Real.exp_log hC0).symm
  have h5 : p n = Real.exp (-l n) := by simp [hl, Real.exp_log (hpos n)]
  rw [h3, h5]
  constructor
  · rw [h4, ← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [h4, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

/-- The exponent of a power law is unique. -/
private theorem exponent_le {p : ℕ → ℝ} {C C' α α' : ℝ} (hC' : 0 < C')
    (h : ∀ n : ℕ, 1 ≤ n → p n ≤ C * (3 : ℝ) ^ (-(α * n)))
    (h' : ∀ n : ℕ, 1 ≤ n → C'⁻¹ * (3 : ℝ) ^ (-(α' * n)) ≤ p n) : α ≤ α' := by
  by_contra! hlt
  have h1 : 1 < (3 : ℝ) ^ (α - α') := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop (C' * C)).and
    (eventually_ge_atTop 1)).exists
  have h2 := (h' n hn.2).trans (h n hn.2)
  rw [inv_mul_le_iff₀ hC', ← mul_assoc] at h2
  have h3 : ((3 : ℝ) ^ (α - α')) ^ n * (3 : ℝ) ^ (-(α * n)) = (3 : ℝ) ^ (-(α' * n)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [← h3] at h2
  exact absurd (le_of_mul_le_mul_right h2 (by positivity)) (not_le.2 hn.1)

/-- The numbers `p_n(h)` depend only on `φ`, `μ`, `γ`, since the law of the stream does. -/
theorem crossProb_congr (hX : StreamExists.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ψ : Ω → C(Plane, ℝ)} {ψ' : Ω' → C(Plane, ℝ)} (hψ : IsStream φ μ γ P ψ)
    (hψ' : IsStream φ μ γ P' ψ') (n : ℕ) (h : ℝ) : crossProb P ψ n h = crossProb P' ψ' n h := by
  have hm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have hm' : Measurable ψ' := by obtain ⟨W, -, h⟩ := hψ'; exact h.measurable
  have h1 := (hX φ μ hφ hμ γ hγ).2 Ω Ω' P P' ψ ψ' hψ hψ'
  have hS := (isOpen_crossingAt 0 1 (3 ^ n) h).measurableSet
  have h2 := congrArg (fun ν => ν (crossingAt 0 1 (3 ^ n) h)) h1
  simp only [Measure.map_apply hm hS, Measure.map_apply hm' hS] at h2
  unfold crossProb
  split_ifs
  · rfl
  · exact congrArg ENNReal.toReal h2

/-- **Assembly of Proposition 6.1 (i), power law**. -/
theorem QuasiPower.proof_of (hX : StreamExists.Stmt) (hM : QuasiMult.Stmt) (hF : FirstLower.Stmt)
    (hD : CrossDecay.Stmt) : QuasiPower.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  obtain ⟨C, hC, hM⟩ := hM φ μ hφ hμ a b ha hb
  obtain ⟨C₁, hC₁, hF⟩ := hF φ μ hφ hμ a b ha hb
  refine ⟨max C 1, lt_max_of_lt_left hC, fun γ hγ => ?_⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hγ.1, hγ.2.trans_lt hb⟩
  obtain ⟨Ω, _, P, ψ, _, hψ⟩ := (hX φ μ hφ hμ γ hγ').1
  have hp := fun n => crossProb_nonneg P ψ n 0
  have hpos : ∀ n, 0 < crossProb P ψ n 0 := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [crossProb_zero]
    · exact (Real.exp_pos _).trans_le (hF γ hγ Ω P ψ hψ n hn)
  obtain ⟨α, hα⟩ := exists_power (p := fun n => crossProb P ψ n 0) (C := max C 1) (C₁ := C₁)
    (le_max_right _ _) (crossProb_zero P ψ 0) hpos (fun n => crossProb_le_one P ψ n 0)
    (hF γ hγ Ω P ψ hψ) fun m n hm hn => by
      obtain ⟨h1, h2⟩ := hM γ hγ Ω P ψ hψ m n hm hn
      have h3 : (max C 1)⁻¹ ≤ C⁻¹ := inv_anti₀ hC (le_max_left _ _)
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (hp m)) (hp n)) h1,
        h2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp m)) (hp n))⟩
  refine ⟨α, ?_, fun Ω' _ P' _ ψ' hψ' n hn => ?_⟩
  · obtain ⟨θ, hθ, hD⟩ := hD φ μ hφ hμ γ hγ'
    have h1 : -Real.logb 3 θ ≤ α := by
      refine exponent_le (p := fun n => crossProb P ψ n 0) (C := 1) (C' := max C 1)
        (lt_max_of_lt_left hC) (fun n hn => ?_) fun n hn => (hα n hn).1
      refine (hD Ω P ψ hψ n hn).trans (le_of_eq ?_)
      rw [one_mul, neg_mul, neg_neg, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hθ.1, Real.rpow_natCast]
    exact lt_of_lt_of_le (neg_pos.2 (Real.logb_neg (by norm_num) hθ.1 hθ.2)) h1
  · rw [crossProb_congr hX hφ hμ hγ' hψ' hψ]
    exact hα n hn

/-- The exponent of Theorem A gives the power law for the numbers of Section 6. -/
theorem IsCrossingExponent.crossProb {φ : Plane → ℝ} {μ : Measure ℝ} {γ α : ℝ}
    (h : IsCrossingExponent φ μ γ α) : ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun P ψ =>
      ∀ n : ℕ, 1 ≤ n → C⁻¹ * (3 : ℝ) ^ (-(α * n)) ≤ crossProb P ψ n 0 ∧
        crossProb P ψ n 0 ≤ C * (3 : ℝ) ^ (-(α * n)) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun Ω _ P _ ψ hψ n hn => ?_⟩
  obtain ⟨h1, h2⟩ := h Ω P ψ hψ n hn
  rw [hψ.crossing_eq hn] at h1 h2
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (crossProb_nonneg P ψ n 0)).1 h1,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2⟩

/-- **Assembly of Proposition 6.1 (i), continuity**. -/
theorem QuasiCont.proof_of (hX : StreamExists.Stmt) (hP : QuasiPower.Stmt)
    (hc : CrossContinuous.Stmt) : QuasiCont.Stmt := by
  intro φ μ _ hφ hμ α hα γ₀ hγ₀
  set a := γ₀ / 2 with ha
  set b := (1 + γ₀) / 2 with hb
  have ha0 : 0 < a := by linarith [hγ₀.1]
  have hb1 : b < 1 := by linarith [hγ₀.2]
  have hsub : Icc a b ⊆ Ioo 0 1 := fun x hx => ⟨ha0.trans_le hx.1, hx.2.trans_lt hb1⟩
  have hnhds : Icc a b ∈ 𝓝 γ₀ := Icc_mem_nhds (by linarith [hγ₀.1]) (by linarith [hγ₀.2])
  suffices h : ContinuousOn α (Icc a b) from (h.continuousAt hnhds).continuousWithinAt
  obtain ⟨C, hC, hP⟩ := hP φ μ hφ hμ a b ha0 hb1
  choose! p hp hpγ using fun (n : ℕ) (hn : 1 ≤ n) => hc φ μ hφ hμ n hn
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- the bounds with one constant on the interval
  have key : ∀ γ ∈ Icc a b, ∀ n : ℕ, 1 ≤ n →
      C⁻¹ * (3 : ℝ) ^ (-(α γ * n)) ≤ p n γ ∧ p n γ ≤ C * (3 : ℝ) ^ (-(α γ * n)) := by
    intro γ hγ n hn
    obtain ⟨Ω, _, P, ψ, _, hψ⟩ := (hX φ μ hφ hμ γ (hsub hγ)).1
    obtain ⟨α', -, h1⟩ := hP γ hγ
    obtain ⟨C', hC', h2⟩ := (hα γ (hsub hγ)).crossProb
    have h1 := h1 Ω P ψ hψ
    have h2 := h2 Ω P ψ hψ
    have h3 : α γ = α' := le_antisymm
      (exponent_le hC (fun n hn => (h2 n hn).2) fun n hn => (h1 n hn).1)
      (exponent_le hC' (fun n hn => (h1 n hn).2) fun n hn => (h2 n hn).1)
    rw [← hpγ n hn γ (hsub hγ) Ω P ψ hψ, h3]
    exact h1 n hn
  have hpos : ∀ γ ∈ Icc a b, ∀ n : ℕ, 1 ≤ n → 0 < p n γ := fun γ hγ n hn =>
    lt_of_lt_of_le (by positivity) (key γ hγ n hn).1
  have hunif : TendstoUniformlyOn (fun (n : ℕ) γ => -Real.log (p n γ) / (n * Real.log 3)) α atTop
      (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun n : ℕ => |Real.log C| / Real.log 3 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [h1.eventually_lt_const hε, eventually_ge_atTop 1] with n hn hn1 γ hγ
    refine lt_of_le_of_lt ?_ hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    obtain ⟨h2, h3⟩ := key γ hγ n hn1
    have h4 := Real.log_le_log (by positivity) h2
    have h5 := Real.log_le_log (hpos γ hγ n hn1) h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num)] at h4 h5
    rw [Real.log_inv] at h4
    rw [Real.dist_eq, div_div, show α γ - -Real.log (p n γ) / (n * Real.log 3) =
      (α γ * n * Real.log 3 + Real.log (p n γ)) / (Real.log 3 * n) by field_simp; ring, abs_div,
      abs_of_pos (mul_pos hlog hn0)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log C), le_abs_self (Real.log C)]
  refine hunif.continuousOn (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ((((hp n hn).mono hsub).log fun γ hγ => (hpos γ hγ n hn).ne').neg).div_const _

/-- **Assembly of (7.1)**, §7.1. -/
theorem CrossPower.proof_of (hS : CrossScaling.Stmt) (hH : QuasiHeights.Stmt) :
    CrossPower.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα
  obtain ⟨C, hC, hα⟩ := hα.crossProb
  obtain ⟨b₀, C', hb₀, hb₁, hC', hH⟩ := hH φ μ hφ hμ γ γ hγ.1 hγ.2
  set D := C' * 2 ^ C' with hD
  have hD0 : 0 < D := by positivity
  refine ⟨b₀, max C (D * C), hb₀, lt_max_of_lt_left hC, fun Ω _ P _ ψ hψ z r n hr hn => ?_⟩
  have h1 := hα Ω P ψ hψ n hn
  refine ⟨fun h hh => ?_, ?_⟩
  · rw [← mul_neg, hS φ μ hφ hμ γ hγ Ω P ψ hψ z r n (-h) hr hn]
    have h2 := (hH γ ⟨le_rfl, le_rfl⟩ Ω P ψ hψ n hn).2 h hh.1
    have h3 : (1 + h) ^ C' ≤ 2 ^ C' :=
      Real.rpow_le_rpow (by linarith [hh.1]) (by linarith [hh.2]) hC'.le
    calc _ ≤ C' * (1 + h) ^ C' * crossProb P ψ n 0 := h2
      _ ≤ D * (C * (3 : ℝ) ^ (-(α * n))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hC'.le) h1.2 (crossProb_nonneg P ψ n 0) hD0.le
      _ = D * C * (3 : ℝ) ^ (-(α * n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have h2 := hS φ μ hφ hμ γ hγ Ω P ψ hψ z r n 0 hr hn
    rw [mul_zero] at h2
    rw [h2]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hC (le_max_left _ _)) (by positivity)).trans h1.1

end PlanarASD
