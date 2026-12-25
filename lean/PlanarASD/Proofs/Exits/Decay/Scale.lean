module

public import PlanarASD.Defs.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The choice of the side of the mesh squares

Tool for Proposition 13.7, with the properties (13.3) of `T_l`. -/

public section

open Set Filter Topology

namespace PlanarASD.Decay

variable {γ α r l : ℝ}

theorem unitTime_pos (hr : 0 < r) : 0 < unitTime γ α r := Real.rpow_pos_of_pos hr _

theorem relaxTime_pos (hr : 0 < r) (hl : 0 < l) : 0 < relaxTime γ α r l := by
  have := unitTime_pos (γ := γ) (α := α) hr
  rw [relaxTime]
  positivity

/-- `T_l ≤ H l^z`, (13.3). -/
theorem relaxTime_le (hl : 0 < l) :
    relaxTime γ α r l ≤ unitTime γ α r * l ^ walkExponent γ α := by
  have e : l ^ walkExponent γ α = l ^ 2 * l ^ (-timeGap γ α) := by
    rw [← Real.rpow_natCast l 2, ← Real.rpow_add hl, walkExponent, timeGap]
    congr 1
    push_cast
    ring
  rw [relaxTime, e, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)

theorem relaxTime_three_mul_le (hr : 0 < r) (hσ : 0 ≤ timeGap γ α) (hl : 0 < l) :
    relaxTime γ α r (3 * l) ≤ 9 * relaxTime γ α r l := by
  have h1 : (3 * l) ^ (-timeGap γ α) ≤ l ^ (-timeGap γ α) :=
    Real.rpow_le_rpow_of_nonpos hl (by linarith) (by linarith)
  have hH := (unitTime_pos (γ := γ) (α := α) hr).le
  rw [relaxTime, relaxTime]
  calc (3 * l) ^ 2 * min (r ^ (-γ)) (unitTime γ α r * (3 * l) ^ (-timeGap γ α))
      ≤ (3 * l) ^ 2 * min (r ^ (-γ)) (unitTime γ α r * l ^ (-timeGap γ α)) := by gcongr
    _ = _ := by ring

theorem relaxTime_one (hr : 0 < r) (hr1 : r ≤ 1) (hσ : 0 ≤ timeGap γ α) :
    relaxTime γ α r 1 = unitTime γ α r := by
  rw [relaxTime, Real.one_rpow, one_pow, one_mul, mul_one]
  refine min_eq_right (Real.rpow_le_rpow_of_exponent_ge hr hr1 ?_)
  rw [timeGap] at hσ
  linarith

/-- For every `X < H` there is a triadic `l ≤ 1` with `X/9 ≤ T_l ≤ X`. -/
theorem exists_scale (hr : 0 < r) (hr1 : r ≤ 1) (hσ : 0 ≤ timeGap γ α) {X : ℝ} (hX : 0 < X)
    (hXH : X < unitTime γ α r) :
    ∃ l : ℝ, IsTriadic l ∧ 0 < l ∧ l ≤ 1 ∧ X / 9 ≤ relaxTime γ α r l ∧ relaxTime γ α r l ≤ X := by
  set L : ℕ → ℝ := fun n => (3 : ℝ) ^ (-(n : ℤ)) with hL
  have hL0 : ∀ n, 0 < L n := fun n => by positivity
  have hex : ∃ n, relaxTime γ α r (L n) ≤ X := by
    have h1 : Tendsto (fun n : ℕ => ((1 / 9 : ℝ)) ^ n * r ^ (-γ)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 9 : ℝ) < 1)).mul_const (r ^ (-γ))
    obtain ⟨n, hn⟩ := (h1.eventually_le_const hX).exists
    refine ⟨n, le_trans ?_ hn⟩
    have e : L n ^ 2 = (1 / 9 : ℝ) ^ n := by
      rw [hL]
      dsimp only
      rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]
      norm_num
    rw [relaxTime, e]
    gcongr
    exact min_le_left _ _
  classical
  set n := Nat.find hex with hn
  have h1 : relaxTime γ α r (L n) ≤ X := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h
    rw [h] at h1
    simp only [hL, Nat.cast_zero, neg_zero, zpow_zero] at h1
    rw [relaxTime_one hr hr1 hσ] at h1
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have h2 : X < relaxTime γ α r (L m) := not_le.1 (Nat.find_min hex (by omega))
  have e : L m = 3 * L n := by
    rw [hm]
    simp only [hL]
    rw [Nat.succ_eq_add_one, ← zpow_one_add₀ (by norm_num)]
    congr 1
    push_cast
    ring
  rw [e] at h2
  refine ⟨L n, ⟨_, rfl⟩, hL0 n, zpow_le_one_of_nonpos₀ (by norm_num) (by omega), ?_, h1⟩
  have := relaxTime_three_mul_le hr hσ (hL0 n)
  linarith

theorem timeGap_nonneg (hγ : γ ∈ Ioo (0 : ℝ) 1) (hα : α < 1 - γ) : 0 ≤ timeGap γ α := by
  rw [timeGap, sub_nonneg, excess]
  exact max_le (by linarith [hγ.2]) hγ.1.le

theorem one_le_walkExponent (hγ : γ ∈ Ioo (0 : ℝ) 1) : 1 ≤ walkExponent γ α := by
  rw [walkExponent]
  linarith [hγ.2, le_max_right (excess γ α) 0]

end PlanarASD.Decay
