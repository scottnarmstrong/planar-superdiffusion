module

public import PlanarASD.Defs.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Arithmetic of the units of scale `n`, §13.1, proof of Proposition 3.7. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarASD

theorem physicalScale_pos (γ ν : ℝ) : 0 < physicalScale γ ν := by
  rw [physicalScale, triadicFloor]; positivity

theorem unitScale_pos (γ ν : ℝ) (n : ℕ) : 0 < unitScale γ ν n :=
  mul_pos (by positivity) (physicalScale_pos γ ν)

theorem unitVisc_pos {ν : ℝ} (γ : ℝ) (hν : 0 < ν) (n : ℕ) : 0 < unitVisc γ ν n := by
  rw [unitVisc]; positivity

theorem unitScale_triadic {γ ν : ℝ} (hν : 0 < ν) (n : ℕ) : IsTriadic (unitScale γ ν n) := by
  obtain ⟨⟨m, hm⟩, -⟩ := triadicFloor_spec (Real.rpow_pos_of_pos hν (1 / γ))
  refine ⟨m - n, ?_⟩
  rw [unitScale, physicalScale, hm, zpow_sub₀ (by norm_num), zpow_natCast]
  field_simp

/-- The pair `(r_n, ν_n)` satisfies (13.1), §13.1. -/
theorem unitVisc_mem_band {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (n : ℕ) :
    unitVisc γ ν n ∈ band γ (unitScale γ ν n) := by
  obtain ⟨-, h1, h2⟩ := triadicFloor_spec (Real.rpow_pos_of_pos hν (1 / γ))
  have h0 := physicalScale_pos γ ν
  change physicalScale γ ν ≤ _ at h1
  change _ < 3 * physicalScale γ ν at h2
  have e : (ν ^ (1 / γ)) ^ γ = ν := by
    rw [← Real.rpow_mul hν.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have e3 : ((3 : ℝ) ^ n) ^ (-γ) = (((3 : ℝ) ^ n)⁻¹) ^ γ := by
    rw [Real.rpow_neg h3.le, Real.inv_rpow h3.le]
  rw [unitVisc, e3, mul_comm]
  constructor
  · rw [unitScale, Real.mul_rpow (by positivity) h0.le]
    gcongr
    calc _ ≤ (ν ^ (1 / γ)) ^ γ := Real.rpow_le_rpow h0.le h1 hγ.le
      _ = ν := e
  · rw [unitScale, mul_left_comm, Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    calc ν = (ν ^ (1 / γ)) ^ γ := e.symm
      _ < _ := Real.rpow_lt_rpow (by positivity) h2 hγ

theorem tendsto_unitScale (γ ν : ℝ) : Tendsto (unitScale γ ν) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((3 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h2 := h.mul_const (physicalScale γ ν)
  rw [zero_mul] at h2
  exact h2.congr fun n => rfl

/-- Powers of `r_n`. -/
theorem unitScale_rpow (γ ν a : ℝ) (n : ℕ) :
    unitScale γ ν n ^ (-a) = ((3 : ℝ) ^ n) ^ a * physicalScale γ ν ^ (-a) := by
  rw [unitScale, Real.mul_rpow (by positivity) (physicalScale_pos γ ν).le,
    Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]

/-- (13.5), §13.1: `3^{n F₊} = r_*^{F₊} H_n`. -/
theorem pow_eq_unitTime (γ α ν : ℝ) (n : ℕ) :
    ((3 : ℝ) ^ n) ^ max (excess γ α) 0 =
      physicalScale γ ν ^ max (excess γ α) 0 * unitTime γ α (unitScale γ ν n) := by
  have h := physicalScale_pos γ ν
  rw [unitTime, unitScale_rpow, mul_left_comm, ← Real.rpow_add h, add_neg_cancel, Real.rpow_zero,
    mul_one]

/-- (13.35), proof of Proposition 3.7, before the constant `r_*^{F₊}` is inserted. -/
theorem time_in_units {a b t x : ℝ} (hz : 0 < a + b) (ht : 0 < t)
    (hx1 : t ^ (1 / (a + b)) ≤ x) (hx2 : x ≤ 3 * t ^ (1 / (a + b))) :
    3 ^ (-(a + b)) * x ^ b ≤ t / x ^ a ∧ t / x ^ a ≤ x ^ b := by
  have h0 : 0 < t ^ (1 / (a + b)) := by positivity
  have hx : 0 < x := h0.trans_le hx1
  have e : (t ^ (1 / (a + b))) ^ (a + b) = t := by
    rw [← Real.rpow_mul ht.le, one_div_mul_cancel hz.ne', Real.rpow_one]
  constructor
  · rw [le_div_iff₀ (by positivity), mul_assoc, ← Real.rpow_add hx, add_comm b a,
      Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity)]
    calc x ^ (a + b) ≤ (3 * t ^ (1 / (a + b))) ^ (a + b) := Real.rpow_le_rpow hx.le hx2 hz.le
      _ = _ := by rw [Real.mul_rpow (by norm_num) h0.le, e]
  · rw [div_le_iff₀ (by positivity), ← Real.rpow_add hx, add_comm b a]
    calc t = _ := e.symm
      _ ≤ _ := Real.rpow_le_rpow h0.le hx1 hz.le

/-- The smallest power `3^n` that is at least `t^β`, proof of Proposition 3.7. -/
theorem exists_three_pow {β : ℝ} (hβ : 0 < β) {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) :
    ∀ᶠ t : ℝ≥0 in atTop, ∃ n : ℕ, p n ∧ (t : ℝ) ^ β ≤ (3 : ℝ) ^ n ∧
      (3 : ℝ) ^ n ≤ 3 * (t : ℝ) ^ β := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  filter_upwards [((tendsto_rpow_atTop hβ).comp
    (NNReal.tendsto_coe_atTop.2 tendsto_id)).eventually_gt_atTop ((3 : ℝ) ^ n₀)] with t ht
  have ht : (3 : ℝ) ^ n₀ < (t : ℝ) ^ β := ht
  have h1 : 1 ≤ (t : ℝ) ^ β := (one_le_pow₀ (by norm_num)).trans ht.le
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 3)
  refine ⟨n + 1, hn₀ _ ?_, hn2.le, by rw [pow_succ]; linarith⟩
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 (ht.trans hn2)
  omega

end PlanarASD
