module

public import PlanarASD.Statements.Insertion.Stable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The order of the scales

Proof of `ScalesOrder.Stmt` (`x.scales`, (10.2), §10.1).
-/

public section

open Set Filter Topology

namespace PlanarASD

/-- `x ≤ 3^{⌊log₃ x⌋ + 1}` and `3^{⌊log₃ x⌋} ≤ x`. -/
private theorem triadicFloor_bounds {x : ℝ} (hx : 0 < x) :
    0 < triadicFloor x ∧ triadicFloor x ≤ x ∧ x < 3 * triadicFloor x := by
  have h1 : (3 : ℝ) ^ Int.log 3 x ≤ x := by
    simpa using Int.zpow_log_le_self (b := 3) (by norm_num) hx
  have h2 : x < (3 : ℝ) ^ (Int.log 3 x + 1) := by
    simpa using Int.lt_zpow_succ_log_self (b := 3) (by norm_num) x
  refine ⟨zpow_pos (by norm_num) _, h1, ?_⟩
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm] at h2
  exact h2

/-- `x.scales`, (10.2), §10.1. -/
theorem ScalesOrder.proof : ScalesOrder.Stmt := by
  intro γ hγ ω hω c₁ K hc₁ hK
  have hω4 : 0 < ω / 4 := by have := hω.1; positivity
  have hsc : ∀ a : ℝ, 0 < a → 0 < siteScale ω a ∧ siteScale ω a ≤ a ^ (ω / 4) ∧
      a ^ (ω / 4) < 3 * siteScale ω a := fun a ha => triadicFloor_bounds (Real.rpow_pos_of_pos ha _)
  have hpow : Tendsto (fun a : ℝ => a ^ (ω / 4)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (ω / 4) (Or.inr hω4.le)).tendsto
    rw [Real.zero_rpow hω4.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (siteScale ω) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (eventually_nhdsWithin_of_forall fun a ha => (hsc a ha).1.le)
      (eventually_nhdsWithin_of_forall fun a ha => (hsc a ha).2.1)
  have hsmall : ∀ e C : ℝ, 0 < e → ∀ᶠ a in 𝓝[>] (0 : ℝ), C * siteScale ω a ^ e ≤ 1 := by
    intro e C he
    have h := (hL.rpow_const (Or.inr he.le)).const_mul C
    rw [Real.zero_rpow he.ne', mul_zero] at h
    exact h.eventually (ge_mem_nhds one_pos)
  have hγ0 := hγ.1
  have hall : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 ∧
      81 * K * siteScale ω a ^ (14 / 5 : ℝ) ≤ 1 ∧ K * siteScale ω a ^ (1 / 10 : ℝ) ≤ 1 ∧
      K * c₁ * (81 : ℝ) ^ γ * siteScale ω a ^ (14 * γ / 5) ≤ 1 ∧
      K * siteScale ω a ^ (γ / 20) ≤ 1 ∧ 1 * siteScale ω a ^ (1 : ℝ) ≤ 1 / 2 := by
    refine (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)).and
      ((hsmall _ _ (by norm_num)).and ((hsmall _ _ (by norm_num)).and
        ((hsmall _ _ (by positivity)).and ((hsmall _ _ (by positivity)).and ?_))))
    simp only [one_mul, Real.rpow_one]
    exact hL.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hall
  refine ⟨min u (1 / 2), ⟨lt_min hu (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun a ha => ?_⟩
  obtain ⟨ha1, h1, h2, h3, h4, h5⟩ := hsub ⟨ha.1, ha.2.trans (min_le_left _ _)⟩
  have ha0 := ha.1
  obtain ⟨hL0, hLa, haL⟩ := hsc a ha0
  set L := siteScale ω a with hLdef
  rw [one_mul, Real.rpow_one] at h5
  have hL1 : L < 1 := by linarith
  have ha81 : a ≤ (3 * L) ^ 4 := by
    have e : (a ^ (ω / 4)) ^ 4 = a ^ ω := by
      rw [← Real.rpow_mul_natCast ha0.le]
      congr 1
      push_cast
      ring
    have h : a ≤ a ^ ω := by
      conv_lhs => rw [← Real.rpow_one a]
      exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le hω.2.le
    refine h.trans (e ▸ ?_)
    exact pow_le_pow_left₀ (Real.rpow_nonneg ha0.le _) haL.le 4
  have hsplit : ∀ x y : ℝ, L ^ (x + y) = L ^ x * L ^ y := fun x y => Real.rpow_add hL0 x y
  have h4L : (3 * L) ^ 4 = 81 * L ^ (4 : ℝ) := by
    rw [mul_pow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨ha81, hL1, fun R hR => ?_⟩
  obtain ⟨-, hR1, hR2⟩ := hR
  have hR0 : 0 < R := (Real.rpow_pos_of_pos hL0 _).trans_le hR1
  have hRg1 : L ^ (6 * γ / 5) ≤ R ^ γ := by
    rw [show 6 * γ / 5 = 6 / 5 * γ by ring, Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) hR1 hγ0.le
  have hRg2 : R ^ γ ≤ L ^ (11 * γ / 10) := by
    rw [show 11 * γ / 10 = 11 / 10 * γ by ring, Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow hR0.le hR2 hγ0.le
  -- `K * L ^ (e + d) ≤ L ^ d` if `K * L ^ e ≤ 1`
  have step : ∀ C e d : ℝ, C * L ^ e ≤ 1 → C * L ^ (e + d) ≤ L ^ d := by
    intro C e d h
    rw [hsplit, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hL0.le _) h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := step (81 * K) _ (6 / 5) h1
    rw [show (14 / 5 : ℝ) + 6 / 5 = 4 by norm_num] at h
    calc K * a ≤ K * (81 * L ^ (4 : ℝ)) := mul_le_mul_of_nonneg_left (h4L ▸ ha81) hK.le
      _ = 81 * K * L ^ (4 : ℝ) := by ring
      _ ≤ R := h.trans hR1
  · have h := step K _ 1 h2
    rw [show (1 / 10 : ℝ) + 1 = 11 / 10 by norm_num, Real.rpow_one] at h
    exact (mul_le_mul_of_nonneg_left hR2 hK.le).trans h
  · have h := step (K * c₁ * (81 : ℝ) ^ γ) _ (6 * γ / 5) h3
    rw [show 14 * γ / 5 + 6 * γ / 5 = 4 * γ by ring] at h
    have hag : a ^ γ ≤ (81 : ℝ) ^ γ * L ^ (4 * γ) := by
      rw [Real.rpow_mul hL0.le, ← Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL0.le _)]
      exact Real.rpow_le_rpow ha0.le (h4L ▸ ha81) hγ0.le
    calc K * (c₁ * a ^ γ) ≤ K * (c₁ * ((81 : ℝ) ^ γ * L ^ (4 * γ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hag hc₁.le) hK.le
      _ = K * c₁ * (81 : ℝ) ^ γ * L ^ (4 * γ) := by ring
      _ ≤ R ^ γ := h.trans hRg1
  · have h := step K _ (21 * γ / 20) h4
    rw [show γ / 20 + 21 * γ / 20 = 11 * γ / 10 by ring] at h
    exact (mul_le_mul_of_nonneg_left hRg2 hK.le).trans h
  · have h := step K _ γ h4
    rw [show γ / 20 + γ = 21 * γ / 20 by ring] at h
    exact h

end PlanarASD
