module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The sum over the steps of the recursion

Numbers in `[0, ∞]` for the proof of Lemma 12.8: iteration of the recursion, and the
power of a sum with geometric weights. -/

public section

open Set
open scoped ENNReal NNReal

namespace PlanarASD.RandomTime

/-- Iteration of a recursion with a constant factor. -/
theorem iterate_le {a b : ℕ → ℝ≥0∞} {δ : ℝ≥0∞} (n : ℕ)
    (h : ∀ k < n, a k ≤ δ * a (k + 1) + b k) :
    a 0 ≤ δ ^ n * a n + ∑ k ∈ Finset.range n, δ ^ k * b k := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ih fun k hk => h k (hk.trans n.lt_succ_self)).trans ?_
    calc δ ^ n * a n + ∑ k ∈ Finset.range n, δ ^ k * b k
        ≤ δ ^ n * (δ * a (n + 1) + b n) + ∑ k ∈ Finset.range n, δ ^ k * b k :=
          add_le_add (mul_le_mul_right (h n n.lt_succ_self) _) le_rfl
      _ = _ := by rw [Finset.sum_range_succ]; ring

theorem sum_half_le (n : ℕ) : ∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ k ≤ 2 := by
  refine (ENNReal.sum_le_tsum _).trans (le_of_eq ?_)
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- The power of a sum with geometric weights. -/
theorem sum_quarter_rpow_le (Y : ℕ → ℝ≥0∞) (n : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    (∑ k ∈ Finset.range n, (4⁻¹ : ℝ≥0∞) ^ k * Y k) ^ q ≤
      2 ^ q * ∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ k * Y k ^ q := by
  have hq0 : 0 < q := by linarith
  set S := ∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ k * Y k ^ q with hS
  have h4 : (4⁻¹ : ℝ≥0∞) = 2⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  have h1 : ∀ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ k * Y k ≤ S ^ (1 / q) := by
    intro k hk
    have h2 : ((2⁻¹ : ℝ≥0∞) ^ k * Y k) ^ q ≤ S := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => (2⁻¹ : ℝ≥0∞) ^ k * Y k ^ q)
        (fun _ _ => zero_le) hk)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      refine mul_le_mul_left ?_ _
      have h3 : (2⁻¹ : ℝ≥0∞) ^ k ≤ 1 := pow_le_one' (by simp) k
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge h3 hq
    have h5 := ENNReal.rpow_le_rpow h2 (by positivity : 0 ≤ 1 / q)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h5
  have h6 : ∑ k ∈ Finset.range n, (4⁻¹ : ℝ≥0∞) ^ k * Y k ≤ 2 * S ^ (1 / q) := by
    calc _ ≤ ∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ k * S ^ (1 / q) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [h4, mul_pow, mul_assoc]
          exact mul_le_mul_right (h1 k hk) _
      _ = (∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ k) * S ^ (1 / q) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_left (sum_half_le n) _
  refine (ENNReal.rpow_le_rpow h6 hq0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
    ENNReal.rpow_one]

end PlanarASD.RandomTime
