module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Scalar inequalities of third order

Used for Lemma 4.7 and Lemma 4.8.
The interpolation of the proof of Lemma 4.7 is done here in small discrete steps, so the only
analysis that is needed is the expansion of `exp` and `log` to the second order with a cubic
error. -/

public section

namespace PlanarASD.GaussProduct

/-- The second-order expansion of `exp U`, where `U` is `L` up to `r ^ 2`. -/
theorem exp_le_of_close {M r U L : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (h1 : |U| ≤ M)
    (h2 : |U| ≤ M * r) (h3 : |L| ≤ M * r) (h4 : |U - L| ≤ M * r ^ 2) :
    Real.exp U ≤ 1 + U + L ^ 2 / 2 + (M ^ 3 * Real.exp M + M ^ 2) * r ^ 3 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (U : ℂ) 3
  have e : Complex.exp (U : ℂ) - ∑ m ∈ Finset.range 3, (U : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp U - (1 + U + U ^ 2 / 2) : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h5 : |U| ^ 3 * Real.exp |U| ≤ (M * r) ^ 3 * Real.exp M := by gcongr
  have h6 : U ^ 2 - L ^ 2 ≤ (M * r ^ 2) * (2 * (M * r)) := by
    calc U ^ 2 - L ^ 2 ≤ |(U - L) * (U + L)| := by
          rw [show (U - L) * (U + L) = U ^ 2 - L ^ 2 by ring]; exact le_abs_self _
      _ = |U - L| * |U + L| := abs_mul _ _
      _ ≤ _ := by
          gcongr
          exact (abs_add_le U L).trans (by linarith)
  have h7 := (le_abs_self _).trans h
  nlinarith [h5, h6, h7]

/-- The upper bound of `log (1 + z)` with a cubic error. -/
theorem log_one_add_le {z : ℝ} (hz : 0 < 1 + z) :
    Real.log (1 + z) ≤ z - z ^ 2 / 2 + 2 * |z| ^ 3 := by
  rcases le_or_gt |z| (1 / 2) with h | h
  · have h1 := Real.abs_log_sub_add_sum_range_le (x := -z) (by rw [abs_neg]; linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h1
    have h2 : |z| ^ (2 + 1) / (1 - |z|) ≤ 2 * |z| ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      change |z| ^ 3 ≤ _
      nlinarith [mul_nonneg (pow_nonneg (abs_nonneg z) 3) (sub_nonneg.2 h)]
    have h3 := (le_abs_self _).trans (h1.trans h2)
    norm_num at h3
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hz
    have h2 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    nlinarith [sq_nonneg |z|]

/-- The lower bound of `log (1 + z)` away from zero. -/
theorem le_log_one_add {δ z : ℝ} (hδ : 0 < δ) (hz : δ ≤ 1 + z) :
    z - z ^ 2 / δ ≤ Real.log (1 + z) := by
  have h0 : 0 < 1 + z := hδ.trans_le hz
  have h1 := Real.one_sub_inv_le_log_of_pos h0
  have h2 : 1 - (1 + z)⁻¹ = z - z ^ 2 / (1 + z) := by field_simp; ring
  have h3 : z ^ 2 / (1 + z) ≤ z ^ 2 / δ := by gcongr
  linarith

/-- `|log (1 + z)| ≤ |z| / δ`. -/
theorem abs_log_one_add_le {δ z : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hz : δ ≤ 1 + z) :
    |Real.log (1 + z)| ≤ |z| / δ := by
  have h0 : 0 < 1 + z := hδ.trans_le hz
  have h1 := Real.one_sub_inv_le_log_of_pos h0
  have h2 : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
  have h3 : |z / (1 + z)| ≤ |z| / δ := by
    rw [abs_div, abs_of_pos h0]; gcongr
  have h4 := Real.log_le_sub_one_of_pos h0
  have h5 : |z| ≤ |z| / δ := by
    rw [le_div_iff₀ hδ]; nlinarith [abs_nonneg z]
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (z / (1 + z))]
  · linarith [le_abs_self z]

/-- The constant of `prod_rpow_le`. -/
@[expose] noncomputable def prodConst (n : ℕ) (δ M : ℝ) : ℝ :=
  let A := n * (M / δ + M ^ 2 / δ + M)
  A ^ 3 * Real.exp A + A ^ 2 + n * (M ^ 2 + 2 * M ^ 3)

theorem prodConst_nonneg (n : ℕ) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) : 0 ≤ prodConst n δ M := by
  unfold prodConst; positivity

/-- The expansion of a product of powers `(1 + z i) ^ p`, where `z i` is `l i` up to `r ^ 2`. -/
theorem prod_rpow_le {ι : Type*} [Fintype ι] {p δ M r : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M) (hr : 0 ≤ r) {z l : ι → ℝ} (hz : ∀ i, δ ≤ 1 + z i)
    (h1 : ∀ i, |z i| ≤ M) (h2 : ∀ i, |z i| ≤ M * r) (h3 : ∀ i, |l i| ≤ M * r)
    (h4 : ∀ i, |z i - l i| ≤ M * r ^ 2) :
    ∏ i, (1 + z i) ^ p ≤ 1 + p * ∑ i, z i + (p ^ 2 * (∑ i, l i) ^ 2 - p * ∑ i, l i ^ 2) / 2 +
      prodConst (Fintype.card ι) δ M * r ^ 3 := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set A : ℝ := n * (M / δ + M ^ 2 / δ + M) with hA
  set U : ℝ := p * ∑ i, Real.log (1 + z i) with hU
  have hpos : ∀ i, 0 < 1 + z i := fun i => hδ.trans_le (hz i)
  have e : ∏ i, (1 + z i) ^ p = Real.exp U := by
    rw [hU, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [Real.rpow_def_of_pos (hpos i), mul_comm]
  have sumle : ∀ (f : ι → ℝ) (B : ℝ), 0 ≤ B → (∀ i, |f i| ≤ B) → |p * ∑ i, f i| ≤ n * B := by
    intro f B hB hf
    rw [abs_mul, abs_of_nonneg hp]
    have : |∑ i, f i| ≤ n * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hf i).trans ?_)
      simp [hn]
    calc p * |∑ i, f i| ≤ 1 * (n * B) := by gcongr
      _ = _ := one_mul _
  have q1 : 0 ≤ M / δ := by positivity
  have q2 : 0 ≤ M ^ 2 / δ := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hlog : ∀ i, |Real.log (1 + z i)| ≤ |z i| / δ := fun i => abs_log_one_add_le hδ hδ1 (hz i)
  have u1 : |U| ≤ A := by
    refine (sumle _ (M / δ) q1 fun i => (hlog i).trans (by gcongr; exact h1 i)).trans ?_
    rw [hA]; gcongr; linarith
  have u2 : |U| ≤ A * r := by
    refine (sumle _ (M * r / δ) (by positivity)
      fun i => (hlog i).trans (by gcongr; exact h2 i)).trans ?_
    rw [hA, mul_assoc]; gcongr
    rw [mul_div_right_comm]; gcongr; linarith
  have u3 : |p * ∑ i, l i| ≤ A * r := by
    refine (sumle _ (M * r) (by positivity) h3).trans ?_
    rw [hA, mul_assoc]; gcongr; linarith
  have u4 : |U - p * ∑ i, l i| ≤ A * r ^ 2 := by
    rw [hU, ← mul_sub, ← Finset.sum_sub_distrib]
    refine (sumle _ ((M ^ 2 / δ + M) * r ^ 2) (by positivity) fun i => ?_).trans ?_
    · have a1 : |Real.log (1 + z i) - z i| ≤ z i ^ 2 / δ := by
        rw [abs_le]
        have := Real.log_le_sub_one_of_pos (hpos i)
        have := le_log_one_add hδ (hz i)
        have : 0 ≤ z i ^ 2 / δ := by positivity
        constructor <;> linarith
      have a2 : z i ^ 2 ≤ M ^ 2 * r ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h2 i) 2
      have a3 : z i ^ 2 / δ ≤ M ^ 2 / δ * r ^ 2 := by
        rw [div_mul_eq_mul_div]; gcongr
      have := abs_sub_le (Real.log (1 + z i)) (z i) (l i)
      linarith [h4 i]
    · rw [hA, mul_assoc]; gcongr; linarith
  have key := exp_le_of_close hA0 hr u1 u2 u3 u4
  have v : U ≤ p * ∑ i, z i - p * (∑ i, l i ^ 2) / 2 + n * (M ^ 2 + 2 * M ^ 3) * r ^ 3 := by
    have b : ∀ i, Real.log (1 + z i) ≤ z i - l i ^ 2 / 2 + (M ^ 2 + 2 * M ^ 3) * r ^ 3 := by
      intro i
      have b1 := log_one_add_le (hpos i)
      have b2 : |z i| ^ 3 ≤ (M * r) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (h2 i) 3
      have b3 : l i ^ 2 - z i ^ 2 ≤ (M * r ^ 2) * (2 * (M * r)) := by
        calc l i ^ 2 - z i ^ 2 ≤ |-((z i - l i) * (z i + l i))| := by
              rw [show -((z i - l i) * (z i + l i)) = l i ^ 2 - z i ^ 2 by ring]
              exact le_abs_self _
          _ = |z i - l i| * |z i + l i| := by rw [abs_neg, abs_mul]
          _ ≤ _ := by
              gcongr
              · exact h4 i
              · exact (abs_add_le _ _).trans (by linarith [h2 i, h3 i])
      nlinarith
    have b' : ∑ i, Real.log (1 + z i) ≤
        ∑ i, z i - (∑ i, l i ^ 2) / 2 + n * ((M ^ 2 + 2 * M ^ 3) * r ^ 3) := by
      refine (Finset.sum_le_sum fun i _ => b i).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div]
      simp [hn]
    have b3 : 0 ≤ n * ((M ^ 2 + 2 * M ^ 3) * r ^ 3) := by positivity
    have b4 := mul_le_mul_of_nonneg_left b' hp
    have b5 := mul_le_of_le_one_left b3 hp1
    rw [hU]; nlinarith
  rw [e]
  have : prodConst (Fintype.card ι) δ M =
    A ^ 3 * Real.exp A + A ^ 2 + n * (M ^ 2 + 2 * M ^ 3) := rfl
  rw [this]
  nlinarith

end PlanarASD.GaussProduct
