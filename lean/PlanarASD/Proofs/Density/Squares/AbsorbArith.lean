module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Lemma 12.7: the elementary inequalities of the conclusion. -/

public section

namespace PlanarASD.Squares

/-- The number of the finer mesh. -/
theorem absorb_scale {H Δ d A δ B2 q τ s : ℝ} {j0 js : ℕ} (hH : 1 ≤ H) (hΔ0 : 0 < Δ)
    (hd : d = Δ / 2) (hA : 1 ≤ A) (hδ0 : 0 < δ) (hB2 : 0 < B2)
    (hq : q = ((3 : ℝ) ^ j0)⁻¹) (hτ : τ = δ * d / (4 * B2 * A ^ 5 * H))
    (hs : s = ((3 : ℝ) ^ js)⁻¹) (hq2 : (3 : ℝ) ^ j0 ≤ 3 * max 1 (min 1 (d / 4))⁻¹)
    (hs2 : (3 : ℝ) ^ js ≤ 3 * max 1 (min q (τ ^ 2))⁻¹) :
    s⁻¹ ≤ 3 * (24 + 64 * B2 ^ 2 / δ ^ 2) * A ^ 10 * (1 + H / Δ) ^ 2 := by
  have hd0 : 0 < d := by rw [hd]; positivity
  have hH1 : 0 < H := by linarith
  have hq0 : 0 < q := by rw [hq]; positivity
  have hτ0 : 0 < τ := by
    have : 0 < A := by linarith
    rw [hτ]; positivity
  set X := 1 + H / Δ with hX
  have hHΔ : 0 ≤ H / Δ := by positivity
  have hX1 : 1 ≤ X := le_add_of_nonneg_right hHΔ
  have hAX : 1 ≤ A ^ 10 * X ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_pow₀ hX1)
  have h1 : q⁻¹ ≤ 24 * X := by
    have h2 : (min 1 (d / 4))⁻¹ ≤ max 1 (4 / d) := by
      rcases le_total 1 (d / 4) with h | h
      · rw [min_eq_left h, inv_one]
        exact le_max_left _ _
      · rw [min_eq_right h, inv_div]
        exact le_max_right _ _
    have h3 : max 1 (4 / d) ≤ 8 * X := by
      refine max_le (by linarith) ?_
      have h4 : 4 / d = 8 * (1 / Δ) := by rw [hd]; ring
      have h5 : 1 / Δ ≤ H / Δ := by gcongr
      rw [h4, hX]
      linarith
    have h6 : max 1 (min 1 (d / 4))⁻¹ ≤ 8 * X := max_le (by linarith) (h2.trans h3)
    have h7 : q⁻¹ = (3 : ℝ) ^ j0 := by rw [hq, inv_inv]
    rw [h7]
    exact hq2.trans (by linarith)
  have h8 : (τ ^ 2)⁻¹ = 64 * B2 ^ 2 / δ ^ 2 * A ^ 10 * (H / Δ) ^ 2 := by
    have : 0 < A := by linarith
    rw [hτ, hd]; field_simp; ring
  have c0 : (0 : ℝ) ≤ 64 * B2 ^ 2 / δ ^ 2 := by positivity
  have h9 : max 1 (min q (τ ^ 2))⁻¹ ≤ (24 + 64 * B2 ^ 2 / δ ^ 2) * (A ^ 10 * X ^ 2) := by
    refine max_le (one_le_mul_of_one_le_of_one_le (by linarith) hAX) ?_
    have h10 : (min q (τ ^ 2))⁻¹ ≤ q⁻¹ + (τ ^ 2)⁻¹ := by
      have u : 0 ≤ q⁻¹ := by positivity
      have v : 0 ≤ (τ ^ 2)⁻¹ := by positivity
      rcases le_total q (τ ^ 2) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have h11 : 24 * X ≤ 24 * (A ^ 10 * X ^ 2) := by
      have : X ≤ A ^ 10 * X ^ 2 := by
        refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hA))
        exact le_self_pow₀ hX1 two_ne_zero
      linarith
    have h12 : (τ ^ 2)⁻¹ ≤ 64 * B2 ^ 2 / δ ^ 2 * (A ^ 10 * X ^ 2) := by
      rw [h8, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) c0
      exact pow_le_pow_left₀ hHΔ (by rw [hX]; linarith) 2
    rw [add_mul]
    exact h10.trans (add_le_add (h1.trans h11) h12)
  have h13 : s⁻¹ = (3 : ℝ) ^ js := by rw [hs, inv_inv]
  rw [h13]
  refine hs2.trans ((mul_le_mul_of_nonneg_left h9 (by norm_num)).trans_eq ?_)
  ring

/-- The end of the proof of Lemma 12.7. -/
theorem absorb_final {H Δ d A δ K1 B1 B2 B4 s E W W' T1 T2 T3 Eρ : ℝ} (hH : 1 ≤ H)
    (hΔ0 : 0 < Δ) (hd : d = Δ / 2) (hA : 1 ≤ A) (hδ0 : 0 < δ) (hK1 : 0 < K1) (hB1 : 0 < B1)
    (hB2 : 0 < B2) (hs0 : 0 < s) (hE0 : 0 ≤ E) (hW0 : 0 ≤ W) (hWW : W ≤ W')
    (hid : Eρ ≤ -T1 - T2 + 2 * T3) (hT1 : |T1| ≤ 2 * K1 / d * (√W * √E))
    (hT2 : |T2| ≤ A * K1 / (d * s) * W)
    (hT3 : |T3| ≤ B1 * A ^ 5 * √H / d * (√W * √E) + B2 * A ^ 5 * H / d * √s * E)
    (hsτ : √s ≤ δ * d / (4 * B2 * A ^ 5 * H)) (hsinv : s⁻¹ ≤ B4 * A ^ 10 * (1 + H / Δ) ^ 2) :
    Eρ ≤ δ * E + (2 * (2 * K1 + 2 * B1) ^ 2 / δ + 2 * K1 * B4) * A ^ 11 * (H / Δ) *
      (1 + H / Δ) ^ 2 * (H⁻¹ * W') := by
  have hd0 : 0 < d := by rw [hd]; positivity
  have hH0 : 0 < H := by linarith
  have hA0 : 0 < A := by linarith
  have habsorb : 2 * (B2 * A ^ 5 * H / d * √s * E) ≤ δ / 2 * E := by
    have h1 : 2 * (B2 * A ^ 5 * H / d * (δ * d / (4 * B2 * A ^ 5 * H))) = δ / 2 := by
      field_simp; ring
    have h2 : 2 * (B2 * A ^ 5 * H / d * √s) ≤ δ / 2 := by
      refine le_trans ?_ h1.le
      gcongr
    have := mul_le_mul_of_nonneg_right h2 hE0
    linarith
  set B3 := 2 * K1 + 2 * B1 with hB3
  have hB30 : 0 < B3 := by positivity
  set β := B3 * A ^ 5 * √H / d with hβ
  have hfirst : Eρ ≤ β * (√W * √E) + A * K1 / (d * s) * W + δ / 2 * E := by
    have h1 := (abs_le.1 hT1).1
    have h2 := (abs_le.1 hT2).1
    have h3 := (abs_le.1 hT3).2
    have h4 : 2 * K1 / d * (√W * √E) + 2 * (B1 * A ^ 5 * √H / d * (√W * √E)) ≤
        β * (√W * √E) := by
      have hAH : 1 ≤ A ^ 5 * √H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA)
        (Real.one_le_sqrt.2 hH)
      have h5 : 2 * K1 / d ≤ 2 * K1 * (A ^ 5 * √H) / d :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hAH) hd0.le
      have e1 : β = 2 * K1 * (A ^ 5 * √H) / d + 2 * (B1 * A ^ 5 * √H / d) := by
        rw [hβ, hB3]; ring
      rw [e1, add_mul, mul_assoc 2 (B1 * A ^ 5 * √H / d)]
      exact add_le_add (mul_le_mul_of_nonneg_right h5 (by positivity)) le_rfl
    linarith
  have hyoung : β * (√W * √E) ≤ δ / 2 * E + β ^ 2 * W / (2 * δ) := by
    have hW2 : √W * √W = W := Real.mul_self_sqrt hW0
    have hEE : √E * √E = E := Real.mul_self_sqrt hE0
    have h1 : 0 ≤ (δ * √E - β * √W) ^ 2 / (2 * δ) := by positivity
    have e1 : (δ * √E - β * √W) ^ 2 / (2 * δ) =
        δ / 2 * (√E * √E) + β ^ 2 * (√W * √W) / (2 * δ) - β * (√W * √E) := by
      field_simp
      ring
    rw [e1, hEE, hW2] at h1
    linarith
  set X := 1 + H / Δ with hX
  have hHΔ : 0 ≤ H / Δ := by positivity
  have hX1 : 1 ≤ X := le_add_of_nonneg_right hHΔ
  have hW'0 : 0 ≤ W' := hW0.trans hWW
  have hF : β ^ 2 * W / (2 * δ) ≤
      2 * B3 ^ 2 / δ * (A ^ 11 * (H / Δ) * X ^ 2 * (H⁻¹ * W')) := by
    have e1 : β ^ 2 * W / (2 * δ) =
        2 * B3 ^ 2 / δ * (A ^ 10 * (H / Δ) * (H / Δ) * (H⁻¹ * W)) := by
      rw [hβ, hd, div_pow, mul_pow, mul_pow, Real.sq_sqrt hH0.le]
      field_simp
    rw [e1]
    have h1 : H / Δ ≤ X ^ 2 :=
      (show H / Δ ≤ X by rw [hX]; linarith).trans (le_self_pow₀ hX1 two_ne_zero)
    have h2 : A ^ 10 ≤ A ^ 11 := pow_le_pow_right₀ hA (by norm_num)
    have h3 : (0 : ℝ) ≤ A ^ 11 := by positivity
    gcongr
  have hB40 : 0 ≤ B4 * A ^ 10 * X ^ 2 := (inv_nonneg.2 hs0.le).trans hsinv
  have hS : A * K1 / (d * s) * W ≤
      2 * K1 * B4 * (A ^ 11 * (H / Δ) * X ^ 2 * (H⁻¹ * W')) := by
    have e1 : A * K1 / (d * s) * W = 2 * K1 * A * (H / Δ) * (H⁻¹ * W) * s⁻¹ := by
      rw [hd]; field_simp
    have e2 : 2 * K1 * B4 * (A ^ 11 * (H / Δ) * X ^ 2 * (H⁻¹ * W')) =
        2 * K1 * A * (H / Δ) * (H⁻¹ * W') * (B4 * A ^ 10 * X ^ 2) := by ring
    rw [e1, e2]
    exact mul_le_mul (by gcongr) hsinv (by positivity) (by positivity)
  have e3 : (2 * B3 ^ 2 / δ + 2 * K1 * B4) * A ^ 11 * (H / Δ) * X ^ 2 * (H⁻¹ * W') =
      2 * B3 ^ 2 / δ * (A ^ 11 * (H / Δ) * X ^ 2 * (H⁻¹ * W')) +
        2 * K1 * B4 * (A ^ 11 * (H / Δ) * X ^ 2 * (H⁻¹ * W')) := by ring
  rw [e3]
  linarith

end PlanarASD.Squares
