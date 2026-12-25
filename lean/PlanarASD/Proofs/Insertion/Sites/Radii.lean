module

public import PlanarASD.Defs.Sites
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The radii `Θ_L` as a finite set of exponents (proof of Lemma 10.5, (10.1))

For `L = 3 ^ (-N)` the radii of `siteRadii L` are `3 ^ m` with `m ∈ radiusIndex N`; there are at
least `N / 40` of them. These facts are used for `SiteNumber` and for Lemma 10.5. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Sites

/-- The exponents `m` with `3 ^ m ∈ Θ_L` for `L = 3 ^ (-N)`. -/
@[expose] def radiusIndex (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 * N : ℤ)) 0).filter fun m => -(6 * N : ℤ) ≤ 5 * m ∧ 10 * m ≤ -(11 * N : ℤ)

theorem mem_radiusIndex {N : ℕ} {m : ℤ} :
    m ∈ radiusIndex N ↔ -(6 * N : ℤ) ≤ 5 * m ∧ 10 * m ≤ -(11 * N : ℤ) := by
  simp only [radiusIndex, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

theorem zpow_three_injective : Function.Injective fun m : ℤ => (3 : ℝ) ^ m :=
  zpow_right_injective₀ (by norm_num) (by norm_num)

private theorem rpow_zpow_neg (N : ℕ) (e : ℝ) :
    ((3 : ℝ) ^ (-(N : ℤ))) ^ e = (3 : ℝ) ^ (-(N : ℝ) * e) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
  push_cast; rfl

theorem siteRadii_eq (N : ℕ) :
    siteRadii ((3 : ℝ) ^ (-(N : ℤ))) = (fun m : ℤ => (3 : ℝ) ^ m) '' radiusIndex N := by
  have key : ∀ m : ℤ, (((3 : ℝ) ^ (-(N : ℤ))) ^ (6 / 5 : ℝ) ≤ (3 : ℝ) ^ m ∧
      (3 : ℝ) ^ m ≤ ((3 : ℝ) ^ (-(N : ℤ))) ^ (11 / 10 : ℝ)) ↔ m ∈ radiusIndex N := by
    intro m
    rw [rpow_zpow_neg, rpow_zpow_neg, ← Real.rpow_intCast 3 m,
      Real.rpow_le_rpow_left_iff (by norm_num), Real.rpow_le_rpow_left_iff (by norm_num),
      mem_radiusIndex]
    refine and_congr ?_ ?_
    · rw [← Int.cast_le (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
    · rw [← Int.cast_le (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  ext R
  constructor
  · rintro ⟨⟨m, rfl⟩, h⟩
    exact ⟨m, (key m).1 h, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, rfl⟩, (key m).2 hm⟩

theorem card_radiusIndex {N : ℕ} (hN : 20 ≤ N) : N ≤ 40 * (radiusIndex N).card := by
  set a : ℤ := -((6 * N / 5 : ℕ) : ℤ) with ha
  have h : Finset.Ico a (a + (N / 20 : ℕ)) ⊆ radiusIndex N := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [mem_radiusIndex]
    omega
  have := Finset.card_le_card h
  rw [Int.card_Ico] at this
  omega

/-- A small triadic number is `3 ^ (-N)` with a large `N`. -/
theorem exists_nat_of_triadic {L : ℝ} (hL : IsTriadic L) {K : ℕ}
    (h : L ≤ (3 : ℝ) ^ (-(K : ℤ))) : ∃ N : ℕ, K ≤ N ∧ L = (3 : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨n, rfl⟩ := hL
  rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)] at h
  refine ⟨(-n).toNat, by omega, ?_⟩
  congr 1; omega

/-- `MostRadii`, in terms of the exponents. -/
theorem mostRadii_of_index {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {Good : ℝ → Ω → Prop}
    (h : P {ω | (radiusIndex N).card ≤
        4 * {m ∈ (radiusIndex N : Set ℤ) | ¬ Good ((3 : ℝ) ^ m) ω}.ncard} ≤
      ENNReal.ofReal (((3 : ℝ) ^ (-(N : ℤ))) ^ 4 / 4)) :
    MostRadii P ((3 : ℝ) ^ (-(N : ℤ))) Good := by
  have h1 : (siteRadii ((3 : ℝ) ^ (-(N : ℤ)))).ncard = (radiusIndex N).card := by
    rw [siteRadii_eq, ncard_image_of_injective _ zpow_three_injective, ncard_coe_finset]
  have h2 : ∀ ω, {R ∈ siteRadii ((3 : ℝ) ^ (-(N : ℤ))) | ¬ Good R ω}.ncard =
      {m ∈ (radiusIndex N : Set ℤ) | ¬ Good ((3 : ℝ) ^ m) ω}.ncard := by
    intro ω
    rw [← ncard_image_of_injective _ zpow_three_injective]
    congr 1
    rw [siteRadii_eq]
    ext R
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, hR⟩
      exact ⟨m, ⟨hm, hR⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hR⟩, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, hR⟩
  unfold MostRadii
  simp only [h1, h2]
  exact h

/-- `exp (-10 N)` beats `L⁴ / 4`, with a factor `2` to spare. -/
theorem two_exp_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 10 * (N : ℝ) ≤ x) :
    2 * Real.exp (-x) ≤ ((3 : ℝ) ^ (-(N : ℤ))) ^ 4 / 4 := by
  have h10 : (648 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← h2]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 10)
  have h3 : (81 : ℝ) ^ N * 8 ≤ Real.exp x := by
    have h4 : (648 : ℝ) ^ N ≤ Real.exp 10 ^ N := pow_le_pow_left₀ (by norm_num) h10 N
    rw [← Real.exp_nat_mul, mul_comm (N : ℝ)] at h4
    refine le_trans ?_ (h4.trans (Real.exp_le_exp.2 hx))
    rw [show (648 : ℝ) = 81 * 8 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  have e : ((3 : ℝ) ^ (-(N : ℤ))) ^ 4 = ((81 : ℝ) ^ N)⁻¹ := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e, Real.exp_neg]
  have h5 : (Real.exp x)⁻¹ ≤ ((81 : ℝ) ^ N * 8)⁻¹ := inv_anti₀ (by positivity) h3
  rw [mul_inv] at h5
  linarith

end PlanarASD.Sites
