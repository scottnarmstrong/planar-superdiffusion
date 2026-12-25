module

public import PlanarASD.Defs.Sites
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-!
# Mesh squares that meet a bounded set

Counting for §10.3: there are at most `C L^{-2}` mesh squares of side `L ≤ 1` that meet a
bounded set (proof of Lemma 10.4). Also the choice `a = 3^{-m}` of the triadic scales.
-/

public section

open Set

namespace PlanarASD.Stability

/-- A bound for the indices of the mesh squares of side `L` that meet the disk of radius `R`. -/
theorem abs_index_le {L R : ℝ} (hL : 0 < L) {k : Fin 2 → ℤ}
    (hk : (meshSquare L k ∩ Metric.closedBall 0 R).Nonempty) (i : Fin 2) :
    |(k i : ℝ)| ≤ R / L + 1 := by
  obtain ⟨x, hx, hxR⟩ := hk
  rw [mem_closedBall_zero_iff] at hxR
  have h1 := (mem_meshSquare.1 hx) i
  have h2 : |x i| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans hxR
  have h3 := abs_le.1 h2
  have h4 : R / L + 1 = (R + L) / L := by field_simp
  rw [h4, le_div_iff₀ hL, ← abs_of_pos hL, ← abs_mul, abs_of_pos hL, abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]

/-- At most `(2R+5)² L^{-2}` mesh squares of side `L ≤ 1` meet the disk of radius `R`. -/
theorem exists_index_finset {R : ℝ} (hR : 0 ≤ R) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    ∃ S : Finset (Fin 2 → ℤ),
      (∀ k, (meshSquare L k ∩ Metric.closedBall 0 R).Nonempty → k ∈ S) ∧
      (S.card : ℝ) ≤ (2 * R + 5) ^ 2 / L ^ 2 := by
  set M : ℤ := ⌈R / L + 1⌉ with hM
  have hRL : 0 ≤ R / L + 1 := by positivity
  have hM0 : 0 ≤ M := Int.ceil_nonneg hRL
  refine ⟨Finset.Icc (fun _ => -M) fun _ => M, fun k hk => ?_, ?_⟩
  · have h : ∀ i, -M ≤ k i ∧ k i ≤ M := fun i => by
      have h1 := abs_le.1 ((abs_index_le hL hk i).trans (Int.le_ceil _))
      rw [← hM] at h1
      exact_mod_cast h1
    exact Finset.mem_Icc.2 ⟨fun i => (h i).1, fun i => (h i).2⟩
  · rw [Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : (((M + 1 - -M).toNat : ℕ) : ℝ) ≤ (2 * R + 5) / L := by
      have e : (((M + 1 - -M).toNat : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by
        have : (((M + 1 - -M).toNat : ℕ) : ℤ) = 2 * M + 1 := by
          rw [Int.toNat_of_nonneg (by omega)]; ring
        exact_mod_cast this
      rw [e, le_div_iff₀ hL]
      have h2 := (Int.ceil_lt_add_one (R / L + 1)).le
      rw [← hM] at h2
      have h3 : R / L * L = R := div_mul_cancel₀ R hL.ne'
      nlinarith [mul_le_mul_of_nonneg_right h2 hL.le]
    push_cast
    rw [← div_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2

/-- A bounded set lies in a disk around `0` with a nonnegative radius. -/
theorem exists_radius {V : Set Plane} (hV : Bornology.IsBounded V) :
    ∃ R : ℝ, 0 ≤ R ∧ V ⊆ Metric.closedBall 0 R := by
  obtain ⟨R, hR⟩ := hV.subset_closedBall 0
  exact ⟨max R 0, le_max_right _ _,
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

/-- A triadic number `a ≤ 3^{-m₀}` is `3^{-m}` with `m ≥ m₀`. -/
theorem exists_eq_of_triadic {a : ℝ} (ha : IsTriadic a) {m₀ : ℕ} (h : a ≤ ((3 : ℝ)⁻¹) ^ m₀) :
    ∃ m : ℕ, m₀ ≤ m ∧ a = ((3 : ℝ)⁻¹) ^ m := by
  obtain ⟨n, rfl⟩ := ha
  rw [inv_pow, ← zpow_natCast, ← zpow_neg] at h
  have h1 : n ≤ -(m₀ : ℤ) := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h
  refine ⟨(-n).toNat, by omega, ?_⟩
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem isClosed_closedSquare (z : Plane) (l : ℝ) : IsClosed (closedSquare z l) := by
  have e : closedSquare z l = ⋂ i, {x : Plane | |x i - z i| ≤ l / 2} := by
    ext x; simp [closedSquare]
  rw [e]
  refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
  exact ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs

theorem isCompact_closedSquare (z : Plane) (l : ℝ) : IsCompact (closedSquare z l) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedSquare z l)
    ((Metric.isBounded_closedBall (x := z) (r := l)).subset fun x hx => ?_)
  have h0 := hx 0
  have h1 := hx 1
  have hl : 0 ≤ l := by linarith [(abs_nonneg _).trans h0]
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨hl, ?_⟩
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

theorem convex_closedSquare (z : Plane) (l : ℝ) : Convex ℝ (closedSquare z l) := by
  intro x hx y hy s t hs ht hst i
  have e : (s • x + t • y) i - z i = s * (x i - z i) + t * (y i - z i) := by
    have h : (s • x + t • y) i = s * x i + t * y i := by simp
    rw [h]
    linear_combination (z i) * hst
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  calc s * |x i - z i| + t * |y i - z i| ≤ s * (l / 2) + t * (l / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) hs) (mul_le_mul_of_nonneg_left (hy i) ht)
    _ = l / 2 := by rw [← add_mul, hst, one_mul]

end PlanarASD.Stability
