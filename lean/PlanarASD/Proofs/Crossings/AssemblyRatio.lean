module

public import PlanarASD.Statements.Crossings.Access
public import PlanarASD.Statements.Crossings.Ratio
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Assembly of Proposition 6.8, "All indices", from the first lower bound and the
extension of a crossing at a maximal index. -/

public section

open MeasureTheory Set

namespace PlanarASD

theorem crossProb_zero {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → C(Plane, ℝ))
    (h : ℝ) : crossProb P ψ 0 h = 1 := by simp [crossProb]

theorem crossProb_nonneg {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → C(Plane, ℝ))
    (n : ℕ) (h : ℝ) : 0 ≤ crossProb P ψ n h := by
  unfold crossProb
  split_ifs
  · exact zero_le_one
  · exact measureReal_nonneg

theorem crossProb_le_one {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ψ : Ω → C(Plane, ℝ)) (n : ℕ) (h : ℝ) : crossProb P ψ n h ≤ 1 := by
  unfold crossProb
  split_ifs
  · exact le_rfl
  · exact measureReal_le_one

/-- Proof of Proposition 6.8 for a sequence of numbers: maximal indices occur in every interval of
length `k`. -/
private theorem ratio_of_steps {p : ℕ → ℝ} {A C C₁ C₂ : ℝ} {k : ℕ} (h0 : p 0 = 1)
    (hanti : ∀ m, 1 ≤ m → ∀ j, p (m + j) ≤ p m) (h1 : Real.exp (-C₁) ≤ p 1)
    (hA1 : C₁ ≤ A) (hA2 : C₂ + 1 ≤ A) (hA : 0 ≤ A) (hk : C < k) (hk1 : 1 ≤ k)
    (hext : ∀ m, 1 ≤ m → (∀ j ≤ m, p (m - j) ≤ Real.exp (A * j) * p m) →
      Real.exp (-C - C₂ * k) * p m ≤ p (m + k)) (hpos : ∀ m, 0 ≤ p m) :
    ∀ m, 1 ≤ m → ∀ j ≤ m, p (m - j) ≤ Real.exp (A * k * 1 + A * j) * p m := by
  set q : ℕ → ℝ := fun j => Real.exp (A * j) * p j with hq
  have hmax : ∀ m, (∀ j ≤ m, q j ≤ q m) → ∀ j ≤ m, p (m - j) ≤ Real.exp (A * j) * p m := by
    intro m h j hj
    have h2 := h (m - j) (Nat.sub_le _ _)
    simp only [hq] at h2
    rw [Nat.cast_sub hj, show A * m = A * (m - j) + A * j by ring, Real.exp_add, mul_assoc] at h2
    exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
  have hq1 : 1 ≤ q 1 := by
    have h2 : Real.exp (A * (1 : ℕ)) * Real.exp (-C₁) ≤ q 1 :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    rw [← Real.exp_add] at h2
    refine le_trans (Real.one_le_exp ?_) h2
    push_cast
    linarith
  -- a maximal index in `[m, m + k)`
  have key : ∀ m, 1 ≤ m → ∃ m', m ≤ m' ∧ m' ≤ m + k ∧ ∀ j ≤ m', q j ≤ q m' := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨1, le_rfl, by lia, fun j hj => ?_⟩
      interval_cases j
      · simpa [hq, h0] using hq1
      · exact le_rfl
    | succ m hm ih =>
      obtain ⟨m', h1', h2', h3'⟩ := ih
      rcases Nat.lt_or_ge m m' with hlt | hge
      · exact ⟨m', hlt, by lia, h3'⟩
      obtain rfl : m' = m := le_antisymm hge h1'
      -- the largest value on `[0, m + k]`, attained at the largest possible index
      obtain ⟨i, hi, himax⟩ := Finset.exists_max_image (Finset.range (m' + k + 1)) q ⟨0, by simp⟩
      have hstep : q m' < q (m' + k) ∨ q m' = 0 := by
        rcases (hpos m').eq_or_lt with h | h
        · right; simp [hq, ← h]
        left
        have h4 := hext m' hm (hmax m' h3')
        have h5 : Real.exp (A * (m' + k : ℕ)) * (Real.exp (-C - C₂ * k) * p m') ≤ q (m' + k) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        refine lt_of_lt_of_le ?_ h5
        rw [← mul_assoc, ← Real.exp_add]
        refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 ?_) h
        have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        push_cast
        nlinarith
      have hm0 : q m' ≠ 0 := by
        have := h3' 1 hm
        intro h
        linarith
      have hlt := hstep.resolve_right hm0
      have hi' : i ≤ m' + k := by simpa [Nat.lt_succ_iff] using hi
      refine ⟨i, ?_, by lia, fun j hj => himax j (by simp; lia)⟩
      by_contra hcon
      have h6 := h3' i (by lia)
      have h7 := himax (m' + k) (by simp)
      linarith
  intro m hm j hj
  obtain ⟨m', h1', h2', h3'⟩ := key m hm
  have h4 := hmax m' h3' (m' - m + j) (by lia)
  rw [show m' - (m' - m + j) = m - j by lia] at h4
  have h5 : p m' ≤ p m := by simpa [Nat.add_sub_cancel' h1'] using hanti m hm (m' - m)
  refine h4.trans (mul_le_mul (Real.exp_le_exp.2 ?_) h5 (hpos _) (Real.exp_pos _).le)
  have h6 : ((m' - m : ℕ) : ℝ) ≤ k := by exact_mod_cast (by lia : m' - m ≤ k)
  push_cast
  nlinarith

/-- `p_{m+j} ≤ p_m`, §6.1. -/
theorem crossProb_anti (hE : CrossingEvents.Stmt) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ψ : Ω → C(Plane, ℝ)) {m n : ℕ} (hmn : m ≤ n) {h h' : ℝ}
    (hh : h' ≤ h) : crossProb P ψ n h ≤ crossProb P ψ m h' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [crossProb_zero]
    exact crossProb_le_one P ψ n h
  have h3 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
  rw [crossProb, crossProb, ite_eq_right (by lia), ite_eq_right (by lia)]
  refine measureReal_mono fun ω hω => ?_
  exact (hE 0 1 (3 ^ n) h one_pos (h3 n)).2.2.2 1 (3 ^ m) h' le_rfl (h3 m)
    (pow_le_pow_right₀ (by norm_num) hmn) hh hω

/-- **Assembly of Proposition 6.8**. -/
theorem CrossRatio.proof_of (hE : CrossingEvents.Stmt) (h₁ : FirstLower.Stmt)
    (h₂ : CrossExtension.Stmt) : CrossRatio.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ φ μ hφ hμ a b ha hb
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ φ μ hφ hμ a b ha hb
  set A := 1 + max C₁ C₂ with hA
  have hAC₁ : C₁ ≤ A := by linarith [le_max_left C₁ C₂]
  have hAC₂ : C₂ + 1 ≤ A := by linarith [le_max_right C₁ C₂]
  obtain ⟨C, hC, h₂⟩ := h₂ A (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hk0 : (0 : ℝ) < k := hC.trans hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  refine ⟨A * k, by nlinarith, fun γ hγ Ω _ P _ ψ hψ m hm j hj => ?_⟩
  have h := ratio_of_steps (p := fun n => crossProb P ψ n 0) (A := A) (C := C) (C₁ := C₁)
    (C₂ := C₂) (k := k) (crossProb_zero P ψ 0)
    (fun m _ j => crossProb_anti hE P ψ (Nat.le_add_right m j) le_rfl)
    (by simpa using h₁ γ hγ Ω P ψ hψ 1 le_rfl) hAC₁ hAC₂ (by linarith) hk hk1
    (fun m hm h => h₂ γ hγ Ω P ψ hψ m hm h k hk1) (fun m => crossProb_nonneg P ψ m 0) m hm j hj
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (crossProb_nonneg P ψ m 0))
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ A) h0) (by linarith : (0 : ℝ) ≤ k - 1)]

end PlanarASD
