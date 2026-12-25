module

public import PlanarASD.Statements.Insertion.Typical
public import PlanarASD.Statements.Field.Products
import PlanarASD.Proofs.Closing.Close1
import PlanarASD.Proofs.Insertion.Sites.ShellNorms
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Averages over the radii (proof of Lemma 10.5)

Proof of `ManyRadii.Stmt`. The sum of the `X_R` is Lipschitz with the constant `C_κ A₁ √n`, by the
Cauchy-Schwarz inequality, and `FieldConcentration` applies. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Sites

private theorem summable_weight {κ : ℝ} (hκ : 0 < κ) :
    Summable fun j : ℤ => (3 : ℝ) ^ (-(κ * |(j : ℝ)|)) := by
  have hr : (3 : ℝ) ^ (-κ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg : Summable fun n : ℕ => ((3 : ℝ) ^ (-κ)) ^ n :=
    summable_geometric_of_lt_one (by positivity) hr
  have e : ∀ n : ℕ, (3 : ℝ) ^ (-(κ * |((n : ℤ) : ℝ)|)) = ((3 : ℝ) ^ (-κ)) ^ n := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Int.cast_natCast, Nat.abs_cast,
      neg_mul]
  refine Summable.of_nat_of_neg (hg.congr fun n => (e n).symm) (hg.congr fun n => ?_)
  rw [Int.cast_neg, abs_neg, e n]

/-- The Cauchy-Schwarz bound of the proof of Lemma 10.5: with `s n = ∑_{m ∈ Θ} w (n - m)`, the sum
of `a n s n` is at most `S √#Θ ‖h‖`. -/
private theorem sum_tsum_le {a w : ℤ → ℝ} {M S : ℝ} (ha : ∀ n, 0 ≤ a n) (hw : ∀ j, 0 ≤ w j)
    (hws : Summable w) (hS : ∑' j, w j = S) (hM : 0 ≤ M)
    (haM : ∀ T : Finset ℤ, ∑ n ∈ T, a n ^ 2 ≤ M ^ 2) (Θ : Finset ℤ) :
    ∑ m ∈ Θ, ∑' n, a n * w (n - m) ≤ M * S * √Θ.card := by
  have hS0 : 0 ≤ S := hS ▸ tsum_nonneg hw
  have haM' : ∀ n, a n ≤ M := fun n => by
    have := haM {n}
    rw [Finset.sum_singleton] at this
    exact (sq_le_sq₀ (ha n) hM).1 this
  have hsh : ∀ m : ℤ, Summable fun n => w (n - m) := fun m =>
    hws.comp_injective (sub_left_injective (b := m))
  have hsh' : ∀ n : ℤ, Summable fun m => w (n - m) := fun n =>
    hws.comp_injective (sub_right_injective (b := n))
  have hsum : ∀ m : ℤ, Summable fun n => a n * w (n - m) := fun m =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (ha n) (hw _))
      (fun n => mul_le_mul_of_nonneg_right (haM' n) (hw _)) ((hsh m).mul_left M)
  set s : ℤ → ℝ := fun n => ∑ m ∈ Θ, w (n - m) with hs
  have hs0 : ∀ n, 0 ≤ s n := fun n => Finset.sum_nonneg fun _ _ => hw _
  have hsS : ∀ n, s n ≤ S := by
    intro n
    have h1 : ∑' m, w (n - m) = S := by
      rw [← hS]; exact (Equiv.subLeft n).tsum_eq w
    rw [← h1]
    exact (hsh' n).sum_le_tsum Θ fun m _ => hw _
  have hsT : ∀ T : Finset ℤ, ∑ n ∈ T, s n ≤ Θ.card * S := by
    intro T
    rw [hs, Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul Θ _ S fun m _ => ?_).trans_eq (nsmul_eq_mul _ _)
    have h1 : ∑' n, w (n - m) = S := by
      rw [← hS]; exact (Equiv.subRight m).tsum_eq w
    rw [← h1]
    exact (hsh m).sum_le_tsum T fun n _ => hw _
  have e : ∑ m ∈ Θ, ∑' n, a n * w (n - m) = ∑' n, a n * s n := by
    rw [← Summable.tsum_finsetSum fun m _ => hsum m]
    exact tsum_congr fun n => (Finset.mul_sum _ _ _).symm
  rw [e]
  refine Real.tsum_le_of_sum_le (fun n => mul_nonneg (ha n) (hs0 n)) fun T => ?_
  have h1 : ∑ n ∈ T, s n ^ 2 ≤ S ^ 2 * Θ.card := by
    calc ∑ n ∈ T, s n ^ 2 ≤ ∑ n ∈ T, S * s n := Finset.sum_le_sum fun n _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hsS n) (hs0 n)
      _ = S * ∑ n ∈ T, s n := (Finset.mul_sum _ _ _).symm
      _ ≤ S * (Θ.card * S) := mul_le_mul_of_nonneg_left (hsT T) hS0
      _ = S ^ 2 * Θ.card := by ring
  refine (Real.sum_mul_le_sqrt_mul_sqrt T a s).trans ?_
  have h2 : √(∑ n ∈ T, a n ^ 2) ≤ M := (Real.sqrt_le_iff).2 ⟨hM, haM T⟩
  have h3 : √(∑ n ∈ T, s n ^ 2) ≤ S * √Θ.card := by
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hS0]
  rw [mul_assoc]
  exact mul_le_mul h2 h3 (Real.sqrt_nonneg _) hM

end PlanarASD.Sites

namespace PlanarASD

open Sites in
/-- Step `u.many.radii`, (10.10), proof of Lemma 10.5. -/
theorem ManyRadii.proof : ManyRadii.Stmt := by
  intro κ hκ
  set w : ℤ → ℝ := fun j => (3 : ℝ) ^ (-(κ * |(j : ℝ)|)) with hw
  have hws : Summable w := summable_weight hκ
  have hw0 : ∀ j, 0 ≤ w j := fun j => by positivity
  set S : ℝ := ∑' j, w j with hS
  have hS0 : 0 < S := hws.tsum_pos hw0 0 (by simp only [hw]; positivity)
  refine ⟨1 / (128 * S ^ 2), by positivity, ?_⟩
  intro μ _ Ω _ P _ W hW ι _ k X hX Θ Φ A₁ hA₁ hΦ hLip t ht
  have ht0 : 0 ≤ t := by linarith
  set n : ℕ := Θ.card with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · refine (prob_le_one).trans ?_
    rw [h0, Nat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact ENNReal.one_le_ofReal.2 (by norm_num)
  set Ψ : (ι → C(Plane, ℝ)) → ℝ := fun f => ∑ m ∈ Θ, Φ m f with hΨ
  set σ : ℝ := A₁ * S * √n with hσ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have hσ0 : 0 < σ := mul_pos (mul_pos hA₁ hS0) (Real.sqrt_pos.2 hn0)
  have hΨm : Measurable Ψ := Finset.measurable_sum _ fun m hm => (hΦ m hm).1
  have hXm : Measurable fun ω i => X i ω := measurable_pi_iff.2 fun i => (hX i).measurable
  have hFC := FieldConcentration.proof μ Ω P W hW ι k X hX Ψ hΨm σ hσ0 (fun h => by
    obtain ⟨F, hF, hae⟩ := hLip h
    refine ⟨F, hF, ?_⟩
    filter_upwards [hae] with ω hω
    have e : Ψ (fun i => X i ω + F i) - Ψ (fun i => X i ω) =
        ∑ m ∈ Θ, (Φ m (fun i => X i ω + F i) - Φ m fun i => X i ω) :=
      (Finset.sum_sub_distrib _ _).symm
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hω).trans ?_)
    have hb := sum_tsum_le (a := fun l => shellNorm h l) (w := w) (M := ‖h‖) (S := S)
      (shellNorm_nonneg h) hw0 hws hS.symm (norm_nonneg h) (sum_shellNorm_sq_le h) Θ
    have e2 : ∀ m : ℤ, (∑' l : ℤ, shellNorm h l * (3 : ℝ) ^ (-(κ * |(l : ℝ) - m|))) =
        ∑' l : ℤ, shellNorm h l * w (l - m) := fun m => by
      refine tsum_congr fun l => ?_
      simp only [hw, Int.cast_sub]
    simp only [e2]
    rw [← Finset.mul_sum, hσ]
    refine (mul_le_mul_of_nonneg_left hb hA₁.le).trans_eq ?_
    rw [← hn]; ring)
  obtain ⟨hint, hconc⟩ := hFC
  have hmean : ∫ ω, Ψ (fun i => X i ω) ∂P ≤ n * A₁ := by
    have h1 : ∀ m ∈ Θ, Integrable (fun ω => Φ m fun i => X i ω) P ∧
        ∫ ω, Φ m (fun i => X i ω) ∂P ≤ A₁ := by
      intro m hm
      have hme : Measurable fun ω => Φ m fun i => X i ω := (hΦ m hm).1.comp hXm
      have h0 : 0 ≤ᵐ[P] fun ω => Φ m fun i => X i ω := .of_forall fun ω => (hΦ m hm).2.1 _
      have hi : Integrable (fun ω => Φ m fun i => X i ω) P :=
        ⟨hme.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2
          ((hΦ m hm).2.2.trans_lt ENNReal.ofReal_lt_top)⟩
      refine ⟨hi, ?_⟩
      rw [← ENNReal.ofReal_le_ofReal_iff hA₁.le, ofReal_integral_eq_lintegral_ofReal hi h0]
      exact (hΦ m hm).2.2
    rw [hΨ]
    simp only
    rw [integral_finsetSum _ fun m hm => (h1 m hm).1]
    refine (Finset.sum_le_card_nsmul Θ _ A₁ fun m hm => (h1 m hm).2).trans_eq ?_
    rw [nsmul_eq_mul]
  refine le_trans (measure_mono fun ω hω => ?_) ((hconc (n * t / 8) (by positivity)).trans
    (le_of_eq ?_))
  · simp only [mem_ofPred_eq] at hω ⊢
    set T := Θ.filter fun m => t < Φ m fun i => X i ω with hT
    have hTc : {m ∈ (Θ : Set ℤ) | t < Φ m fun i => X i ω}.ncard = T.card := by
      rw [← ncard_coe_finset, hT, Finset.coe_filter]
      rfl
    rw [hTc] at hω
    have h1 : (T.card : ℝ) * t ≤ Ψ fun i => X i ω := by
      have h2 : ∑ m ∈ T, t ≤ ∑ m ∈ T, Φ m fun i => X i ω :=
        Finset.sum_le_sum fun m hm => (Finset.mem_filter.1 hm).2.le
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      refine h2.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun m hm _ => (hΦ m hm).2.1 _)
    have h3 : (n : ℝ) ≤ 4 * T.card := by exact_mod_cast hω
    have h4 : (n : ℝ) * t ≤ 4 * T.card * t := mul_le_mul_of_nonneg_right h3 ht0
    have h5 : (n : ℝ) * A₁ ≤ n * (t / 8) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0.le
    refine le_trans ?_ (le_abs_self _)
    linarith
  · have e : -(n * t / 8) ^ 2 / (2 * σ ^ 2) = -(1 / (128 * S ^ 2) * n * (t / A₁) ^ 2) := by
      rw [hσ, mul_pow, mul_pow, Real.sq_sqrt hn0.le]
      have := hA₁.ne'
      have := hS0.ne'
      have := hn0.ne'
      field_simp
      ring
    rw [e]

end PlanarASD
