module

public import PlanarASD.Proofs.Gauss.Comparison.StdNormal
public import Mathlib.Data.Matrix.Mul
import PlanarASD.Proofs.Gauss.Comparison.Block
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Chebyshev

/-! # The moments of the density, uniformly in the number of layers

Tool for `Comparison`, the steps "Division into blocks" and "The product" of
the proof of Lemma 6.6. The index `(a, i)` of a block is a space and a layer, `δ` is
`3 ^ (-ξ g)` and `θ` is `3 ^ (-ξ)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace PlanarASD.Comparison

variable {k N : ℕ}

private theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

private noncomputable def tau (θ δ : ℝ) (s s' : Fin k × Fin N) : ℝ :=
  δ * θ ^ (s.2 : ℕ) * θ ^ (s'.2 : ℕ)

private theorem sum_pow_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∑ s : Fin k × Fin N, θ ^ (s.2 : ℕ) ≤ k * ∑' i : ℕ, θ ^ i := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Fin.sum_univ_eq_sum_range (fun i => θ ^ i)]
  exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun i _ => by positivity

private theorem summable_succ_mul {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    Summable fun i : ℕ => (1 + (i : ℝ)) * θ ^ i := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖θ‖ < 1 by rwa [Real.norm_of_nonneg h0.le])
  refine ((summable_geometric_of_lt_one h0.le h1).add h).congr fun i => ?_
  ring

private theorem sum_succ_mul_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∑ s : Fin k × Fin N, (1 + ((s.2 : ℕ) : ℝ)) * θ ^ (s.2 : ℕ) ≤
      k * ∑' i : ℕ, (1 + (i : ℝ)) * θ ^ i := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 + (i : ℝ)) * θ ^ i)]
  exact (summable_succ_mul h0 h1).sum_le_tsum _ fun i _ => by positivity

section Pointwise

variable {κ : Fin k × Fin N → Type} [∀ s, Fintype (κ s)]

/-- The normalized block `M_{ss'}` of the proof of Lemma 6.6. -/
private noncomputable def blk (T : Matrix (Σ s, κ s) (Σ s, κ s) ℝ) (K₀ θ δ : ℝ)
    (s s' : Fin k × Fin N) : Matrix (κ s) (κ s') ℝ :=
  fun m n => T ⟨s, m⟩ ⟨s', n⟩ / (K₀ * tau θ δ s s')

private noncomputable def phi (T : Matrix (Σ s, κ s) (Σ s, κ s) ℝ) (K₀ θ δ : ℝ)
    (s s' : Fin k × Fin N) (q : (κ s → ℝ) × (κ s' → ℝ)) : ℝ :=
  |q.1 ⬝ᵥ blk T K₀ θ δ s s' *ᵥ q.2| +
    (blk T K₀ θ δ s s' *ᵥ q.2) ⬝ᵥ (blk T K₀ θ δ s s' *ᵥ q.2)

private theorem mulVec_eq (T : Matrix (Σ s, κ s) (Σ s, κ s) ℝ) {K₀ θ δ : ℝ} (hK : 0 < K₀)
    (hθ : 0 < θ) (hδ : 0 < δ) (y : (Σ s, κ s) → ℝ) (s : Fin k × Fin N) (m : κ s) :
    (T *ᵥ y) ⟨s, m⟩ = ∑ s', K₀ * tau θ δ s s' *
      (blk T K₀ θ δ s s' *ᵥ fun n => y ⟨s', n⟩) m := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, Finset.mul_sum, blk]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun n _ => ?_
  have : K₀ * tau θ δ s s' ≠ 0 := by unfold tau; positivity
  generalize K₀ * tau θ δ s s' = c at this ⊢
  field_simp

/-- (6.6), proof of Lemma 6.6: a quadratic form of `T` is bounded by a weighted sum over the pairs
of blocks. -/
private theorem quadratic_le (T : Matrix (Σ s, κ s) (Σ s, κ s) ℝ) {K₀ θ δ q : ℝ} (hK : 0 < K₀)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hq : ∑ s : Fin k × Fin N, θ ^ (s.2 : ℕ) ≤ q) (y : (Σ s, κ s) → ℝ) :
    |y ⬝ᵥ T *ᵥ y| + 2 * ((T *ᵥ y) ⬝ᵥ (T *ᵥ y)) ≤ ∑ s, ∑ s', (K₀ + 2 * q * K₀ ^ 2) *
      tau θ δ s s' * phi T K₀ θ δ s s' (fun m => y ⟨s, m⟩, fun n => y ⟨s', n⟩) := by
  have ht : ∀ s s' : Fin k × Fin N, 0 < tau θ δ s s' := fun s s' => by unfold tau; positivity
  have hq0 : 0 ≤ q := le_trans (Finset.sum_nonneg fun s _ => by positivity) hq
  let v : ∀ s s' : Fin k × Fin N, κ s → ℝ := fun s s' =>
    blk T K₀ θ δ s s' *ᵥ fun n => y ⟨s', n⟩
  let a : Fin k × Fin N → Fin k × Fin N → ℝ := fun s s' => |(fun m => y ⟨s, m⟩) ⬝ᵥ v s s'|
  let b : Fin k × Fin N → Fin k × Fin N → ℝ := fun s s' => v s s' ⬝ᵥ v s s'
  have ha0 : ∀ s s', 0 ≤ a s s' := fun s s' => abs_nonneg _
  have hb0 : ∀ s s', 0 ≤ b s s' := fun s s' => Finset.sum_nonneg fun m _ => mul_self_nonneg _
  have h1 : |y ⬝ᵥ T *ᵥ y| ≤ ∑ s, ∑ s', K₀ * tau θ δ s s' * a s s' := by
    have e : y ⬝ᵥ T *ᵥ y =
        ∑ s, ∑ s', K₀ * tau θ δ s s' * ((fun m => y ⟨s, m⟩) ⬝ᵥ v s s') := by
      simp only [dotProduct]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [mulVec_eq T hK hθ hδ y s, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun m _ => by
        simp only [v]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
    rw [abs_mul, abs_of_pos (mul_pos hK (ht s s'))]
  have h2 : (T *ᵥ y) ⬝ᵥ (T *ᵥ y) ≤ ∑ s, ∑ s', q * K₀ ^ 2 * tau θ δ s s' * b s s' := by
    simp only [dotProduct]
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun s _ => ?_
    have hm : ∀ m, (T *ᵥ y) ⟨s, m⟩ * (T *ᵥ y) ⟨s, m⟩ ≤
        ∑ s', q * K₀ ^ 2 * tau θ δ s s' * (v s s' m * v s s' m) := fun m => by
      rw [← pow_two, mulVec_eq T hK hθ hδ y s m]
      have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun s' => K₀ * tau θ δ s s' * v s s' m)
        (f := fun s' : Fin k × Fin N => θ ^ (s'.2 : ℕ))
        (g := fun s' => K₀ ^ 2 * (tau θ δ s s' * (δ * θ ^ (s.2 : ℕ))) * v s s' m ^ 2)
        (fun s' _ => by positivity) (fun s' _ => by have := ht s s'; positivity)
        (fun s' _ => le_of_eq (by unfold tau; ring))
      refine cs.trans ?_
      calc _ ≤ q * ∑ s', K₀ ^ 2 * (tau θ δ s s' * (δ * θ ^ (s.2 : ℕ))) * v s s' m ^ 2 :=
            mul_le_mul_of_nonneg_right hq
              (Finset.sum_nonneg fun s' _ => by have := ht s s'; positivity)
        _ ≤ q * ∑ s', K₀ ^ 2 * tau θ δ s s' * v s s' m ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ => ?_) hq0
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            refine mul_le_of_le_one_right (ht s s').le ?_
            exact mul_le_one_aux hδ1 (by positivity) (pow_le_one₀ hθ.le hθ1.le)
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s' _ => by ring
    refine (Finset.sum_le_sum fun m _ => hm m).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [b, dotProduct, Finset.mul_sum]
  calc _ ≤ ∑ s, ∑ s', K₀ * tau θ δ s s' * a s s' +
        2 * ∑ s, ∑ s', q * K₀ ^ 2 * tau θ δ s s' * b s s' := by linarith
    _ = ∑ s, ∑ s', (K₀ * tau θ δ s s' * a s s' +
          2 * (q * K₀ ^ 2 * tau θ δ s s' * b s s')) := by
        simp only [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_
        change _ ≤ (K₀ + 2 * q * K₀ ^ 2) * tau θ δ s s' * (a s s' + b s s')
        have p1 : 0 ≤ 2 * q * K₀ ^ 2 * tau θ δ s s' * a s s' := by
          have := ht s s'; have := ha0 s s'; positivity
        have p2 : 0 ≤ K₀ * tau θ δ s s' * b s s' := by
          have := ht s s'; have := hb0 s s'; positivity
        linarith

end Pointwise

/-- The steps "Division into blocks", "One block" and "The product" of the proof of Lemma 6.6, for
one law `ρ` whose pairs of blocks have the densities of the lemma. -/
theorem exists_moment_bound (k : ℕ) {K₀ θ : ℝ} (hK : 0 < K₀) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (N : ℕ) (κ : Fin k × Fin N → Type) [∀ s, Fintype (κ s)]
      (T : Matrix (Σ s, κ s) (Σ s, κ s) ℝ) (A δ : ℝ), 1 ≤ A → 0 < δ → A * δ ≤ c →
      (∀ s s', s.1 = s'.1 → ∀ m n, T ⟨s, m⟩ ⟨s', n⟩ = 0) →
      (∀ s s', s.1 ≠ s'.1 → ∑ m, ∑ n, T ⟨s, m⟩ ⟨s', n⟩ ^ 2 ≤
        (K₀ * (δ * θ ^ (s.2 : ℕ) * θ ^ (s'.2 : ℕ))) ^ 2) →
      ∑ i, ∑ j, T i j ^ 2 ≤ 1 / 4 ∧
      ∀ ρ : Measure ((Σ s, κ s) → ℝ), IsProbabilityMeasure ρ →
        (∀ s s', s.1 ≠ s'.1 → ∀ F : (κ s → ℝ) × (κ s' → ℝ) → ℝ≥0∞, Measurable F →
          ∫⁻ y, F (fun m => y ⟨s, m⟩, fun n => y ⟨s', n⟩) ∂ρ ≤
            ENNReal.ofReal (Real.exp (A * (2 + (s.2 : ℕ) + (s'.2 : ℕ)))) *
              ∫⁻ q, F q ∂(stdNormal (κ s)).prod (stdNormal (κ s'))) →
        ∫⁻ y, ENNReal.ofReal (Real.exp
          (1 + |y ⬝ᵥ T *ᵥ y| + 2 * ((T *ᵥ y) ⬝ᵥ (T *ᵥ y)))) ∂ρ ≤ ENNReal.ofReal C := by
  obtain ⟨K, hK1, hblock⟩ := exists_block_bound
  set q : ℝ := k * ∑' i : ℕ, θ ^ i with hqdef
  set r : ℝ := k * ∑' i : ℕ, (1 + (i : ℝ)) * θ ^ i with hrdef
  have hq0 : 0 ≤ q := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun i => by positivity)
  have hr0 : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun i => by positivity)
  set C₁ : ℝ := K₀ + 2 * q * K₀ ^ 2 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set B : ℝ := 1 + 8 * C₁ * q ^ 2 + 16 * C₁ * q * r + 4 * K₀ ^ 2 * q ^ 2 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B⁻¹, Real.exp 2 * K, inv_pos.2 hB0, ?_, ?_⟩
  · have := Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  intro N κ _ T A δ hA hδ hAδ hT0 hT
  have hAB : A * δ * B ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hAδ hB0.le
    rwa [inv_mul_cancel₀ hB0.ne'] at this
  have hδA : δ ≤ A * δ := le_mul_of_one_le_left hδ.le hA
  have hAδ0 : 0 < A * δ := hδ.trans_le hδA
  have t1 : 0 ≤ A * δ * (8 * C₁ * q ^ 2) := by positivity
  have t2 : 0 ≤ A * δ * (16 * C₁ * q * r) := by positivity
  have t3 : 0 ≤ A * δ * (4 * K₀ ^ 2 * q ^ 2) := by positivity
  have hexp : A * δ * B = A * δ + A * δ * (8 * C₁ * q ^ 2) + A * δ * (16 * C₁ * q * r) +
      A * δ * (4 * K₀ ^ 2 * q ^ 2) := by rw [hB]; ring
  have hδ1 : δ ≤ 1 := by linarith
  have c1 : 8 * C₁ * (δ * q ^ 2) ≤ 1 := by
    have : δ * (8 * C₁ * q ^ 2) ≤ A * δ * (8 * C₁ * q ^ 2) :=
      mul_le_mul_of_nonneg_right hδA (by positivity)
    linarith
  have c2 : 8 * C₁ * (A * (2 * δ * (q * r))) ≤ 1 := by linarith
  have c3 : K₀ ^ 2 * (δ * q ^ 2) ≤ 1 / 4 := by
    have : δ * (4 * K₀ ^ 2 * q ^ 2) ≤ A * δ * (4 * K₀ ^ 2 * q ^ 2) :=
      mul_le_mul_of_nonneg_right hδA (by positivity)
    linarith
  have hsum := sum_pow_le (k := k) (N := N) hθ hθ1
  have hsum' := sum_succ_mul_le (k := k) (N := N) hθ hθ1
  rw [← hqdef] at hsum
  rw [← hrdef] at hsum'
  have hs0 : 0 ≤ ∑ s : Fin k × Fin N, θ ^ (s.2 : ℕ) := Finset.sum_nonneg fun s _ => by positivity
  have hs0' : 0 ≤ ∑ s : Fin k × Fin N, (1 + ((s.2 : ℕ) : ℝ)) * θ ^ (s.2 : ℕ) :=
    Finset.sum_nonneg fun s _ => by positivity
  have ht : ∀ s s' : Fin k × Fin N, 0 < tau θ δ s s' := fun s s' => by unfold tau; positivity
  have ht1 : ∀ s s' : Fin k × Fin N, tau θ δ s s' ≤ 1 := fun s s' => by
    unfold tau
    exact mul_le_one_aux (mul_le_one_aux hδ1 (by positivity) (pow_le_one₀ hθ.le hθ1.le))
      (by positivity) (pow_le_one₀ hθ.le hθ1.le)
  have S1 : ∑ s : Fin k × Fin N, ∑ s' : Fin k × Fin N, tau θ δ s s' ≤ δ * q ^ 2 := by
    have e : ∑ s : Fin k × Fin N, ∑ s' : Fin k × Fin N, tau θ δ s s' =
        δ * ((∑ s : Fin k × Fin N, θ ^ (s.2 : ℕ)) * ∑ s : Fin k × Fin N, θ ^ (s.2 : ℕ)) := by
      rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, tau, mul_assoc]
    rw [e, pow_two]
    gcongr
  have S2 : ∑ s : Fin k × Fin N, ∑ s' : Fin k × Fin N,
      tau θ δ s s' * (2 + (s.2 : ℕ) + (s'.2 : ℕ)) ≤ 2 * δ * (q * r) := by
    have e : ∑ s : Fin k × Fin N, ∑ s' : Fin k × Fin N,
        tau θ δ s s' * (2 + (s.2 : ℕ) + (s'.2 : ℕ)) =
        δ * ((∑ s : Fin k × Fin N, θ ^ (s.2 : ℕ)) *
          ∑ s : Fin k × Fin N, (1 + ((s.2 : ℕ) : ℝ)) * θ ^ (s.2 : ℕ)) +
        δ * ((∑ s : Fin k × Fin N, (1 + ((s.2 : ℕ) : ℝ)) * θ ^ (s.2 : ℕ)) *
          ∑ s : Fin k × Fin N, θ ^ (s.2 : ℕ)) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, tau]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring
    rw [e, mul_comm (∑ s : Fin k × Fin N, (1 + ((s.2 : ℕ) : ℝ)) * θ ^ (s.2 : ℕ))]
    have := mul_le_mul hsum hsum' hs0' hq0
    have := mul_le_mul_of_nonneg_left this hδ.le
    linarith
  -- the blocks have a Hilbert-Schmidt norm of at most one
  have hblk0 : ∀ s s', s.1 = s'.1 → blk T K₀ θ δ s s' = 0 := fun s s' h => by
    ext m n; simp [blk, hT0 s s' h m n]
  have hblk : ∀ s s', s.1 ≠ s'.1 → ∑ m, ∑ n, blk T K₀ θ δ s s' m n ^ 2 ≤ 1 := fun s s' h => by
    simp only [blk, div_pow, ← Finset.sum_div]
    have hp : 0 < K₀ * tau θ δ s s' := mul_pos hK (ht s s')
    rw [div_le_one (by positivity)]
    exact hT s s' h
  refine ⟨?_, fun ρ _ hρ => ?_⟩
  · rw [Fintype.sum_sigma]
    have e : ∀ s, ∑ m, ∑ j, T ⟨s, m⟩ j ^ 2 = ∑ s', ∑ m, ∑ n, T ⟨s, m⟩ ⟨s', n⟩ ^ 2 := fun s => by
      simp_rw [Fintype.sum_sigma]
      rw [Finset.sum_comm]
    simp_rw [e]
    calc _ ≤ ∑ s, ∑ s', K₀ ^ 2 * tau θ δ s s' :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => by
            have hp := ht s s'
            by_cases h : s.1 = s'.1
            · simp only [hT0 s s' h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                Finset.sum_const_zero]
              positivity
            · refine (hT s s' h).trans ?_
              change (K₀ * tau θ δ s s') ^ 2 ≤ _
              rw [mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              nlinarith [ht1 s s']
      _ = K₀ ^ 2 * ∑ s, ∑ s', tau θ δ s s' := by simp only [Finset.mul_sum]
      _ ≤ K₀ ^ 2 * (δ * q ^ 2) := mul_le_mul_of_nonneg_left S1 (sq_nonneg _)
      _ ≤ _ := c3
  · let lam : (Fin k × Fin N) × (Fin k × Fin N) → ℝ := fun p => 8 * C₁ * tau θ δ p.1 p.2
    let f : (Fin k × Fin N) × (Fin k × Fin N) → ((Σ s, κ s) → ℝ) → ℝ≥0∞ := fun p y =>
      ENNReal.ofReal (Real.exp
        (phi T K₀ θ δ p.1 p.2 (fun m => y ⟨p.1, m⟩, fun n => y ⟨p.2, n⟩) / 8))
    have hlam0 : ∀ p, 0 ≤ lam p := fun p => by have := ht p.1 p.2; positivity
    have hlam : ∑ p, lam p ≤ 1 := by
      rw [Fintype.sum_prod_type]
      simp only [lam, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left S1 (by positivity)).trans c1
    have hphi : ∀ s s', Measurable (phi T K₀ θ δ s s') := fun s s' => by
      unfold phi; simp only [dotProduct, mulVec]; fun_prop
    have hf : ∀ p, Measurable (f p) := fun p => by
      have h1 : Measurable fun y : (Σ s, κ s) → ℝ =>
          ((fun m => y ⟨p.1, m⟩, fun n => y ⟨p.2, n⟩) : (κ p.1 → ℝ) × (κ p.2 → ℝ)) := by
        fun_prop
      have := (hphi p.1 p.2).comp h1
      simp only [Function.comp_def] at this
      fun_prop
    let E : (Fin k × Fin N) × (Fin k × Fin N) → ℝ := fun p =>
      Real.exp (Real.log K + A * (2 + (p.1.2 : ℕ) + (p.2.2 : ℕ)))
    have hint : ∀ p, ∫⁻ y, f p y ∂ρ ≤ ENNReal.ofReal (E p) := fun p => by
      have hA0 : 0 ≤ A * (2 + (p.1.2 : ℕ) + (p.2.2 : ℕ)) := by positivity
      by_cases h : p.1.1 = p.2.1
      · simp only [f, phi, hblk0 _ _ h, zero_mulVec, dotProduct_zero, abs_zero, add_zero, zero_div,
          Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
        exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (add_nonneg (Real.log_nonneg hK1) hA0))
      · refine (hρ p.1 p.2 h (fun q => ENNReal.ofReal (Real.exp (phi T K₀ θ δ p.1 p.2 q / 8)))
          (by have := hphi p.1 p.2; fun_prop)).trans ?_
        refine (mul_le_mul_right (hblock _ _ _ (hblk _ _ h)) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        simp only [E]
        rw [Real.exp_add, Real.exp_log (by linarith), mul_comm]
    have hpt : ∀ y, ENNReal.ofReal (Real.exp
        (1 + |y ⬝ᵥ T *ᵥ y| + 2 * ((T *ᵥ y) ⬝ᵥ (T *ᵥ y)))) ≤
        ENNReal.ofReal (Real.exp 1) * ∏ p, f p y ^ lam p := fun y => by
      have e : ∏ p, f p y ^ lam p = ENNReal.ofReal (Real.exp (∑ p, lam p *
          (phi T K₀ θ δ p.1 p.2 (fun m => y ⟨p.1, m⟩, fun n => y ⟨p.2, n⟩) / 8))) := by
        rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
      rw [e, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [add_assoc]
      refine add_le_add le_rfl ?_
      refine (quadratic_le T hK hθ hθ1 hδ hδ1 hsum y).trans (le_of_eq ?_)
      refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
        simp only [lam]; ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul _ (Finset.measurable_fun_prod _ fun p _ => (hf p).pow_const _)]
    have hprod : ∫⁻ y, ∏ p, f p y ^ lam p ∂ρ ≤ ENNReal.ofReal (Real.exp (Real.log K + 1)) := by
      refine (lintegral_prod_rpow_le Finset.univ (fun p _ => (hf p).aemeasurable) hlam
        fun p _ => hlam0 p).trans ?_
      calc _ ≤ ∏ p, ENNReal.ofReal (E p) ^ lam p :=
            Finset.prod_le_prod fun p _ => ENNReal.rpow_le_rpow (hint p) (hlam0 p)
        _ = ENNReal.ofReal (Real.exp (∑ p, lam p *
              (Real.log K + A * (2 + (p.1.2 : ℕ) + (p.2.2 : ℕ))))) := by
            rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
            refine Finset.prod_congr rfl fun p _ => ?_
            simp only [E]
            rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            simp only [mul_add (lam _) (Real.log K), Finset.sum_add_distrib, ← Finset.sum_mul]
            refine add_le_add (mul_le_of_le_one_left (Real.log_nonneg hK1) hlam) ?_
            rw [Fintype.sum_prod_type]
            have e : ∀ s s' : Fin k × Fin N,
                lam (s, s') * (A * (2 + (s.2 : ℕ) + (s'.2 : ℕ))) =
                8 * C₁ * A * (tau θ δ s s' * (2 + (s.2 : ℕ) + (s'.2 : ℕ))) := fun s s' => by
              simp only [lam]; ring
            simp only [e, ← Finset.mul_sum]
            have := mul_le_mul_of_nonneg_left S2 (show 0 ≤ 8 * C₁ * A by positivity)
            linarith
    refine (mul_le_mul_right hprod _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show (1 : ℝ) + (Real.log K + 1) = 2 + Real.log K by ring, Real.exp_add,
      Real.exp_log (by linarith)]

end PlanarASD.Comparison
