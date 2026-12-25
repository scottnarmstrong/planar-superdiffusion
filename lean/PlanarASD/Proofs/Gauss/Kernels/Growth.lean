module

public import PlanarASD.Statements.Background.Gauss.Field
import PlanarASD.Proofs.Gauss.Kernels.FieldMoment
import PlanarASD.Proofs.Gauss.Kernels.Increment
import PlanarASD.Proofs.Gauss.Kernels.PartField
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The growth of the stream function

Proof of `StreamGrowth.Stmt` (Lemma 4.2).
The Hölder seminorm on the disk of radius `3 ^ n` is of order `3 ^ (γ n)` with a Gaussian tail;
the supremum over `n` of the normalised seminorms times `3 ^ (-ε n)` has all moments. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

namespace Kernels

/-- The weighted supremum of variables with a uniform exponential moment has all moments. -/
theorem iSup_moment_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ → Ω → ℝ} (hN : ∀ n, Measurable (N n)) (hN0 : ∀ n ω, 0 ≤ N n ω) {c K r : ℝ} (hc : 0 < c)
    (hr0 : 0 < r) (hr1 : r < 1)
    (h : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * N n ω ^ 2)) ∂P ≤ ENNReal.ofReal K) (p : ℕ) :
    ∫⁻ ω, (⨆ n, ENNReal.ofReal (r ^ n * N n ω)) ^ p ∂P < ∞ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  set M : ℝ := 1 + p.factorial / c ^ p with hM
  have hM0 : 0 ≤ M := by positivity
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (r ^ n * M) * ENNReal.ofReal (Real.exp (c * N n ω ^ 2))
  have hF : ∀ n, Measurable (F n) := fun n => by have := hN n; fun_prop
  have hle : ∀ ω, (⨆ n, ENNReal.ofReal (r ^ n * N n ω)) ^ p ≤ ∑' n, F n ω := fun ω => by
    rw [ENNReal.iSup_pow_of_ne_zero hp.ne']
    refine iSup_le fun n => le_trans ?_ (ENNReal.le_tsum n)
    have h0 := hN0 n ω
    simp only [F]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (r ^ n) ^ p ≤ r ^ n :=
      pow_le_of_le_one (by positivity) (pow_le_one₀ hr0.le hr1.le) hp.ne'
    rw [mul_pow, mul_assoc]
    exact mul_le_mul h1 (pow_le_exp_sq hc p _) (by positivity) (by positivity)
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_tsum fun n => (hF n).aemeasurable]
  have h2 : ∀ n, ∫⁻ ω, F n ω ∂P ≤ ENNReal.ofReal (r ^ n * M) * ENNReal.ofReal K := fun n => by
    rw [lintegral_const_mul _ (by have := hN n; fun_prop)]
    exact mul_le_mul_right (h n) _
  refine (ENNReal.tsum_le_tsum h2).trans_lt ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    ((summable_geometric_of_lt_one hr0.le hr1).mul_right M)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end Kernels

open Kernels

/-- Lemma 4.2: `|ψ x| ≤ A (1 + |x|) ^ (γ + ε)`, and `A` has all moments. -/
theorem StreamGrowth.proof : StreamGrowth.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ ε hε
  obtain ⟨W, hW, hψ⟩ := hψ
  have hγ0 := hγ.1
  obtain ⟨C, hC, hinc⟩ := exists_increment_bound hφ hμ (lt_min hγ.1 (sub_pos.2 hγ.2))
  have hγb : γ ∈ Icc (min γ (1 - γ)) (1 - min γ (1 - γ)) :=
    ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨c, K, hc, hK, hold⟩ := exists_field_holder (half_pos hγ0)
  set a := 1 + C with ha
  have ha0 : 0 < a := by linarith
  have haC : C ≤ a ^ 2 := by nlinarith
  have hn : ∀ n : ℕ, _ := fun n => hold (γ / 2) γ le_rfl (by linarith) hγ.2.le hW hψ 0 (3 ^ n)
    (a * ((3 : ℝ) ^ n) ^ γ) (by positivity) fun x y => by
      refine Or.inl ?_
      simp only [zero_add, streamKernel_sub]
      refine (hinc γ hγb _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      have h3 : (0 : ℝ) < 3 ^ n := by positivity
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg h3.le,
        Real.mul_rpow h3.le (norm_nonneg _), mul_pow, ← Real.rpow_mul_natCast h3.le,
        mul_comm γ, mul_assoc]
      push_cast
      gcongr
  choose N hN hN0 hNb hNe using hn
  set r := (3 : ℝ) ^ (-ε) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let H : Ω → ℝ≥0∞ := fun ω => ⨆ n, ENNReal.ofReal (r ^ n * N n ω)
  have hH : Measurable H := Measurable.iSup fun n => by have := hN n; fun_prop
  have hmom := iSup_moment_lt_top hN hN0 hc hr0 hr1 hNe
  set B := a * (3 : ℝ) ^ (γ + ε) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨fun ω => B * (H ω).toReal, by fun_prop, fun p => ?_, ?_⟩
  · have hle : ∀ ω, ‖B * (H ω).toReal‖ₑ ^ p ≤ ENNReal.ofReal B ^ p * H ω ^ p := fun ω => by
      rw [← mul_pow, enorm_mul, Real.enorm_of_nonneg hB0.le,
        Real.enorm_of_nonneg ENNReal.toReal_nonneg]
      gcongr
      exact ENNReal.ofReal_toReal_le
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_const_mul _ (hH.pow_const p)]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (hmom p)
  · have hfin : ∀ᵐ ω ∂P, H ω < ∞ := by
      have := hmom 1
      simp only [pow_one] at this
      exact ae_lt_top hH this.ne
    have hz : ∀ᵐ ω ∂P, ψ ω 0 = 0 := by
      have h := (NoiseInt.of_field hψ 0).lintegral_sq hW
      have h0 : ∀ p, streamKernel γ φ 0 p = 0 := fun p => by simp [streamKernel]
      simp only [h0] at h
      have hm : Measurable fun ω => ψ ω 0 :=
        (continuous_eval_const (0 : Plane)).measurable.comp hψ.measurable
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero,
        lintegral_zero] at h
      filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 h] with ω hω
      have h2 : ψ ω 0 ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    filter_upwards [hfin, hz, ae_all_iff.2 hNb] with ω h1 h2 h3 x
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 + ‖x‖) (y := (3 : ℝ))
      (by linarith [norm_nonneg x]) (by norm_num)
    set s : ℝ := 3 ^ (n + 1) with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 3 * (1 + ‖x‖) := by rw [hs, pow_succ]; linarith
    have hx1 : ‖s⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_le_one₀ hs0]
      linarith
    have h4 := h3 (n + 1) (s⁻¹ • x) 0 hx1 (by simp)
    rw [← hs, smul_inv_smul₀ hs0.ne', smul_zero, add_zero, zero_add, h2, sub_zero, sub_zero] at h4
    have hN' := hN0 (n + 1) ω
    have h5 : r ^ (n + 1) * N (n + 1) ω ≤ (H ω).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal h1.ne).1
        (le_iSup (fun n => ENNReal.ofReal (r ^ n * N n ω)) (n + 1))
    have h6 : s ^ ε * r ^ (n + 1) = 1 := by
      rw [hs, hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      rw [show ((n + 1 : ℕ) : ℝ) * ε + -ε * ((n + 1 : ℕ) : ℝ) = 0 by ring, Real.rpow_zero]
    have h7 : N (n + 1) ω ≤ s ^ ε * (H ω).toReal := by
      calc N (n + 1) ω = s ^ ε * (r ^ (n + 1) * N (n + 1) ω) := by rw [← mul_assoc, h6, one_mul]
        _ ≤ _ := by gcongr
    calc |ψ ω x| ≤ a * s ^ γ * N (n + 1) ω * ‖s⁻¹ • x‖ ^ (γ / 2) := h4
      _ ≤ a * s ^ γ * N (n + 1) ω * 1 := by
          gcongr
          exact Real.rpow_le_one (norm_nonneg _) hx1 (by positivity)
      _ ≤ a * s ^ γ * (s ^ ε * (H ω).toReal) := by rw [mul_one]; gcongr
      _ = a * s ^ (γ + ε) * (H ω).toReal := by rw [Real.rpow_add hs0]; ring
      _ ≤ a * (3 * (1 + ‖x‖)) ^ (γ + ε) * (H ω).toReal := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), hB]; ring

end PlanarASD
