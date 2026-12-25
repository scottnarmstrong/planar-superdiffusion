module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Proofs.Gauss.Kernels.Shell
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # The variance of the increments

Proof of `KernelIncrement.Stmt` ((4.6), proof of Lemma 4.2, and
(4.7)). The sum over the shells is compared with a geometric series on both sides
of the shell `3 ^ N ≈ |x - y|`, with the ratio `3 ^ (-2 b)`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Kernels

variable {μ : Measure ℝ}

/-- An integral over the noise whose shells decay geometrically away from the shell `N`. -/
theorem exists_noise_bound [IsFiniteMeasure μ] (hμ : IsScaleMeasure μ) {b : ℝ} (hb : 0 < b) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (F : NoisePoint → ℝ≥0∞), Measurable F → ∀ (N : ℤ) (K : ℝ), 0 ≤ K →
      (∀ n : ℤ, ∀ u ∈ Icc (1 / 3 : ℝ) 1, ∫⁻ y, F (n, u, y) ≤
        ENNReal.ofReal (K * (3 : ℝ) ^ (-(2 * b * |(n : ℝ) - N|)))) →
      ∫⁻ p, F p ∂noiseMeasure μ ≤ ENNReal.ofReal (Q * K) := by
  set r : ℝ := (3 : ℝ) ^ (-(2 * b)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs : Summable fun m : ℤ => (3 : ℝ) ^ (-(2 * b * |(m : ℝ)|)) := by
    have h := summable_geometric_of_lt_one hr0.le hr1
    have e : ∀ m : ℕ, (3 : ℝ) ^ (-(2 * b * |((m : ℤ) : ℝ)|)) = r ^ m := fun m => by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      simp
    refine Summable.of_nat_of_neg (h.congr fun m => (e m).symm) (h.congr fun m => ?_)
    rw [← e m]
    simp
  set S := ∑' m : ℤ, (3 : ℝ) ^ (-(2 * b * |(m : ℝ)|)) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun m => by positivity
  refine ⟨(μ univ).toReal * S, by positivity, fun F hF N K hK h => ?_⟩
  refine (lintegral_noise_le hμ hF h).trans (le_of_eq ?_)
  have e : ∑' n : ℤ, ENNReal.ofReal (K * (3 : ℝ) ^ (-(2 * b * |(n : ℝ) - N|))) =
      ENNReal.ofReal (K * S) := by
    rw [hS, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
      (hs.mul_left K), ← (Equiv.addRight N).tsum_eq]
    exact tsum_congr fun n => by simp
  rw [e, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm S K]

/-- (4.7) for the integrals, uniformly in `γ`. -/
theorem exists_increment_bound [IsFiniteMeasure μ] {φ : Plane → ℝ} (hφ : IsKernel φ)
    (hμ : IsScaleMeasure μ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ ∈ Icc b (1 - b), ∀ x y : Plane,
      ∫⁻ p, ENNReal.ofReal ((shellKernel γ φ x p - shellKernel γ φ y p) ^ 2) ∂noiseMeasure μ ≤
        ENNReal.ofReal (C * ‖x - y‖ ^ (2 * γ)) := by
  obtain ⟨Q, hQ, hsum⟩ := exists_noise_bound hμ hb
  obtain ⟨A, hA, hshell⟩ := exists_shell_bound hφ.contDiff hφ.hasCompactSupport 1
  refine ⟨Q * (9 * A), by positivity, fun γ hγ x y => ?_⟩
  have hγ0 : 0 < γ := hb.trans_le hγ.1
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  -- `|x - y| = 3 ^ t`, and `N` is the integer part of `t`
  set t : ℝ := Real.logb 3 ‖x - y‖ with ht
  have hrt : ‖x - y‖ = (3 : ℝ) ^ t := (Real.rpow_logb (by norm_num) (by norm_num) hr).symm
  set N : ℤ := ⌊t⌋ with hN
  have hN1 : (N : ℝ) ≤ t := Int.floor_le t
  have hN2 : t < N + 1 := Int.lt_floor_add_one t
  rw [mul_assoc]
  refine hsum _ ?_ N _ (by positivity) fun n u hu => ?_
  · have h1 := measurable_bumpKernel γ hφ.contDiff.continuous x
    have h2 := measurable_bumpKernel γ hφ.contDiff.continuous y
    simp only [shellKernel_eq]
    fun_prop
  refine ((hshell γ (abs_le.2 ⟨by linarith, by linarith [hγ.2]⟩) n u hu x y).2.1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have e2 : (3 : ℝ) ^ (-(2 * n)) * ‖x - y‖ ^ 2 = (3 : ℝ) ^ (2 * t - 2 * n) := by
    rw [hrt, ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have e3 : ‖x - y‖ ^ (2 * γ) = (3 : ℝ) ^ (2 * γ * t) := by
    rw [hrt, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [e2, e3]
  have key : (3 : ℝ) ^ (2 * γ * n) * min 1 ((3 : ℝ) ^ (2 * t - 2 * n)) ≤
      (3 : ℝ) ^ (2 : ℝ) * ((3 : ℝ) ^ (2 * γ * t) * (3 : ℝ) ^ (-(2 * b * |(n : ℝ) - N|))) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    rcases le_or_gt n N with h | h
    · have h' : (n : ℝ) ≤ N := by exact_mod_cast h
      refine (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      rw [abs_of_nonpos (by linarith)]
      nlinarith [mul_nonneg hγ0.le (sub_nonneg.2 hN1),
        mul_nonneg (sub_nonneg.2 hγ.1) (sub_nonneg.2 h')]
    · have h' : (N : ℝ) + 1 ≤ n := by exact_mod_cast h
      calc _ ≤ (3 : ℝ) ^ (2 * γ * n) * (3 : ℝ) ^ (2 * t - 2 * n) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (3 : ℝ) ^ (2 * γ * n + (2 * t - 2 * n)) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ _ := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            rw [abs_of_nonneg (by linarith)]
            have h1 : 0 ≤ 1 - γ := by linarith [hγ.2]
            nlinarith [mul_nonneg h1 (sub_nonneg.2 hN2.le),
              mul_nonneg (show 0 ≤ 1 - γ - b by linarith [hγ.2]) (sub_nonneg.2 h'), hγ.1]
  have h9 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
  rw [h9] at key
  calc _ = A * ((3 : ℝ) ^ (2 * γ * n) * min 1 ((3 : ℝ) ^ (2 * t - 2 * n))) := by ring
    _ ≤ A * (9 * ((3 : ℝ) ^ (2 * γ * t) * (3 : ℝ) ^ (-(2 * b * |(n : ℝ) - N|)))) :=
        mul_le_mul_of_nonneg_left key hA
    _ = _ := by ring

/-- The sum of the shells `l ≤ 3 ^ n` without a centre is square integrable. -/
theorem exists_low_bound [IsFiniteMeasure μ] {φ : Plane → ℝ} (hφ : IsKernel φ)
    (hμ : IsScaleMeasure μ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ ∈ Icc b (1 - b), ∀ (n : ℤ) (x : Plane),
      ∫⁻ p, ENNReal.ofReal (partKernel (shells (Iic n)) (shellKernel γ φ) x p ^ 2)
        ∂noiseMeasure μ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (2 * γ * n)) := by
  obtain ⟨Q, hQ, hsum⟩ := exists_noise_bound hμ hb
  obtain ⟨A, hA, hshell⟩ := exists_shell_bound hφ.contDiff hφ.hasCompactSupport 1
  refine ⟨Q * A, by positivity, fun γ hγ n x => ?_⟩
  have hγ0 : 0 < γ := hb.trans_le hγ.1
  rw [mul_assoc]
  refine hsum _ ?_ n _ (by positivity) fun m u hu => ?_
  · exact (((measurable_bumpKernel γ hφ.contDiff.continuous x).indicator
      (measurable_fst (MeasurableSet.of_discrete (s := Iic n)))).pow_const 2).ennreal_ofReal
  by_cases hm : m ≤ n
  · have e : ∀ y, partKernel (shells (Iic n)) (shellKernel γ φ) x (m, u, y) =
        bumpKernel γ φ x (m, u, y) := fun y => indicator_of_mem (s := shells (Iic n)) hm _
    simp only [e]
    refine ((hshell γ (abs_le.2 ⟨by linarith, by linarith [hγ.2]⟩) m u hu x x).1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc A, ← Real.rpow_add (by norm_num)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hA
    have h' : (m : ℝ) ≤ n := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hγ.1) (sub_nonneg.2 h')]
  · have e : ∀ y, partKernel (shells (Iic n)) (shellKernel γ φ) x (m, u, y) = 0 :=
      fun y => indicator_of_notMem (s := shells (Iic n)) hm _
    simp [e]

end PlanarASD.Kernels

namespace PlanarASD

open Kernels

/-- (4.6) and (4.7): the variance of the increments. -/
theorem KernelIncrement.proof : KernelIncrement.Stmt := by
  intro φ μ _ hφ hμ b hb
  obtain ⟨C, hC, hinc⟩ := exists_increment_bound hφ hμ hb
  obtain ⟨Q, hQ, hsum⟩ := exists_noise_bound hμ hb
  obtain ⟨A, hA, hshell⟩ := exists_shell_bound hφ.contDiff hφ.hasCompactSupport 1
  have hm : ∀ γ x, Measurable (shellKernel γ φ x) := fun γ x =>
    measurable_bumpKernel γ hφ.contDiff.continuous x
  refine ⟨max C (Q * A), fun γ hγ x y => ⟨fun n => ?_, ?_⟩⟩
  · have hρ : |γ| ≤ 1 := abs_le.2 ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
    have hpm : ∀ x, Measurable (partKernel (shells {n}) (shellKernel γ φ) x) := fun x =>
      (hm γ x).indicator (measurable_fst (MeasurableSet.of_discrete (s := {n})))
    have hin : ∀ x u y, partKernel (shells {n}) (shellKernel γ φ) x (n, u, y) =
        bumpKernel γ φ x (n, u, y) := fun x u y =>
      indicator_of_mem (s := shells {n}) (rfl : n = n) _
    have hout : ∀ m, m ≠ n → ∀ x u y,
        partKernel (shells {n}) (shellKernel γ φ) x (m, u, y) = 0 := fun m h x u y =>
      indicator_of_notMem (s := shells {n}) h _
    have a1 := memLp_and_integral_le (m := noiseMeasure μ) (hpm x)
      (B := Q * (A * (3 : ℝ) ^ (2 * γ * n))) (by positivity)
      (hsum _ ((hpm x).pow_const 2).ennreal_ofReal n _ (by positivity) fun m u hu => by
        rcases eq_or_ne m n with rfl | h
        · simp only [hin]
          refine (hshell γ hρ m u hu x x).1.trans (le_of_eq ?_)
          simp
        · simp [hout m h])
    have hmin : (0 : ℝ) ≤ min 1 ((3 : ℝ) ^ (-(2 * n)) * ‖x - y‖ ^ 2) := by
      have : (0 : ℝ) < 3 ^ (-(2 * n)) := zpow_pos (by norm_num) _
      exact le_min zero_le_one (by positivity)
    have a2 := memLp_and_integral_le (m := noiseMeasure μ) ((hpm x).sub (hpm y))
      (B := Q * (A * (3 : ℝ) ^ (2 * γ * n) * min 1 ((3 : ℝ) ^ (-(2 * n)) * ‖x - y‖ ^ 2)))
      (by positivity)
      (hsum _ (((hpm x).sub (hpm y)).pow_const 2).ennreal_ofReal n _ (by positivity)
        fun m u hu => by
          rcases eq_or_ne m n with rfl | h
          · simp only [Pi.sub_apply, hin]
            refine (hshell γ hρ m u hu x y).2.1.trans (le_of_eq ?_)
            simp
          · simp [hout m h])
    refine ⟨a1.1, a1.2.trans ?_, a2.2.trans ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hmin
  · have a1 := memLp_and_integral_le (m := noiseMeasure μ) ((hm γ x).sub (hm γ 0)) (by positivity)
      (hinc γ hγ x 0)
    have a2 := memLp_and_integral_le (m := noiseMeasure μ) ((hm γ x).sub (hm γ y)) (by positivity)
      (hinc γ hγ x y)
    refine ⟨a1.1, ?_⟩
    have e : ∀ p, streamKernel γ φ x p - streamKernel γ φ y p =
        (shellKernel γ φ x - shellKernel γ φ y) p := fun p => by
      simp [streamKernel]
    simp only [e]
    exact a2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end PlanarASD
