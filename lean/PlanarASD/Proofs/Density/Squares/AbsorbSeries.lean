module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.Cost
public import PlanarASD.Proofs.Density.Squares.Cells
import PlanarASD.Proofs.Density.Squares.Absorb
import PlanarASD.Proofs.Inverse.AssemblySources

/-! Lemma 12.7: the sum over the levels for the term of the short shells, (12.20). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.Squares

/-- The pairing of `G` with `p` from the bounds on the squares of all levels. -/
theorem absorb_series {R s α κ β1 β2 M1 M2 C1 C2 E W : ℝ} {N js : ℕ} (h2R : 0 < 2 * R)
    (hN0 : 0 < N) (hs : s = ((3 : ℝ) ^ js)⁻¹)
    (hα1 : α < 1) (hκ : 0 < κ) (hβ1 : 0 < β1) (hβ1' : β1 ≤ 1 - 2 * α)
    (hβ2 : 0 < β2) (hβ2' : β2 ≤ κ - α) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) (hE0 : 0 ≤ E) (hW0 : 0 ≤ W)
    {G p : Plane → Plane} {w e : Plane → ℝ}
    (hG : MemLp G 2 (volume.restrict (openSquare 0 (2 * R))))
    (hp : MemLp p 2 (volume.restrict (openSquare 0 (2 * R))))
    (hGn : √(∫ x in openSquare 0 (2 * R), ‖G x‖ ^ 2) ≤ C1 * √W)
    (he : IntegrableOn e (openSquare 0 (2 * R)))
    (hw : IntegrableOn (fun x => w x ^ 2) (openSquare 0 (2 * R)))
    (heE : ∫ x in openSquare 0 (2 * R), e x ≤ E)
    (hwW : ∫ x in openSquare 0 (2 * R), w x ^ 2 = W)
    (c : (i : ℕ) → SubIndex N i → Plane)
    (hcell : ∀ (i : ℕ) (b : SubIndex N i),
      (volume.real (openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i)) *
          ‖⨍ x in openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i), p x‖ ^ 2 ≤
        M1 * (((3 : ℝ) ^ (js + i)) ^ α) ^ 2 *
          ∫ x in openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i), e x) ∧
      ∫ x in openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i), ‖G x - c i b‖ ^ 2 ≤
        2 * C1 ^ 2 * (M2 * (((3 : ℝ) ^ (js + i)) ^ α / 3 ^ (js + i)) ^ 2 *
            ∫ x in openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i), e x) +
          2 * (C2 * ((3 : ℝ) ^ (js + i)) ^ (-κ)) ^ 2 *
            ∫ x in openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i), w x ^ 2) :
    |∫ x in openSquare 0 (2 * R), ⟪G x, p x⟫| ≤
      C1 * √W * (√M1 * ((3 : ℝ) ^ js) ^ α * √E) +
        3 * √2 * C1 * √M1 * √M2 * E * (s ^ (1 - 2 * α) * (1 - (3 : ℝ) ^ (-β1))⁻¹) +
        3 * √2 * C2 * √M1 * √W * √E * (s ^ (κ - α) * (1 - (3 : ℝ) ^ (-β2))⁻¹) := by
  have hs0 : 0 < s := by rw [hs]; positivity
  have h3n : ∀ i : ℕ, (0 : ℝ) < 3 ^ (js + i) := fun i => by positivity
  set T : ℕ → ℝ := fun i => ((3 : ℝ) ^ (js + i)) ^ α with hT
  set L : ℕ → ℝ := fun i => ((3 : ℝ) ^ (js + i)) ^ (-κ) with hL
  have hT0 : ∀ i, 0 < T i := fun i => Real.rpow_pos_of_pos (h3n i) _
  have hL0 : ∀ i, 0 < L i := fun i => Real.rpow_pos_of_pos (h3n i) _
  set D : ℕ → ℝ := fun i =>
    2 * C1 ^ 2 * (M2 * (T i / 3 ^ (js + i)) ^ 2 * E) + 2 * (C2 * L i) ^ 2 * W with hD
  set P : ℕ → ℝ := fun i => M1 * T i ^ 2 * E with hP
  have hsumU : ∀ (i : ℕ) (f : Plane → ℝ), IntegrableOn f (openSquare 0 (2 * R)) →
      ∫ x in openSquare 0 (2 * R), f x =
        ∑ b : SubIndex N i, ∫ x in openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i),
          f x := fun i f hf => integral_level h2R hN0 hf i
  have hDsum : ∀ i, ∑ b : SubIndex N i,
      ∫ x in openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i), ‖G x - c i b‖ ^ 2 ≤
        D i := by
    intro i
    refine (Finset.sum_le_sum fun b _ => (hcell i b).2).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← hsumU i _ he, ← hsumU i _ hw, hwW]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left heE (mul_nonneg hM2 (sq_nonneg _))) (by positivity)) le_rfl
  have hPsum : ∀ i, ∑ b : SubIndex N i,
      volume.real (openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i)) *
        ‖⨍ x in openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i), p x‖ ^ 2 ≤ P i := by
    intro i
    refine (Finset.sum_le_sum fun b _ => (hcell i b).1).trans ?_
    rw [← Finset.mul_sum, ← hsumU i _ he]
    exact mul_le_mul_of_nonneg_left heE (mul_nonneg hM1 (sq_nonneg _))
  have hD0 : Tendsto D atTop (𝓝 0) := by
    have geo : ∀ t : ℝ, t < 0 → Tendsto (fun i => ((3 : ℝ) ^ (js + i)) ^ t) atTop (𝓝 0) := by
      intro t ht
      have h1 : (3 : ℝ) ^ t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ht
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) t) h1
      refine (h2.comp (tendsto_add_atTop_nat js)).congr fun i => ?_
      rw [Function.comp_apply, add_comm i js]
      exact Real.rpow_pow_comm (by norm_num) _ _
    have u : Tendsto (fun i => T i / 3 ^ (js + i)) atTop (𝓝 0) := by
      refine (geo (α - 1) (by linarith)).congr fun i => ?_
      rw [Real.rpow_sub (h3n i), Real.rpow_one]
    have v : Tendsto L atTop (𝓝 0) := geo (-κ) (by linarith)
    have h1 := (((u.pow 2).const_mul M2).mul_const E).const_mul (2 * C1 ^ 2)
    have h2 := ((((v.const_mul C2).pow 2).const_mul 2).mul_const W)
    have h3 := h1.add h2
    simpa using h3
  have hsqP : ∀ i, √(P i) = √M1 * T i * √E := fun i => by
    rw [hP]
    simp only
    rw [Real.sqrt_mul (mul_nonneg hM1 (sq_nonneg _)), Real.sqrt_mul hM1,
      Real.sqrt_sq (hT0 i).le]
  set α1 := 3 * √2 * C1 * √M1 * √M2 * E with hα1d
  set α2 := 3 * √2 * C2 * √M1 * √W * √E with hα2d
  have hα10 : 0 ≤ α1 := by positivity
  have hα20 : 0 ≤ α2 := by positivity
  have hterm : ∀ i, √(D i) * √(P (i + 1)) ≤
      α1 * (s / 3 ^ i) ^ (1 - 2 * α) + α2 * (s / 3 ^ i) ^ (κ - α) := by
    intro i
    set t : ℝ := T i / 3 ^ (js + i) with ht
    have ht0 : 0 ≤ t := div_nonneg (hT0 i).le (h3n i).le
    have hsD : √(D i) ≤ √2 * C1 * (√M2 * t * √E) + √2 * (C2 * L i) * √W := by
      have u0 : 0 ≤ √2 * C1 * (√M2 * t * √E) := by positivity
      have v0 : 0 ≤ √2 * (C2 * L i) * √W := by
        have := (hL0 i).le
        positivity
      refine Real.sqrt_le_iff.2 ⟨add_nonneg u0 v0, ?_⟩
      have e1 : D i = (√2 * C1 * (√M2 * t * √E)) ^ 2 + (√2 * (C2 * L i) * √W) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hM2, Real.sq_sqrt hE0,
          Real.sq_sqrt hW0, hD, ht]
      rw [e1, add_sq]
      exact add_le_add (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two u0) v0)) le_rfl
    have hsP : √(P (i + 1)) ≤ 3 * (√M1 * T i * √E) := by
      have hTT : T (i + 1) ≤ 3 * T i := by
        have e1 : T (i + 1) = (3 : ℝ) ^ α * T i := by
          change ((3 : ℝ) ^ (js + i + 1)) ^ α = _
          rw [pow_succ, Real.mul_rpow (h3n i).le (by norm_num), mul_comm]
        have h1 : (3 : ℝ) ^ α ≤ 3 := by
          have := Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ)) (by norm_num) hα1.le
          rwa [Real.rpow_one] at this
        rw [e1]
        exact mul_le_mul_of_nonneg_right h1 (hT0 i).le
      rw [hsqP]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTT (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hl : s / 3 ^ i = ((3 : ℝ) ^ (js + i))⁻¹ := by
      rw [hs, pow_add, mul_inv, div_eq_mul_inv]
    have e1 : (s / 3 ^ i) ^ (1 - 2 * α) = t * T i := by
      rw [hl, ht, Real.inv_rpow (h3n i).le, ← Real.rpow_neg (h3n i).le]
      change _ = ((3 : ℝ) ^ (js + i)) ^ α / 3 ^ (js + i) * ((3 : ℝ) ^ (js + i)) ^ α
      rw [div_mul_eq_mul_div, ← Real.rpow_add (h3n i), ← Real.rpow_sub_one (h3n i).ne']
      congr 1; ring
    have e2 : (s / 3 ^ i) ^ (κ - α) = L i * T i := by
      rw [hl, Real.inv_rpow (h3n i).le, ← Real.rpow_neg (h3n i).le]
      change _ = ((3 : ℝ) ^ (js + i)) ^ (-κ) * ((3 : ℝ) ^ (js + i)) ^ α
      rw [← Real.rpow_add (h3n i)]
      congr 1; ring
    refine (mul_le_mul hsD hsP (Real.sqrt_nonneg _) (by
      have := (hL0 i).le
      positivity)).trans_eq ?_
    rw [e1, e2, hα1d, hα2d]
    ring_nf
    rw [Real.sq_sqrt hE0]
    ring
  have hsum1 := (hasSum_scales hs0.le (hβ1.trans_le hβ1')).mul_left α1
  have hsum2 := (hasSum_scales hs0.le (hβ2.trans_le hβ2')).mul_left α2
  have hsumm : Summable fun i => √(D i) * √(P (i + 1)) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      hterm (hsum1.add hsum2).summable
  have htsum : ∑' i, √(D i) * √(P (i + 1)) ≤
      α1 * (s ^ (1 - 2 * α) * (1 - (3 : ℝ) ^ (-β1))⁻¹) +
        α2 * (s ^ (κ - α) * (1 - (3 : ℝ) ^ (-β2))⁻¹) := by
    refine (hsumm.tsum_le_tsum hterm (hsum1.add hsum2).summable).trans ?_
    rw [(hsum1.add hsum2).tsum_eq]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (inv_one_sub_rpow_le hβ1 hβ1') (Real.rpow_nonneg hs0.le _)) hα10)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (inv_one_sub_rpow_le hβ2 hβ2') (Real.rpow_nonneg hs0.le _)) hα20)
  have hmain := abs_integral_le_scales (U := openSquare 0 (2 * R)) (I := SubIndex N)
    (childEquiv N)
    (fun i b => openSquare (subPoint 0 (2 * R) N i b) (subSide (2 * R) N i))
    (fun i b => InverseAsm.volume_openSquare_ne_zero _ (subSide_pos h2R hN0 i))
    (fun i b => InverseAsm.volume_openSquare_ne_top _ (subSide_pos h2R hN0 i))
    (fun i b => open_subPoint_subset h2R hN0 i b) hsumU
    (fun i b f hf => integral_children h2R hN0 i b hf) hG hp c hDsum hPsum hD0 hsumm
  have h0 : √(∫ x in openSquare 0 (2 * R), ‖G x‖ ^ 2) * √(P 0) ≤
      C1 * √W * (√M1 * ((3 : ℝ) ^ js) ^ α * √E) := by
    have e0 : T 0 = ((3 : ℝ) ^ js) ^ α := by simp only [hT, add_zero]
    rw [hsqP, e0]
    exact mul_le_mul_of_nonneg_right hGn (by positivity)
  rw [add_assoc]
  exact hmain.trans (add_le_add h0 htsum)

end PlanarASD.Squares
