module

public import PlanarASD.Statements.Background.Gauss.Shift
import PlanarASD.Proofs.Gauss.Shift.Gagliardo
import Mathlib.Algebra.Order.Chebyshev

/-! # The norm of a sum of bumps with bounded overlap

Proof of `BumpSumNorm.Stmt` (Lemma 4.4 (ii)). Proof with (4.10): at two points at most `2N` summands
contribute to the difference of the gradients, and the double integral is invariant under the
scaling of the summands. The constant is `C = 2`. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD.Shift

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- The difference of the gradients, squared and summed over the two directions. -/
private noncomputable def gradDiff (G : E₂ → ℝ) (h x : E₂) : ℝ≥0∞ :=
  ∑ i : Fin 2, ‖fderiv ℝ G (x + h) (EuclideanSpace.single i 1) -
    fderiv ℝ G x (EuclideanSpace.single i 1)‖ₑ ^ 2

private theorem measurable_gradDiff {G : E₂ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    Measurable (Function.uncurry (gradDiff G)) := by
  have hc : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have h1 : ∀ i : Fin 2, Continuous fun p : E₂ × E₂ =>
      fderiv ℝ G (p.2 + p.1) (EuclideanSpace.single i 1) -
        fderiv ℝ G p.2 (EuclideanSpace.single i 1) := fun i =>
    ((hc.comp (continuous_snd.add continuous_fst)).clm_apply continuous_const).sub
      ((hc.comp continuous_snd).clm_apply continuous_const)
  have h2 : Measurable fun p : E₂ × E₂ => ∑ i : Fin 2,
      ‖fderiv ℝ G (p.2 + p.1) (EuclideanSpace.single i 1) -
        fderiv ℝ G p.2 (EuclideanSpace.single i 1)‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun i _ => (h1 i).measurable.enorm.pow_const 2
  exact h2

private theorem measurable_gradDiff_right {G : E₂ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (h : E₂) :
    Measurable (gradDiff G h) := Measurable.of_uncurry_left (measurable_gradDiff hG)

private theorem measurable_lintegral_gradDiff {G : E₂ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    Measurable fun h => ∫⁻ x, gradDiff G h x := (measurable_gradDiff hG).lintegral_prod_right'

private theorem gagForm_eq_gradDiff (γ : ℝ) (G : E₂ → ℝ) :
    gagForm γ G = ∫⁻ h : E₂, ‖h‖ₑ ^ (-(2 + 2 * γ)) * ∫⁻ x, gradDiff G h x := rfl

/-- The double integral does not see the scaling `s ^ γ F ((· - z) / s)`. -/
private theorem gagForm_bump {γ a s : ℝ} (hs : 0 < s) (z : E₂) {F : E₂ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    gagForm γ (fun y => a * s ^ γ * F (s⁻¹ • (y - z))) =
      ENNReal.ofReal (a ^ 2) * gagForm γ F := by
  set c : ℝ := a * s ^ γ * s⁻¹ with hc
  have hd : ∀ y v, fderiv ℝ (fun y => a * s ^ γ * F (s⁻¹ • (y - z))) y v =
      c * fderiv ℝ F (s⁻¹ • (y - z)) v := by
    intro y v
    have h1 : HasFDerivAt (fun y : E₂ => s⁻¹ • (y - z))
        (s⁻¹ • ContinuousLinearMap.id ℝ E₂) y := ((hasFDerivAt_id y).sub_const z).const_smul s⁻¹
    have h2 := (((hF.differentiable (by simp) (s⁻¹ • (y - z))).hasFDerivAt).comp y h1).const_mul
      (a * s ^ γ)
    rw [show fderiv ℝ (fun y => a * s ^ γ * F (s⁻¹ • (y - z))) y = _ from h2.fderiv]
    simp [hc, mul_assoc]
  have hin : ∀ h : E₂, ∫⁻ y, gradDiff (fun y => a * s ^ γ * F (s⁻¹ • (y - z))) h y =
      ‖c‖ₑ ^ 2 * (ENNReal.ofReal (s ^ 2) * ∫⁻ x, gradDiff F (s⁻¹ • h) x) := by
    intro h
    have h1 : ∀ y, gradDiff (fun y => a * s ^ γ * F (s⁻¹ • (y - z))) h y =
        ‖c‖ₑ ^ 2 * gradDiff F (s⁻¹ • h) (s⁻¹ • (y - z)) := by
      intro y
      rw [gradDiff, gradDiff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd, hd, ← mul_sub, enorm_mul, mul_pow,
        show s⁻¹ • (y + h - z) = s⁻¹ • (y - z) + s⁻¹ • h by
          rw [← smul_add]; congr 1; abel]
    simp_rw [h1]
    have hm := measurable_gradDiff_right hF (s⁻¹ • h)
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top),
      lintegral_sub_right_eq_self (fun y => gradDiff F (s⁻¹ • h) (s⁻¹ • y)) z,
      lintegral_comp_smul_plane hm (inv_pos.2 hs), inv_pow, inv_inv]
  set Φ : E₂ → ℝ≥0∞ := fun k => ‖k‖ₑ ^ (-(2 + 2 * γ)) * ∫⁻ x, gradDiff F k x with hΦ
  have hΦm : Measurable Φ :=
    (measurable_enorm.pow_const _).mul (measurable_lintegral_gradDiff hF)
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hout : ∀ h : E₂, ‖h‖ₑ ^ (-(2 + 2 * γ)) *
      (‖c‖ₑ ^ 2 * (ENNReal.ofReal (s ^ 2) * ∫⁻ x, gradDiff F (s⁻¹ • h) x)) =
      (‖c‖ₑ ^ 2 * ENNReal.ofReal (s ^ 2) * ENNReal.ofReal s ^ (-(2 + 2 * γ))) *
        Φ (s⁻¹ • h) := by
    intro h
    have h1 : ‖h‖ₑ ^ (-(2 + 2 * γ)) =
        ENNReal.ofReal s ^ (-(2 + 2 * γ)) * ‖s⁻¹ • h‖ₑ ^ (-(2 + 2 * γ)) := by
      rw [← ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top enorm_ne_top,
        ← Real.enorm_of_nonneg hs.le, ← enorm_smul, smul_inv_smul₀ hs.ne']
    rw [h1, hΦ]
    ring
  have hc2 : ‖c‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have htot : ‖c‖ₑ ^ 2 * ENNReal.ofReal (s ^ 2) * ENNReal.ofReal s ^ (-(2 + 2 * γ)) *
      ENNReal.ofReal (s ^ 2) = ENNReal.ofReal (a ^ 2) := by
    rw [hc2, ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : s ^ γ * s ^ γ * s ^ (-(2 + 2 * γ)) * s ^ 2 = 1 := by
      rw [← Real.rpow_two, ← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
      ring_nf
      exact Real.rpow_zero s
    have h2 : s⁻¹ ^ 2 * s ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs.ne', one_pow]
    calc c ^ 2 * s ^ 2 * s ^ (-(2 + 2 * γ)) * s ^ 2
        = a ^ 2 * (s ^ γ * s ^ γ * s ^ (-(2 + 2 * γ)) * s ^ 2) * (s⁻¹ ^ 2 * s ^ 2) := by
          rw [hc]; ring
      _ = a ^ 2 := by rw [h1, h2, mul_one, mul_one]
  rw [gagForm_eq_gradDiff, gagForm_eq_gradDiff]
  simp_rw [hin, hout]
  have hΦs : Measurable fun h : E₂ => Φ (s⁻¹ • h) := hΦm.comp (measurable_const_smul s⁻¹)
  rw [lintegral_const_mul _ hΦs, lintegral_comp_smul_plane hΦm (inv_pos.2 hs), inv_pow,
    inv_inv, ← mul_assoc, htot]

/-- At two points at most `2N` summands contribute to the difference of the gradients. -/
private theorem gradDiff_sum_le {n N : ℕ} {G : Fin n → E₂ → ℝ}
    (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j))
    (hov : ∀ z, {j | z ∈ tsupport (G j)}.ncard ≤ N) (h x : E₂) :
    gradDiff (fun z => ∑ j, G j z) h x ≤ 2 * (N : ℝ≥0∞) * ∑ j, gradDiff (G j) h x := by
  classical
  have hd : ∀ z v, fderiv ℝ (fun z => ∑ j, G j z) z v = ∑ j, fderiv ℝ (G j) z v := by
    intro z v
    rw [fderiv_fun_sum fun j _ => (hG j).differentiable (by simp) z, sum_apply]
  have hcard : ∀ z, (Finset.univ.filter fun j => z ∈ tsupport (G j)).card ≤ N := by
    intro z
    refine le_trans (le_of_eq ?_) (hov z)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext j
    simp
  set J : Finset (Fin n) := (Finset.univ.filter fun j => x + h ∈ tsupport (G j)) ∪
    (Finset.univ.filter fun j => x ∈ tsupport (G j)) with hJ
  have hJN : J.card ≤ 2 * N := by
    have := Finset.card_union_le (Finset.univ.filter fun j => x + h ∈ tsupport (G j))
      (Finset.univ.filter fun j => x ∈ tsupport (G j))
    rw [hJ]
    linarith [hcard (x + h), hcard x]
  unfold gradDiff
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  set v : E₂ := EuclideanSpace.single i 1 with hv
  set t : Fin n → ℝ := fun j => fderiv ℝ (G j) (x + h) v - fderiv ℝ (G j) x v with ht
  have ht0 : ∀ j ∉ J, t j = 0 := by
    intro j hj
    simp only [hJ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hj
    simp only [ht, fderiv_of_notMem_tsupport (𝕜 := ℝ) hj.1,
      fderiv_of_notMem_tsupport (𝕜 := ℝ) hj.2, zero_apply, sub_zero]
  have h1 : fderiv ℝ (fun z => ∑ j, G j z) (x + h) v - fderiv ℝ (fun z => ∑ j, G j z) x v =
      ∑ j ∈ J, t j := by
    rw [hd, hd, ← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ht0 j hj).symm
  have h2 : (∑ j ∈ J, t j) ^ 2 ≤ (2 * N : ℝ) * ∑ j, t j ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (by exact_mod_cast hJN)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity))
  have hsq : ∀ r : ℝ, ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := fun r => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [h1, hsq]
  simp only [hsq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _,
    show (2 * (N : ℝ≥0∞)) = ENNReal.ofReal (2 * N) by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h2

private theorem gagForm_sum_le (γ : ℝ) {n N : ℕ} {G : Fin n → E₂ → ℝ}
    (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j))
    (hov : ∀ z, {j | z ∈ tsupport (G j)}.ncard ≤ N) :
    gagForm γ (fun z => ∑ j, G j z) ≤ 2 * (N : ℝ≥0∞) * ∑ j, gagForm γ (G j) := by
  set w : E₂ → ℝ≥0∞ := fun h => ‖h‖ₑ ^ (-(2 + 2 * γ)) with hw
  have hm : ∀ j, Measurable fun h => w h * ∫⁻ x, gradDiff (G j) h x := fun j =>
    (measurable_enorm.pow_const _).mul (measurable_lintegral_gradDiff (hG j))
  have h2N : (2 * (N : ℝ≥0∞)) ≠ ∞ := ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top N)
  simp_rw [gagForm_eq_gradDiff]
  rw [← lintegral_finsetSum _ fun j _ => hm j, ← lintegral_const_mul' _ _ h2N]
  refine lintegral_mono fun h => ?_
  have h1 : ∫⁻ x, gradDiff (fun z => ∑ j, G j z) h x ≤
      2 * (N : ℝ≥0∞) * ∑ j, ∫⁻ x, gradDiff (G j) h x := by
    rw [← lintegral_finsetSum _ fun j _ => measurable_gradDiff_right (hG j) h,
      ← lintegral_const_mul' _ _ h2N]
    exact lintegral_mono fun x => gradDiff_sum_le hG hov h x
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  ring

/-- The norm of `Ḣ^{1+γ}` is at most the norm of `H²`. -/
private theorem homSobolevSq_le_two {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (F : E₂ → ℝ) :
    homSobolevSq (1 + γ) F ≤ sobolevSq 2 F := by
  refine lintegral_mono fun ξ => mul_le_mul_left ?_ _
  have h0 : 0 ≤ 2 * (1 + γ) := by linarith [hγ.1]
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  calc (‖ξ‖ ^ 2) ^ (1 + γ) ≤ (1 + ‖ξ‖ ^ 2) ^ (1 + γ) :=
        Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by linarith [hγ.1])
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) (by linarith [hγ.2])

end PlanarASD.Shift

namespace PlanarASD

open Shift

/-- Lemma 4.4 (ii), with the constant `2`. -/
theorem BumpSumNorm.proof : BumpSumNorm.Stmt := by
  intro b hb
  refine ⟨2, fun γ hγ n N a s x F hs hF hFc hF2 hov => ?_⟩
  have hγ0 : 0 < γ := lt_of_lt_of_le hb hγ.1
  have hγ1 : γ < 1 := by linarith [hγ.2]
  set G : Fin n → Plane → ℝ := fun j z => a j * s j ^ γ * F j ((s j)⁻¹ • (z - x j)) with hGdef
  have hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j) := fun j =>
    contDiff_const.mul ((hF j).comp ((contDiff_id.sub contDiff_const).const_smul (s j)⁻¹))
  have hcont : ∀ j, Continuous fun z : Plane => (s j)⁻¹ • (z - x j) := fun j => by fun_prop
  have hGc : ∀ j, HasCompactSupport (G j) := fun j => by
    set e : Plane ≃ₜ Plane := (Homeomorph.addRight (-x j)).trans
      (Homeomorph.smulOfNeZero (s j)⁻¹ (inv_ne_zero (hs j).ne')) with he
    have h1 : G j = (fun _ => a j * s j ^ γ) * (F j ∘ e) := by
      funext z
      simp [hGdef, he, sub_eq_add_neg]
    rw [h1]
    exact ((hFc j).comp_homeomorph e).mul_left
  have hsub : ∀ j z, z ∈ tsupport (G j) → (s j)⁻¹ • (z - x j) ∈ tsupport (F j) := by
    intro j z hz
    refine closure_minimal (t := (fun z => (s j)⁻¹ • (z - x j)) ⁻¹' tsupport (F j))
      (fun w hw => ?_) ((isClosed_tsupport _).preimage (hcont j)) hz
    exact subset_tsupport _ (right_ne_zero_of_mul hw)
  have hovG : ∀ z, {j | z ∈ tsupport (G j)}.ncard ≤ N := fun z =>
    (Set.ncard_le_ncard (fun j hj => hsub j z hj) (Set.toFinite _)).trans (hov z)
  have hsum : ContDiff ℝ (⊤ : ℕ∞) fun z => ∑ j, G j z := ContDiff.sum fun j _ => hG j
  have hsumc : HasCompactSupport fun z => ∑ j, G j z :=
    HasCompactSupport.intro (isCompact_iUnion fun j => (hGc j).isCompact) fun z hz =>
      Finset.sum_eq_zero fun j _ =>
        image_eq_zero_of_notMem_tsupport fun h => hz (mem_iUnion.2 ⟨j, h⟩)
  set K : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi) ^ 2) * gagConst γ with hK
  have hK0 : K ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' (gagConst_ne_zero γ)
  have hKt : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gagConst_ne_top ⟨hγ0, hγ1⟩)
  have hj : ∀ j, gagForm γ (G j) ≤ K * ENNReal.ofReal (a j ^ 2) := by
    intro j
    rw [hGdef, gagForm_bump (hs j) (x j) (hF j), gagForm_eq hγ0 (hF j) (hFc j), mul_comm]
    refine mul_le_mul_left ?_ _
    refine (mul_le_mul_right ((homSobolevSq_le_two ⟨hγ0.le, hγ1.le⟩ (F j)).trans (hF2 j)) _).trans
      (le_of_eq (mul_one _))
  have hmain : K * homSobolevSq (1 + γ) (fun z => ∑ j, G j z) ≤
      K * (2 * N * ∑ j, ENNReal.ofReal (a j ^ 2)) := by
    rw [← gagForm_eq hγ0 hsum hsumc]
    refine (gagForm_sum_le γ hG hovG).trans ?_
    refine (mul_le_mul_right (Finset.sum_le_sum fun j _ => hj j) _).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    ring
  exact (ENNReal.mul_le_mul_iff_right hK0 hKt).1 hmain

end PlanarASD
