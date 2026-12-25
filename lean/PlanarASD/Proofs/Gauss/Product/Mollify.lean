module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PlanarASD.Proofs.Gauss.Product.Average
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PlanarASD.Proofs.Gauss.Product.Approx

/-! # Smoothing of a bounded function that is Lipschitz almost everywhere

A step in the proof of Lemma 4.8. The hypothesis is the one of the remark in that proof: for each
`y` the bound holds for almost every `z`. The convolution with a smooth density satisfies the bound
everywhere, with the same constant. -/

public section

open MeasureTheory Filter Topology

namespace PlanarASD.GaussProduct

/-- If the increments of a smooth function are bounded by `σ |v|`, then so is the gradient. -/
theorem Smooth.gradient_le {κ : Type*} {S : Finset κ} {K σ : ℝ} {f : (κ → ℝ) → ℝ}
    {a : κ → (κ → ℝ) → ℝ} (h : Smooth S K f a)
    (hl : ∀ x v, |f (x + v) - f x| ≤ σ * √(∑ k ∈ S, v k ^ 2)) (x b : κ → ℝ) :
    |∑ k ∈ S, a k x * b k| ≤ σ * √(∑ k ∈ S, b k ^ 2) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set Q := K * (∑ k ∈ S, |b k|) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg h.nonneg (sq_nonneg _)
  set t := ε / (Q + 1) with ht
  have ht0 : 0 < t := by positivity
  have h1 := h.taylor x (t • b)
  have h2 := hl x (t • b)
  have e1 : ∑ k ∈ S, a k x * (t • b) k = t * ∑ k ∈ S, a k x * b k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e2 : ∑ k ∈ S, |(t • b) k| = t * ∑ k ∈ S, |b k| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht0]
  have e3 : √(∑ k ∈ S, (t • b) k ^ 2) = t * √(∑ k ∈ S, b k ^ 2) := by
    have : ∑ k ∈ S, (t • b) k ^ 2 = t ^ 2 * ∑ k ∈ S, b k ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
  rw [e1, e2] at h1
  rw [e3] at h2
  have h3 : t * |∑ k ∈ S, a k x * b k| ≤ t * (σ * √(∑ k ∈ S, b k ^ 2) + t * Q) := by
    rw [← abs_of_pos ht0, ← abs_mul, abs_of_pos ht0]
    have := abs_sub_abs_le_abs_sub (t * ∑ k ∈ S, a k x * b k) (f (x + t • b) - f x)
    rw [abs_sub_comm] at h1
    have e : t * (σ * √(∑ k ∈ S, b k ^ 2) + t * Q) =
      σ * (t * √(∑ k ∈ S, b k ^ 2)) + K * (t * ∑ k ∈ S, |b k|) ^ 2 := by rw [hQ]; ring
    rw [e]; linarith
  have h4 := le_of_mul_le_mul_left h3 ht0
  have h5 : t * Q ≤ ε := by
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {B σ : ℝ}

private theorem conv_smooth (hG : Measurable G) (hB : ∀ z, |G z| ≤ B) {ψ : (Fin n → ℝ) → ℝ}
    (hd : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∃ (K : ℝ) (a : Fin n → (Fin n → ℝ) → ℝ),
      Smooth Finset.univ K (fun x => ∫ y, ψ (x - y) * G y) a := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨C, hC⟩ := lipschitz_fderiv hd hc
  let D : Fin n → (Fin n → ℝ) → ℝ := fun i x => fderiv ℝ ψ x (Pi.single i 1)
  have cD : ∀ i, Continuous (D i) := fun i =>
    (hd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have sD : ∀ i, HasCompactSupport (D i) := fun i => hc.fderiv_apply ℝ _
  have eD : ∀ x v, fderiv ℝ ψ x v = ∑ i, D i x * v i := fun x v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (v i) : Fin n → ℝ) = v i • Pi.single i 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have gen : ∀ θ : (Fin n → ℝ) → ℝ, Continuous θ → HasCompactSupport θ →
      Measurable (fun x => ∫ y, θ (x - y) * G y) ∧
      (∀ x, Integrable (fun y => θ (x - y) * G y)) ∧
      ∀ x, |∫ y, θ (x - y) * G y| ≤ B * ∫ y, |θ y| := by
    intro θ h1 h2
    have i1 : Integrable θ := h1.integrable_of_hasCompactSupport h2
    have i2 : ∀ x, Integrable fun y => θ (x - y) := fun x => i1.comp_sub_left x
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · have : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => θ (p.1 - p.2) * G p.2 :=
        (h1.measurable.comp (measurable_fst.sub measurable_snd)).mul (hG.comp measurable_snd)
      exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    · exact (i2 x).mul_bdd (c := B) hG.aestronglyMeasurable (ae_of_all _ fun y => hB y)
    · rw [← Real.norm_eq_abs, ← integral_sub_left_eq_self (fun y => |θ y|) volume x,
        ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((i2 x).abs.const_mul B) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB y) (abs_nonneg _)
  obtain ⟨m0, i0, b0⟩ := gen ψ hd.continuous hc
  have g1 := fun i => gen (D i) (cD i) (sD i)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Fin n → ℝ)
  set A : ℝ := B * ∫ y, |ψ y| with hA
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (b0 0)
  set A' : ℝ := ∑ i, B * ∫ y, |D i y| with hA'
  have hAi : ∀ i, B * ∫ y, |D i y| ≤ A' := fun i =>
    Finset.single_le_sum (f := fun i => B * ∫ y, |D i y|)
      (fun j _ => (abs_nonneg _).trans ((g1 j).2.2 0)) (Finset.mem_univ i)
  have hA0' : 0 ≤ A' := Finset.sum_nonneg fun j _ => (abs_nonneg _).trans ((g1 j).2.2 0)
  set V : ℝ := volume.real (Metric.closedBall (0 : Fin n → ℝ) (R + 1)) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hC0 : (0 : ℝ) ≤ C := C.2
  have hCBV : 0 ≤ C * B * V := by positivity
  refine ⟨2 * A + A' + C * B * V, fun i x => ∫ y, D i (x - y) * G y,
    ⟨m0, fun x => (b0 x).trans (by linarith), fun i => (g1 i).1,
    fun i x => ((g1 i).2.2 x).trans (by linarith [hAi i]), fun x v => ?_⟩⟩
  set N := ∑ i, |v i| with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hvN : ‖v‖ ≤ N := (pi_norm_le_iff_of_nonneg hN0).2 fun i =>
    Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rcases le_or_gt ‖v‖ 1 with h1 | h1
  · have i3 : ∀ i ∈ Finset.univ, Integrable fun y => D i (x - y) * G y * v i := fun i _ =>
      ((g1 i).2.1 x).mul_const _
    have i4 : Integrable fun y => ψ (x + v - y) * G y - ψ (x - y) * G y := (i0 (x + v)).sub (i0 x)
    have e : (∫ y, ψ (x + v - y) * G y) - (∫ y, ψ (x - y) * G y) -
        ∑ i, (∫ y, D i (x - y) * G y) * v i = ∫ y, (ψ (x + v - y) * G y - ψ (x - y) * G y -
          ∑ i, D i (x - y) * G y * v i) := by
      rw [integral_sub i4 (integrable_finsetSum _ i3), integral_sub (i0 _) (i0 _),
        integral_finsetSum _ i3]
      simp only [integral_mul_const]
    rw [e, ← Real.norm_eq_abs]
    have i5 : Integrable ((Metric.closedBall x (R + 1)).indicator
        fun _ => (C : ℝ) * B * ‖v‖ ^ 2) :=
      (integrableOn_const (isCompact_closedBall x (R + 1)).measure_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    refine (norm_integral_le_of_norm_le i5 (ae_of_all _ fun y => ?_)).trans ?_
    · have e2 : ψ (x + v - y) * G y - ψ (x - y) * G y - ∑ i, D i (x - y) * G y * v i =
          (ψ (x - y + v) - ψ (x - y) - fderiv ℝ ψ (x - y) v) * G y := by
        rw [eD, sub_mul, sub_mul, Finset.sum_mul, show x + v - y = x - y + v by abel]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e2, Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ Metric.closedBall x (R + 1)
      · rw [Set.indicator_of_mem hy, mul_right_comm]
        exact mul_le_mul (taylor_of_lipschitz (hd.differentiable (by norm_num)) hC _ _) (hB y)
          (abs_nonneg _) (by positivity)
      · rw [Set.indicator_of_notMem hy]
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
        have out : ∀ z, R < ‖z‖ → z ∉ tsupport ψ := fun z hz h => by
          have := hR h
          rw [Metric.mem_closedBall, dist_zero_right] at this
          linarith
        have z1 : ψ (x - y) = 0 := image_eq_zero_of_notMem_tsupport (out _ (by linarith))
        have z2 : ψ (x - y + v) = 0 := image_eq_zero_of_notMem_tsupport (out _ (by
          have := norm_sub_le (x - y + v) v
          rw [add_sub_cancel_right] at this
          linarith))
        have z3 : fderiv ℝ ψ (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          out _ (by linarith) (tsupport_fderiv_subset ℝ h)
        simp [z1, z2, z3]
    · have eV : volume.real (Metric.closedBall x (R + 1)) = V := by
        rw [hV, measureReal_def, measureReal_def, Measure.addHaar_closedBall_center]
      rw [integral_indicator_const _ measurableSet_closedBall, eV, smul_eq_mul]
      have h2 : ‖v‖ ^ 2 ≤ N ^ 2 := by gcongr
      calc V * (C * B * ‖v‖ ^ 2) = C * B * V * ‖v‖ ^ 2 := by ring
        _ ≤ (2 * A + A' + C * B * V) * N ^ 2 := by gcongr; linarith
  · have hN1 : 1 ≤ N := h1.le.trans hvN
    have t1 : |∑ i, (∫ y, D i (x - y) * G y) * v i| ≤ A' * N := by
      rw [hN, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (((g1 i).2.2 x).trans (hAi i)) (abs_nonneg _)
    have t2 := abs_sub ((∫ y, ψ (x + v - y) * G y) - ∫ y, ψ (x - y) * G y)
      (∑ i, (∫ y, D i (x - y) * G y) * v i)
    have t3 := abs_sub (∫ y, ψ (x + v - y) * G y) (∫ y, ψ (x - y) * G y)
    have t4 := b0 x
    have t5 := b0 (x + v)
    have hN2 : N ≤ N ^ 2 := by nlinarith
    calc _ ≤ 2 * A + A' * N := by linarith
      _ ≤ (2 * A + A' + C * B * V) * N ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hN2 hA0', mul_nonneg hCBV (sq_nonneg N),
          mul_le_mul_of_nonneg_left (hN1.trans hN2) hA0]

/-- Smoothing. The bound `σ` is kept, and the change is small almost everywhere. -/
theorem exists_smooth_near (hG : Measurable G) (hB : ∀ z, |G z| ≤ B) (hσ : 0 ≤ σ)
    (hl : ∀ y, ∀ᵐ z, |G (z + y) - G z| ≤ σ * √(∑ i, y i ^ 2)) {η : ℝ} (hη : 0 < η) :
    ∃ (g : (Fin n → ℝ) → ℝ) (K : ℝ) (a : Fin n → (Fin n → ℝ) → ℝ), Smooth Finset.univ K g a ∧
      (∀ x b : Fin n → ℝ, |∑ k, a k x * b k| ≤ σ * √(∑ k, b k ^ 2)) ∧ (∀ z, |g z| ≤ B) ∧
      ∀ᵐ z, |g z - G z| ≤ η := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set δ := η / (σ * n + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  let φ : ContDiffBump (0 : Fin n → ℝ) := ⟨δ / 2, δ, half_pos hδ0, half_lt_self hδ0⟩
  set ψ := φ.normed volume with hψ
  have hd : ContDiff ℝ 2 ψ := φ.contDiff_normed
  have hc : HasCompactSupport ψ := φ.hasCompactSupport_normed
  have p0 : ∀ y, 0 ≤ ψ y := fun y => φ.nonneg_normed y
  have p1 : ∫ y, ψ y = 1 := φ.integral_normed
  have iψ : Integrable ψ := hd.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨K, a, hs⟩ := conv_smooth hG hB hd hc
  have e : ∀ x, ∫ y, ψ (x - y) * G y = ∫ y, ψ y * G (x - y) := fun x => by
    rw [← integral_sub_left_eq_self (fun y => ψ y * G (x - y)) volume x]
    simp only [sub_sub_cancel]
  have ib : ∀ x, Integrable fun y => ψ y * G (x - y) := fun x =>
    iψ.mul_bdd (c := B) (hG.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y => hB _)
  have avgle : ∀ (k : (Fin n → ℝ) → ℝ) (M : ℝ), (∀ᵐ y, |ψ y * k y| ≤ ψ y * M) →
      |∫ y, ψ y * k y| ≤ M := by
    intro k M h
    have := norm_integral_le_of_norm_le (f := fun y => ψ y * k y) (iψ.mul_const M) h
    rwa [integral_mul_const, p1, one_mul] at this
  refine ⟨_, K, a, hs, hs.gradient_le fun x v => ?_, fun x => ?_, ?_⟩
  · simp only [e]
    rw [← integral_sub (ib _) (ib _)]
    simp only [← mul_sub]
    refine avgle _ _ ?_
    have h1 : ∀ᵐ y, |G (x - y + v) - G (x - y)| ≤ σ * √(∑ i, v i ^ 2) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae (hl v)
    filter_upwards [h1] with y hy
    rw [abs_mul, abs_of_nonneg (p0 y), show x + v - y = x - y + v by abel]
    exact mul_le_mul_of_nonneg_left hy (p0 y)
  · simp only [e]
    refine avgle _ _ (ae_of_all _ fun y => ?_)
    rw [abs_mul, abs_of_nonneg (p0 y)]
    exact mul_le_mul_of_nonneg_left (hB _) (p0 y)
  · have ms : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) |
        |G (p.2 - p.1) - G p.2| ≤ σ * √(∑ i, p.1 i ^ 2)} := by
      refine measurableSet_le (((hG.comp (measurable_snd.sub measurable_fst)).sub
        (hG.comp measurable_snd)).abs) ?_
      fun_prop
    have h1 : ∀ᵐ y : Fin n → ℝ, ∀ᵐ z : Fin n → ℝ,
        |G (z - y) - G z| ≤ σ * √(∑ i, y i ^ 2) := ae_of_all _ fun y => by
      simpa [sub_eq_add_neg] using hl (-y)
    have h2 := (Measure.ae_ae_comm ms).1 h1
    filter_upwards [h2] with z hz
    rw [e]
    have e2 : (∫ y, ψ y * G (z - y)) - G z = ∫ y, ψ y * (G (z - y) - G z) := by
      simp only [mul_sub]
      rw [integral_sub (ib z) (iψ.mul_const _), integral_mul_const, p1, one_mul]
    rw [e2]
    refine avgle _ _ ?_
    filter_upwards [hz] with y hy
    rw [abs_mul, abs_of_nonneg (p0 y)]
    by_cases h0 : ψ y = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_left (hy.trans ?_) (p0 y)
      have h3 : y ∈ Metric.ball (0 : Fin n → ℝ) δ := by
        have : y ∈ Function.support (φ.normed volume) := h0
        rwa [φ.support_normed_eq] at this
      rw [mem_ball_zero_iff] at h3
      have h4 : √(∑ i, y i ^ 2) ≤ n * δ := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h5 : ∑ i, y i ^ 2 ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm y i).trans h3.le) 2
        refine h5.trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
        exact_mod_cast Nat.le_self_pow two_ne_zero n
      calc σ * √(∑ i, y i ^ 2) ≤ σ * (n * δ) := by gcongr
        _ ≤ (σ * n + 1) * δ := by nlinarith
        _ = η := by rw [hδ]; field_simp

end PlanarASD.GaussProduct
