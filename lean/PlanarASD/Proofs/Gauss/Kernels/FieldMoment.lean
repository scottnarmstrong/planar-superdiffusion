module

public import PlanarASD.Defs.Shells
public import PlanarASD.Proofs.Gauss.Kernels.HolderMoment
public import PlanarASD.Proofs.Gauss.Kernels.NoiseInt
import PlanarASD.Proofs.Gauss.Chaining.GaussianChaining
import PlanarASD.Proofs.Gauss.Kernels.Shell
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Exponential moments of the values and of the Hölder seminorm of a field

The bound (4.5), proof of Lemma 4.2, for the field of a
kernel on the square with centre `z` and half side `s`, in terms of the integrals of the kernel. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarASD.Kernels

/-- The exponential moment of the square of one value. -/
theorem exists_value_moment : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {μ : Measure ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : NoiseSpace μ → Ω → ℝ}
    {f : NoisePoint → ℝ} {Y : Ω → ℝ}, IsIsonormal W P → NoiseInt W P f Y → Measurable Y →
    ∀ a : ℝ, 0 < a → ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂noiseMeasure μ ≤ ENNReal.ofReal (a ^ 2) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (|Y ω| / a) ^ 2)) ∂P ≤ ENNReal.ofReal K := by
  refine ⟨1 / 2 / 8, Real.exp (1 / 2 / 8) +
    2 * Real.exp (1 / 2 / 4) * (1 - Real.exp (-(1 / 2 / 2)))⁻¹, by norm_num, ?_,
    fun {μ Ω _ P _ W f Y} hW h hY a ha hf => ?_⟩
  rotate_left
  · have hG : IsGaussianProcess (fun (_ : Unit) => Y) P :=
      NoiseInt.isGaussianProcess hW (f := fun _ => f) fun _ => h
    have hv : ∫ ω, Y ω ^ 2 ∂P ≤ (⟨a ^ 2, sq_nonneg a⟩ : ℝ≥0) := by
      rw [h.lintegral_sq hW |>.symm] at hf
      exact (memLp_and_integral_le hY (sq_nonneg a) hf).2
    have key := lintegral_exp_sq_le (P := P) (H := fun ω => ENNReal.ofReal (|Y ω| / a))
      (by fun_prop) (c := 1 / 2) (C := 2) (by norm_num) (by norm_num) fun t ht => by
        refine le_trans (measure_mono fun ω hω => ?_) ((Chaining.measure_abs_gt_le
          (hG.hasGaussianLaw_eval ()) (h.integral_eq_zero hW) hv
            (mul_nonneg ha.le ht)).trans (le_of_eq ?_))
        · have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).1 hω
          rw [lt_div_iff₀ ha] at this
          change a * t < |Y ω|
          linarith
        · congr 3
          change -(a * t) ^ 2 / (2 * a ^ 2) = _
          field_simp
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) key
    rw [ENNReal.toReal_ofReal (by positivity)]
  · exact add_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity)
      (inv_nonneg.2 (sub_nonneg.2 (Real.exp_lt_one_iff.2 (by norm_num)).le)))

/-- The exponential moment of the Hölder seminorm of a field on the square with centre `z` and
half side `s`. -/
theorem exists_field_holder {b : ℝ} (hb : 0 < b) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ β β' : ℝ, b ≤ β → β + b ≤ β' → β' ≤ 1 →
      ∀ {μ : Measure ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {W : NoiseSpace μ → Ω → ℝ} {k : Plane → NoisePoint → ℝ} {ψ : Ω → C(Plane, ℝ)},
        IsIsonormal W P → IsFieldOf k W P ψ → ∀ (z : Plane) (s a : ℝ), 0 < a →
        (∀ x y : Plane, ∫⁻ p, ENNReal.ofReal ((k (z + s • x) p - k (z + s • y) p) ^ 2)
          ∂noiseMeasure μ ≤ ENNReal.ofReal (a ^ 2 * ‖x - y‖ ^ (2 * β')) ∨
            ¬ ((∀ i, |x i| ≤ 1) ∧ ∀ i, |y i| ≤ 1)) →
        ∃ N : Ω → ℝ, Measurable N ∧ (∀ ω, 0 ≤ N ω) ∧
          (∀ᵐ ω ∂P, ∀ x y : Plane, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
            |ψ ω (z + s • x) - ψ ω (z + s • y)| ≤ a * N ω * ‖x - y‖ ^ β) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (c * N ω ^ 2)) ∂P ≤ ENNReal.ofReal K := by
  obtain ⟨c, K, hc, hK, main⟩ := exists_holder_moment hb
  refine ⟨c, K, hc, hK, ?_⟩
  intro β β' h1 h2 h3 μ Ω _ P _ W k ψ hW hψ z s a ha hinc
  let T : C(Plane, Plane) := ⟨fun x => z + s • x, by fun_prop⟩
  let G : Ω → C(Plane, ℝ) := fun ω => (ψ ω).comp T
  have hG : Measurable G := (ContinuousMap.continuous_precomp T).measurable.comp hψ.measurable
  have hN : ∀ x, NoiseInt W P (k (z + s • x)) fun ω => G ω x := fun x => .of_field hψ _
  have hev : ∀ x, Measurable fun ω => G ω x := fun x =>
    (continuous_eval_const x).measurable.comp hG
  obtain ⟨N, hNm, hN0, hNb, hNe⟩ := main β β' h1 h2 h3 Ω P G hG
    (NoiseInt.isGaussianProcess hW hN) (fun x => (hN x).integral_eq_zero hW) a ha
    fun x y hx hy => by
      have h := (((hN x).sub hW (hN y)).lintegral_sq hW).trans_le
        ((hinc x y).resolve_right (not_not_intro ⟨hx, hy⟩))
      exact (memLp_and_integral_le ((hev x).sub (hev y)) (by positivity) h).2
  have hc : ∀ x : Plane, ‖x‖ ≤ 1 → ∀ i, |x i| ≤ 1 := fun x hx i =>
    (PiLp.norm_apply_le x i).trans hx
  exact ⟨N, hNm, hN0, hNb.mono fun ω h x y hx hy => h x y (hc x hx) (hc y hy), hNe⟩

end PlanarASD.Kernels
