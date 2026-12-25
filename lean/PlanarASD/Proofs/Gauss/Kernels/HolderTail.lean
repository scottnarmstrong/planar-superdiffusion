module

public import PlanarASD.Statements.Background.Gauss.Field
import PlanarASD.Proofs.Gauss.Kernels.FieldMoment
import PlanarASD.Proofs.Gauss.Kernels.PartField

/-! # The Hölder norm of a field on the unit disk

Proof of `FieldHolderTail.Stmt` (Lemma 4.2). -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

open Kernels

/-- The Hölder norm on the unit disk has a Gaussian tail, uniformly in the part. -/
theorem FieldHolderTail.proof : FieldHolderTail.Stmt := by
  intro φ μ _ hφ hμ b hb
  obtain ⟨C, hC, hinc⟩ := exists_part_increment_bound hφ hμ hb
  obtain ⟨C₀, hC₀, hzero⟩ := exists_tilde_zero_bound hφ hμ hb
  obtain ⟨c₁, K₁, hc₁, hK₁, hold⟩ := exists_field_holder hb
  obtain ⟨c₂, K₂, hc₂, hK₂, hval⟩ := exists_value_moment
  set a := 1 + C + C₀ with ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have haC : C ≤ a ^ 2 := by nlinarith
  have haC₀ : C₀ ≤ a ^ 2 := by nlinarith
  set c := min c₁ c₂ / (4 * a ^ 2) with hc
  have hc0 : 0 < c := div_pos (lt_min hc₁ hc₂) (by positivity)
  refine ⟨c, K₁ + K₂, hc0, ?_⟩
  intro β γ hβ hβγ hγ k hk S _ Ω _ P _ W ψ hW hψ
  have hγb : γ ∈ Icc b (1 - b) := ⟨by linarith, hγ⟩
  have hβ0 : 0 < β := hb.trans_le hβ
  have hk1 : ∀ x y p, k x p - k y p = shellKernel γ φ x p - shellKernel γ φ y p := by
    rcases hk with rfl | rfl
    exacts [streamKernel_sub, tildeKernel_sub]
  have hk0 : ∫⁻ p, ENNReal.ofReal (partKernel S k 0 p ^ 2) ∂noiseMeasure μ ≤
      ENNReal.ofReal (a ^ 2) := by
    rcases hk with rfl | rfl
    · simp [partKernel, streamKernel, indicator]
    · exact (hzero γ hγb S).trans (ENNReal.ofReal_le_ofReal haC₀)
  obtain ⟨N, hN, hN0, hNb, hNe⟩ := hold β γ hβ hβγ (by linarith) hW hψ 0 1 a ha0 fun x y => by
    refine Or.inl ?_
    simp only [one_smul, zero_add]
    exact (hinc γ hγb k hk1 S x y).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hV : Measurable fun ω => ψ ω 0 :=
    (continuous_eval_const (0 : Plane)).measurable.comp hψ.measurable
  have hVe := hval hW (.of_field hψ 0) hV a ha0 hk0
  refine ⟨fun ω => a * N ω + |ψ ω 0|, by fun_prop, ?_, ?_⟩
  · filter_upwards [hNb] with ω h x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    have h1 := h x 0 hx (by simp)
    have h2 := h x y hx hy
    simp only [one_smul, zero_add, smul_zero, sub_zero] at h1 h2
    have h3 : ‖x‖ ^ β ≤ 1 := Real.rpow_le_one (norm_nonneg _) hx hβ0.le
    have h4 : 0 ≤ a * N ω := mul_nonneg ha0.le (hN0 ω)
    constructor
    · have h5 := mul_le_mul_of_nonneg_left h3 h4
      have h6 := abs_sub_abs_le_abs_sub (ψ ω x) (ψ ω 0)
      linarith
    · refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      linarith [abs_nonneg (ψ ω 0)]
  · have hpt : ∀ ω, ENNReal.ofReal (Real.exp (c * (a * N ω + |ψ ω 0|) ^ 2)) ≤
        ENNReal.ofReal (Real.exp (c₁ * N ω ^ 2)) +
          ENNReal.ofReal (Real.exp (c₂ * (|ψ ω 0| / a) ^ 2)) := fun ω => by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      set u := N ω
      set v := |ψ ω 0| / a with hv
      have hv0 : 0 ≤ v := by positivity
      have e : a * u + |ψ ω 0| = a * (u + v) := by rw [hv]; field_simp
      have e2 : c * (a * (u + v)) ^ 2 = min c₁ c₂ * ((u + v) ^ 2 / 4) := by
        rw [hc]; field_simp
      rw [e, e2]
      have hm : 0 < min c₁ c₂ := lt_min hc₁ hc₂
      rcases le_total u v with h | h
      · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
        have : (u + v) ^ 2 / 4 ≤ v ^ 2 := by nlinarith [hN0 ω]
        exact mul_le_mul (min_le_right _ _) this (by positivity) hc₂.le
      · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
        have : (u + v) ^ 2 / 4 ≤ u ^ 2 := by nlinarith [hN0 ω]
        exact mul_le_mul (min_le_left _ _) this (by positivity) hc₁.le
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (by fun_prop), ENNReal.ofReal_add hK₁ hK₂]
    exact add_le_add hNe hVe

end PlanarASD
