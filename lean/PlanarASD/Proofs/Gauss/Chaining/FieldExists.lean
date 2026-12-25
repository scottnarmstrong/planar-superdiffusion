module

public import PlanarASD.Statements.Background.Gauss.Field
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Function.L2Space
import PlanarASD.Proofs.Gauss.Chaining.PlaneModification
import PlanarASD.Proofs.Gauss.Isonormal.Basic

/-! # Existence of the field of a kernel

Proof of `FieldExists.Stmt` (proof of Lemma 4.2). The `p`-th moment of
`W g - W h` is a constant times `‖g - h‖^p`, so with `p = 3 / β` the theorem of Kolmogorov and
Chentsov applies. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace PlanarASD

namespace Chaining

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {P : Measure Ω} {W : H → Ω → ℝ}

/-- An isonormal family is additive: `W (a - b) = W a - W b` almost surely. -/
theorem isonormal_sub_ae (hW : IsIsonormal W P) (a b : H) :
    W (a - b) =ᵐ[P] fun ω => W a ω - W b ω := by
  have m : ∀ g h, Integrable (fun ω => W g ω * W h ω) P := fun g h =>
    (hW.memLp g).integrable_mul (hW.memLp h)
  set c := a - b with hc
  have hi : Integrable (fun ω => (W c ω - (W a ω - W b ω)) ^ 2) P :=
    ((hW.memLp c).sub ((hW.memLp a).sub (hW.memLp b))).integrable_sq
  have hz : ∫ ω, (W c ω - (W a ω - W b ω)) ^ 2 ∂P = 0 := by
    have e : ∀ ω, (W c ω - (W a ω - W b ω)) ^ 2 =
        (W c ω * W c ω - 2 * (W c ω * W a ω) + 2 * (W c ω * W b ω)) +
          (W a ω * W a ω - 2 * (W a ω * W b ω) + W b ω * W b ω) := fun ω => by ring
    simp_rw [e]
    have i1 : Integrable (fun ω => W c ω * W c ω - 2 * (W c ω * W a ω)) P :=
      (m _ _).sub ((m _ _).const_mul 2)
    have i2 : Integrable (fun ω => W c ω * W c ω - 2 * (W c ω * W a ω) +
        2 * (W c ω * W b ω)) P := i1.add ((m _ _).const_mul 2)
    have i3 : Integrable (fun ω => W a ω * W a ω - 2 * (W a ω * W b ω)) P :=
      (m _ _).sub ((m _ _).const_mul 2)
    have i4 : Integrable (fun ω => W a ω * W a ω - 2 * (W a ω * W b ω) + W b ω * W b ω) P :=
      i3.add (m _ _)
    rw [integral_add i2 i4, integral_add i1 ((m _ _).const_mul 2),
      integral_sub (m _ _) ((m _ _).const_mul 2), integral_add i3 (m _ _),
      integral_sub (m _ _) ((m _ _).const_mul 2)]
    simp only [integral_const_mul, hW.integral_mul]
    simp only [hc, inner_sub_left, inner_sub_right, real_inner_comm a b]
    ring
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hi).1 hz
  filter_upwards [this] with ω hω
  have : W c ω - (W a ω - W b ω) = 0 := by simpa using hω
  linarith

/-- `W h` is a centred normal variable of variance `‖h‖²`, written as a multiple of a standard
one. -/
theorem isonormal_map_eq (hW : IsIsonormal W P) (h : H) :
    P.map (W h) = (gaussianReal 0 1).map (‖h‖ * ·) := by
  have hvar : Var[W h; P] = ‖h‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (hW.measurable h).aemeasurable (hW.integral_eq_zero h),
      ← real_inner_self_eq_norm_sq, ← hW.integral_mul]
    simp only [pow_two]
  rw [(hW.isGaussianProcess.hasGaussianLaw_eval h).map_eq_gaussianReal, hW.integral_eq_zero, hvar,
    gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (by rw [Real.coe_toNNReal _ (sq_nonneg _)]; rfl)

/-- The moments of the increments of an isonormal family. -/
theorem isonormal_lintegral_edist (hW : IsIsonormal W P) (a b : H) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, edist (W a ω) (W b ω) ^ p ∂P =
      ‖a - b‖ₑ ^ p * ∫⁻ z, ‖z‖ₑ ^ p ∂gaussianReal 0 1 := by
  have h1 : ∫⁻ ω, edist (W a ω) (W b ω) ^ p ∂P = ∫⁻ ω, ‖W (a - b) ω‖ₑ ^ p ∂P := by
    refine lintegral_congr_ae ((isonormal_sub_ae hW a b).mono fun ω hω => ?_)
    simp only [edist_eq_enorm_sub, hω]
  have hm : Measurable fun z : ℝ => ‖z‖ₑ ^ p := measurable_enorm.pow_const p
  rw [h1, ← lintegral_map hm (hW.measurable _), isonormal_map_eq hW,
    lintegral_map hm (measurable_const_mul _), ← lintegral_const_mul _ hm]
  refine lintegral_congr fun z => ?_
  rw [enorm_mul, enorm_norm, ENNReal.mul_rpow_of_nonneg _ _ hp]

end Chaining

open Chaining

/-- A kernel whose increments have a local Hölder bound in `L²` has a continuous field. -/
theorem FieldExists.proof : FieldExists.Stmt := by
  intro μ _ Ω _ P _ W hW k hk β hβ hinc
  set g : Plane → NoiseSpace μ := fun x => (hk x).toLp (k x) with hg
  have hnorm : ∀ x y, ‖g x - g y‖ ^ 2 = ∫ p, (k x p - k y p) ^ 2 ∂noiseMeasure μ := by
    intro x y
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g x) (g y), (hk x).coeFn_toLp, (hk y).coeFn_toLp]
      with p h1 h2 h3
    rw [h1, Pi.sub_apply, hg]
    simp only [h2, h3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  set p : ℝ := 3 / β with hp
  have hp0 : 0 < p := div_pos (by norm_num) hβ
  set K := ∫⁻ z, ‖z‖ₑ ^ p ∂gaussianReal 0 1 with hK
  have hKtop : K ≠ ∞ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) p.toNNReal).eLpNorm_lt_top
    have h0 : (p.toNNReal : ℝ≥0∞) ≠ 0 := by simpa using hp0
    have h2 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h0 ENNReal.coe_ne_top h
    rw [ENNReal.coe_toReal, Real.coe_toNNReal _ hp0.le] at h2
    exact h2.ne
  have hmom : ∀ R : ℝ, ∃ M : ℝ, ∀ x ∈ Metric.closedBall (0 : Plane) R,
      ∀ y ∈ Metric.closedBall (0 : Plane) R,
        ∫⁻ ω, edist (W (g x) ω) (W (g y) ω) ^ p ∂P ≤
          ENNReal.ofReal (M * ‖x - y‖ ^ (2 + 1 : ℝ)) := by
    intro R
    obtain ⟨C, hC⟩ := hinc R
    refine ⟨(max C 0) ^ (p / 2) * K.toReal, fun x hx y hy => ?_⟩
    have hle : ‖g x - g y‖ ≤ max C 0 ^ (1 / 2 : ℝ) * ‖x - y‖ ^ β := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [hnorm, mul_pow, ← Real.rpow_mul_natCast (le_max_right _ _),
        ← Real.rpow_mul_natCast (norm_nonneg _)]
      norm_num
      rw [mul_comm β]
      exact (hC x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hpow : ‖g x - g y‖ ^ p ≤ max C 0 ^ (p / 2) * ‖x - y‖ ^ (2 + 1 : ℝ) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hle hp0.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_max_right _ _),
        ← Real.rpow_mul (norm_nonneg _), show β * p = 2 + 1 by rw [hp]; field_simp; ring,
        show 1 / 2 * p = p / 2 by ring]
    rw [isonormal_lintegral_edist hW _ _ hp0.le, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ← hK]
    conv_lhs => rw [← ENNReal.ofReal_toReal hKtop]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg
  obtain ⟨ψ, hψm, hψ⟩ := exists_continuousMap_modification (P := P)
    (X := fun x => W (g x)) (fun x => hW.measurable _) hp0 one_pos hmom
  exact ⟨ψ, hψm, fun x => ⟨g x, (hk x).coeFn_toLp, hψ x⟩⟩

end PlanarASD
