module

public import PlanarASD.Proofs.Process.Square.Basics

/-! # Stability of the evolution in the stream

Proof of `EvolutionStability.Stmt` ((12.3),
§12.1). With `d = u' - u` the two equations give `∂_t ‖d‖² ≤ (δ²/(2ν)) ‖∇u‖²`, so that
`‖d‖² + (δ²/(4ν²)) ‖u‖²` does not increase. -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

namespace SquareSemi

variable {U : Set Plane} {ν M M' δ : ℝ} {ψ ψ' : Plane → ℝ}

theorem norm_skew_sub_le (hs : Stream U ψ M) (hs' : Stream U ψ' M')
    (hδ : ∀ᵐ x ∂(volume.restrict U), |ψ' x - ψ x| ≤ δ) (p : KU U) :
    ‖skew hs' p - skew hs p‖ ≤ δ * ‖p‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (skew hs' p) (skew hs p), coeFn_skew hs' p, coeFn_skew hs p, hδ]
    with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, ← sub_smul, norm_smul, norm_rot_eq, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)

theorem gradOrbit_eq_grad (h : Setting U ν ψ M) (F : HU U) {t : ℝ} (ht : 0 < t) :
    gradOrbit h F t = Γ h (src h F t) := by
  have h1 := (mem_V.1 (orbit_mem_V h F ht)).toIsH1
  have h2 := (mem_V.1 (res_mem h one' (src h F t))).toIsH1
  change IsH1 U (R h (src h F t)) (Γ h (src h F t)) at h2
  rw [R_src h F ht] at h2
  exact Lp.ext (h1.grad_unique h.isOpen h2)

theorem inner_orbit_sub_src (h : Setting U ν ψ M) (F : HU U) {t : ℝ} (ht : 0 < t)
    {y : HU U × KU U} (hy : y ∈ V U) :
    ⟪orbit h F t - src h F t, y.1⟫ = -form ν h.stream (gradOrbit h F t) y.2 := by
  rw [gradOrbit_eq_grad h F ht, form_grad h _ hy, R_src h F ht, neg_neg]

theorem norm_orbit_sub_le (h : Setting U ν ψ M) (h' : Setting U ν ψ' M') (hδ0 : 0 ≤ δ)
    (hδ : ∀ᵐ x ∂(volume.restrict U), |ψ' x - ψ x| ≤ δ) (F : HU U) {t : ℝ} (ht : 0 ≤ t) :
    ‖orbit h' F t - orbit h F t‖ ≤ δ / (2 * ν) * ‖F‖ := by
  have hν := h.pos
  set c : ℝ := δ ^ 2 / (4 * ν ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set G : ℝ → ℝ := fun s => ‖orbit h' F s - orbit h F s‖ ^ 2 - c * -‖orbit h F s‖ ^ 2 with hG
  have hcont : Continuous G := by
    exact (((continuous_orbit h' F).sub (continuous_orbit h F)).norm.pow 2).sub
      (continuous_const.mul ((continuous_orbit h F).norm.pow 2).neg)
  have hder : ∀ s, 0 < s → ∃ D, HasDerivAt G D s ∧ D ≤ 0 := by
    intro s hs
    have d1 := hasDerivAt_norm_sq
      ((hasDerivAt_orbit h' F hs).sub (hasDerivAt_orbit h F hs))
    have d2 := (energy_deriv h F hs).const_mul c
    refine ⟨_, d1.sub d2, ?_⟩
    have hm : (orbit h' F s - orbit h F s, gradOrbit h' F s - gradOrbit h F s) ∈ V U :=
      (V U).sub_mem (orbit_mem_V h' F hs) (orbit_mem_V h F hs)
    set w := orbit h' F s - orbit h F s with hw
    set p := gradOrbit h F s with hp
    set q := gradOrbit h' F s - gradOrbit h F s with hq
    have e : ⟪w, orbit h' F s - src h' F s - (orbit h F s - src h F s)⟫ =
        -(ν * ‖q‖ ^ 2) - ⟪skew h'.stream p - skew h.stream p, q⟫ := by
      rw [inner_sub_right, real_inner_comm (orbit h' F s - src h' F s),
        real_inner_comm (orbit h F s - src h F s), inner_orbit_sub_src h' F hs hm,
        inner_orbit_sub_src h F hs hm]
      have e1 : gradOrbit h' F s = q + p := by rw [hq, hp, sub_add_cancel]
      change -form ν h'.stream (gradOrbit h' F s) q - -form ν h.stream p q = _
      rw [e1, form_add_left, form_self]
      simp only [form, inner_sub_left]
      ring
    have e2 : |⟪skew h'.stream p - skew h.stream p, q⟫| ≤ δ * ‖p‖ * ‖q‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_skew_sub_le h.stream h'.stream hδ p) (norm_nonneg _))
    simp only [Pi.sub_apply]
    rw [← hw, e]
    have e3 : c * (2 * ν * ‖p‖ ^ 2) = δ ^ 2 / (2 * ν) * ‖p‖ ^ 2 := by
      rw [hc]; field_simp; ring
    have e4 : -(2 * ⟪skew h'.stream p - skew h.stream p, q⟫) ≤
        2 * ν * ‖q‖ ^ 2 + δ ^ 2 / (2 * ν) * ‖p‖ ^ 2 := by
      have key : 2 * ν * ‖q‖ ^ 2 + δ ^ 2 / (2 * ν) * ‖p‖ ^ 2 - 2 * (δ * ‖p‖ * ‖q‖) =
          (2 * ν * ‖q‖ - δ * ‖p‖) ^ 2 / (2 * ν) := by field_simp; ring
      have : 0 ≤ (2 * ν * ‖q‖ - δ * ‖p‖) ^ 2 / (2 * ν) :=
        div_nonneg (sq_nonneg _) (by linarith)
      have := (neg_le_abs _).trans e2
      linarith
    rw [e3]
    linarith
  have hanti : AntitoneOn G (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont.continuousOn (fun s hs => ?_)
      fun s hs => ?_
    · rw [interior_Icc] at hs
      obtain ⟨D, hD, -⟩ := hder s hs.1
      exact hD.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      obtain ⟨D, hD, hD0⟩ := hder s hs.1
      rw [hD.deriv]
      exact hD0
  have h1 := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have h0 : G 0 = c * ‖F‖ ^ 2 := by
    simp [hG, orbit_zero]
  rw [h0] at h1
  have h2 : ‖orbit h' F t - orbit h F t‖ ^ 2 ≤ (δ / (2 * ν) * ‖F‖) ^ 2 := by
    have e : (δ / (2 * ν) * ‖F‖) ^ 2 = c * ‖F‖ ^ 2 := by
      rw [hc]; ring
    have := mul_nonneg hc0 (sq_nonneg ‖orbit h F t‖)
    simp only [hG] at h1
    rw [e]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (div_nonneg hδ0 (by positivity)) (norm_nonneg _))).1 h2

end SquareSemi

open SquareSemi

/-- Stability in the stream, (12.3), §12.1. -/
theorem EvolutionStability.proof : EvolutionStability.Stmt := by
  intro ν l δ ψ ψ' f u u' z hν hψ hψ' hδ hf hu hu' t ht
  rcases eq_empty_or_nonempty (openSquare z l) with hE | ⟨x₀, hx₀⟩
  · have h0 : ∀ φ : Plane → ℝ, eLpNorm φ 2 (volume.restrict (openSquare z l)) = 0 := by
      intro φ
      rw [hE, Measure.restrict_empty, eLpNorm_measure_zero]
    rw [h0]
    exact zero_le
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x₀ hx₀)
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  obtain ⟨M', hs'⟩ := exists_stream hψ' z l
  set h := setting_square hν hs
  set h' := setting_square hν hs'
  obtain ⟨p, hu⟩ := hu
  obtain ⟨p', hu'⟩ := hu'
  set F := hf.toLp f with hF
  have hae : ∀ᵐ x ∂(volume.restrict (openSquare z l)), |ψ' x - ψ x| ≤ δ := by
    filter_upwards [ae_restrict_mem h.isOpen.measurableSet] with x hx
    exact hδ x hx
  have key := norm_orbit_sub_le h h' hδ0 hae F ht
  have e1 : eLpNorm (fun x => u' t x - u t x) 2 (volume.restrict (openSquare z l)) =
      ‖orbit h' F t - orbit h F t‖ₑ := by
    rw [Lp.enorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [evolution_eq_orbit h hf hu ht, evolution_eq_orbit h' hf hu' ht,
      Lp.coeFn_sub (orbit h' F t) (orbit h F t)] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
  have e2 : eLpNorm f 2 (volume.restrict (openSquare z l)) = ‖F‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  rw [e1, e2, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (div_nonneg hδ0 (by positivity))]
  exact ENNReal.ofReal_le_ofReal key

end PlanarASD
