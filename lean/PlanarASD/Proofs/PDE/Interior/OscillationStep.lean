module

public import PlanarASD.Statements.Background.PDE.Regularity
public import PlanarASD.Proofs.PDE.Interior.SupBound
public import PlanarASD.Proofs.PDE.Resolvent.SquareCutoff
import PlanarASD.Proofs.PDE.Resolvent.Existence
import PlanarASD.Proofs.PDE.Resolvent.Skew
import PlanarASD.Proofs.PDE.Spaces.Facts
import PlanarASD.Proofs.PDE.Spaces.Basic

/-! # One step of the decay of the oscillation

Tool for `InteriorHolder.Stmt` (§12.1). In a disk of
radius `R` the solution is `h + w`, where `w` has zero boundary values and is at most `C K R²`, and
`h` solves the homogeneous equation. Its energy in a smaller disk is bounded by the square of its
oscillation (Caccioppoli), and the logarithmic modulus `InteriorModulus.Stmt` then halves the
oscillation in a much smaller disk. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Interior

open Resolvent

variable {ν m : ℝ} {ψ : Plane → ℝ}

/-- Caccioppoli's inequality for a solution of the homogeneous equation within `ω` of `c`. -/
theorem energy_le_of_osc {U : Set Plane} (hU : IsOpen U) (hfin : volume U ≠ ⊤) (hν : 0 < ν)
    (hm : 0 ≤ m) (hψ : MemLp ψ ∞ (volume.restrict U)) (hψm : ∀ x ∈ U, |ψ x| ≤ m) {h : Plane → ℝ}
    {q : Plane → Plane} (hh : IsH1 U h q)
    (heq : ∀ φ, IsTest U φ → ∫ x in U, ⟪flux ν ψ q x, ∇ φ x⟫ = 0) {c ω : ℝ}
    (hω : ∀ᵐ x ∂volume.restrict U, |h x - c| ≤ ω) {M : ℝ} {χ : Plane → ℝ} (hχ : IsCut M χ)
    (ht : IsTest U χ) : ∫ x in U, χ x ^ 2 * ‖q x‖ ^ 2 ≤
      4 * (ν + m) ^ 2 / ν ^ 2 * ω ^ 2 * ∫ x in U, ‖∇ χ x‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have hT := isTest_mul ht hχ.contDiff
  have hw := isH10_sub (H1Cutoff.proof U hU _ _ _ hh hT) (isH10_const_mul (isH10_of_isTest hT) c)
  have mF := memLp_flux (ν := ν) hψ hh.gradMemLp
  have e := eq_of_isTest (lam := 0) (f := fun _ => 0) hh.memLp mF (by simp)
    (fun φ hφ => by simpa using heq φ hφ) hw
  simp only [zero_mul, zero_add, integral_zero] at e
  have i1 := integrable_inner_of_memLp mF hw.gradMemLp
  have i2 : Integrable (fun x => χ x ^ 2 * ‖q x‖ ^ 2) (volume.restrict U) := by
    have : MemLp (fun x => χ x * ‖q x‖) 2 (volume.restrict U) :=
      hh.gradMemLp.of_le_mul (c := 1) (hχ.contDiff.continuous.aestronglyMeasurable.mul
        hh.gradMemLp.aestronglyMeasurable.norm) (ae_of_all _ fun x => by
          rw [norm_mul, norm_norm, Real.norm_of_nonneg (hχ.nonneg x)]
          gcongr; exact hχ.le_one x)
    simpa only [mul_pow] using this.integrable_sq
  have i3 : Integrable (fun x => ‖∇ χ x‖ ^ 2) (volume.restrict U) :=
    (memLp_gradient_of_isTest ht 2 _).norm.integrable_sq
  have hgχ x : ∇ (fun y => χ y * χ y) x = (2 * χ x) • ∇ χ x := by
    rw [gradient_mul hχ.contDiff hχ.contDiff, ← add_smul]; ring_nf
  have key : ∫ x in U, (ν / 2 * (χ x ^ 2 * ‖q x‖ ^ 2) -
      2 / ν * (ν + m) ^ 2 * ω ^ 2 * ‖∇ χ x‖ ^ 2) ≤ 0 := by
    rw [← e]
    refine integral_mono_ae ((i2.const_mul _).sub (i3.const_mul _)) i1 ?_
    filter_upwards [hω, ae_restrict_mem hU.measurableSet] with x hx hxU
    have hs : |⟪flux ν ψ q x, ∇ χ x⟫| ≤ (ν + m) * (‖q x‖ * ‖∇ χ x‖) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [← mul_assoc]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_rot, Real.norm_of_nonneg hν.le, add_mul]
      gcongr
      exact hψm x hxU
    have e1 : ⟪flux ν ψ q x, (χ x * χ x) • q x + h x • ∇ (fun y => χ y * χ y) x -
        c • ∇ (fun y => χ y * χ y) x⟫ =
        ν * (χ x ^ 2 * ‖q x‖ ^ 2) + 2 * (χ x * (h x - c) * ⟪flux ν ψ q x, ∇ χ x⟫) := by
      rw [hgχ, inner_sub_right, inner_add_right]
      simp only [real_inner_smul_right, inner_flux_self]
      ring
    rw [e1]
    have h1 : |χ x * (h x - c) * ⟪flux ν ψ q x, ∇ χ x⟫| ≤
        χ x * ω * ((ν + m) * (‖q x‖ * ‖∇ χ x‖)) := by
      have hω0 : 0 ≤ ω := (abs_nonneg _).trans hx
      have := hχ.nonneg x
      rw [abs_mul, abs_mul, abs_of_nonneg (hχ.nonneg x)]
      gcongr
    have h2 : ν / 2 * (χ x ^ 2 * ‖q x‖ ^ 2) + 2 / ν * (ν + m) ^ 2 * ω ^ 2 * ‖∇ χ x‖ ^ 2 -
        2 * (χ x * ω * ((ν + m) * (‖q x‖ * ‖∇ χ x‖))) =
        (2 * ν)⁻¹ * (ν * (χ x * ‖q x‖) - 2 * ((ν + m) * ω * ‖∇ χ x‖)) ^ 2 := by
      field_simp; ring
    have h3 : 0 ≤ (2 * ν)⁻¹ * (ν * (χ x * ‖q x‖) - 2 * ((ν + m) * ω * ‖∇ χ x‖)) ^ 2 := by positivity
    have h4 := (abs_le.1 h1).1
    linarith
  rw [integral_sub (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul] at key
  have h5 : ∫ x in U, χ x ^ 2 * ‖q x‖ ^ 2 ≤
      (2 / ν) * (2 / ν * (ν + m) ^ 2 * ω ^ 2 * ∫ x in U, ‖∇ χ x‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    linarith
  refine h5.trans (le_of_eq ?_)
  field_simp; ring

/-- One step: the distance to a constant is halved in a disk smaller by a fixed factor. -/
theorem exists_oscillation_step (hmod : InteriorModulus.Stmt) (hν : 0 < ν) (hm : 0 ≤ m) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧ ∀ (ψ g u : Plane → ℝ) (p : Plane → Plane) (y : Plane)
      (R K c ω : ℝ), 0 < R → 0 ≤ K → MemLp ψ ∞ (volume.restrict (Metric.ball y R)) →
      (∀ x ∈ Metric.ball y R, |ψ x| ≤ m) → Measurable g → (∀ x ∈ Metric.ball y R, |g x| ≤ K) →
      IsH1 (Metric.ball y R) u p →
      (∀ φ, IsTest (Metric.ball y R) φ →
        ∫ x in Metric.ball y R, ⟪flux ν ψ p x, ∇ φ x⟫ = ∫ x in Metric.ball y R, g x * φ x) →
      (∀ᵐ x ∂volume.restrict (Metric.ball y R), |u x - c| ≤ ω) →
      ∃ c' : ℝ, ∀ᵐ x ∂volume.restrict (Metric.ball y (δ * R)),
        |u x - c'| ≤ ω / 2 + C * K * R ^ 2 := by
  obtain ⟨CM, hCM, hmod⟩ := hmod
  obtain ⟨Kc, hKc, hcut⟩ := exists_square_cutoff
  set S : ℝ := (sobolevConst : ℝ) with hS
  have hS0 : 0 ≤ S := NNReal.coe_nonneg _
  set C₂ := 4 * (ν + m) ^ 2 / ν ^ 2 * (16 * Kc ^ 2) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set L := 4 * CM * C₂ with hL
  have hL0 : 0 ≤ L := by positivity
  set C₀ := 32 * S ^ 2 / ν with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hexp : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hexp0 := Real.exp_pos (-L)
  refine ⟨Real.exp (-L) / 32, 3 / 2 * C₀ + 1, by positivity, by linarith, by positivity, ?_⟩
  intro ψ g u p y R K c ω hR hK hψ hψm hgm hgK hu heq hosc
  set B := Metric.ball y R with hB
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hgK' : ∀ᵐ x ∂volume.restrict B, |g x| ≤ K := ae_restrict_of_forall_mem hBo.measurableSet hgK
  have mg : MemLp g 2 (volume.restrict B) := MemLp.of_bound hgm.aestronglyMeasurable K hgK'
  -- the part with zero boundary values
  obtain ⟨w, r, hw, hweq⟩ := exists_solution hBfin hν le_rfl hψ mg
  simp only [zero_mul, zero_add] at hweq
  have hwb := ae_abs_le_of_source hBfin hν hK mg hgK' hw hweq
  have hvol : (volume B).toReal ≤ 4 * R ^ 2 := by
    have h1 : B ⊆ openSquare y (2 * R) := fun x hx i => by
      rw [hB, Metric.mem_ball, dist_eq_norm] at hx
      exact ((PiLp.norm_apply_le (x - y) i).trans_lt hx).trans_eq (by ring)
    refine (ENNReal.toReal_mono (volume_openSquare_ne_top y _) (measure_mono h1)).trans ?_
    rw [volume_openSquare, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    linarith [sq_nonneg R, mul_pow 2 R 2]
  have hwb' : ∀ᵐ x ∂volume.restrict B, |w x| ≤ C₀ * K * R ^ 2 := by
    filter_upwards [hwb] with x hx
    refine hx.trans ?_
    calc 8 * S ^ 2 * (volume B).toReal * K / ν ≤ 8 * S ^ 2 * (4 * R ^ 2) * K / ν := by gcongr
      _ = _ := by rw [hC₀]; ring
  -- the homogeneous part
  have hh : IsH1 B (fun x => u x - w x) (fun x => p x - r x) := hu.sub hw.toIsH1
  have hheq : ∀ φ, IsTest B φ →
      ∫ x in B, ⟪flux ν ψ (fun x => p x - r x) x, ∇ φ x⟫ = 0 := by
    intro φ hφ
    have m1 := memLp_gradient_of_isTest hφ 2 (volume.restrict B)
    simp only [flux_sub, inner_sub_left]
    rw [integral_sub (integrable_inner_of_memLp (memLp_flux hψ hu.gradMemLp) m1)
      (integrable_inner_of_memLp (memLp_flux hψ hw.gradMemLp) m1), heq φ hφ,
      hweq _ _ (isH10_of_isTest hφ), sub_self]
  set ω' := ω + C₀ * K * R ^ 2 with hω'
  have hosc' : ∀ᵐ x ∂volume.restrict B, |u x - w x - c| ≤ ω' := by
    filter_upwards [hosc, hwb'] with x h1 h2
    calc |u x - w x - c| = |(u x - c) - w x| := by ring_nf
      _ ≤ |u x - c| + |w x| := abs_sub _ _
      _ ≤ _ := add_le_add h1 h2
  have hω'0 : 0 ≤ ω' := by
    have : NeBot (ae (volume.restrict B)) := ae_neBot.2 (by
      rw [Ne, Measure.restrict_eq_zero]; exact (Metric.measure_ball_pos volume y hR).ne')
    obtain ⟨x, hx⟩ := hosc'.exists
    exact (abs_nonneg _).trans hx
  -- the energy in the disk of radius `R / 8`
  obtain ⟨χ, hχ, ht, h1⟩ := hcut y (R / 8) (R / 4) (by positivity) (by linarith)
  have hsq : openSquare y (2 * (R / 4)) ⊆ B := fun x hx => by
    refine Metric.closedBall_subset_ball ?_ (openSquare_subset_closedBall y _ hx)
    rw [abs_of_pos (by positivity)]; linarith
  set B' := Metric.ball y (R / 8) with hB'
  have hBB : B' ⊆ B := Metric.ball_subset_ball (by linarith)
  have hB'o : IsOpen B' := Metric.isOpen_ball
  have hgrad : ∫ x in B, ‖∇ χ x‖ ^ 2 ≤ 16 * Kc ^ 2 := by
    have hz : ∀ x ∈ B \ openSquare y (2 * (R / 4)), ‖∇ χ x‖ ^ 2 = 0 := fun x hx => by
      rw [gradient_eq_zero ht hx.2]; simp
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hBo.measurableSet hsq hz]
    have hv : volume (openSquare y (2 * (R / 4))) ≠ ⊤ := volume_openSquare_ne_top _ _
    have : IsFiniteMeasure (volume.restrict (openSquare y (2 * (R / 4)))) :=
      ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
    calc ∫ x in openSquare y (2 * (R / 4)), ‖∇ χ x‖ ^ 2
        ≤ ∫ x in openSquare y (2 * (R / 4)), (Kc / (R / 4 - R / 8)) ^ 2 := by
          refine integral_mono (memLp_gradient_of_isTest ht 2 _).norm.integrable_sq
            (integrable_const _) fun x => pow_le_pow_left₀ (norm_nonneg _) (hχ.grad x) 2
      _ = 16 * Kc ^ 2 := by
          rw [setIntegral_const, Measure.real, volume_openSquare, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
          field_simp; ring
  have hE : ∫ x in B', ‖p x - r x‖ ^ 2 ≤ C₂ * ω' ^ 2 := by
    have hc := energy_le_of_osc hBo hBfin hν hm hψ hψm hh hheq hosc' hχ (isTest_mono hsq ht)
    have hi : IntegrableOn (fun x => χ x ^ 2 * ‖p x - r x‖ ^ 2) B := by
      refine Integrable.mono' hh.gradMemLp.norm.integrable_sq
        ((hχ.contDiff.continuous.pow 2).aestronglyMeasurable.mul
          (hh.gradMemLp.aestronglyMeasurable.norm.pow 2)) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ.nonneg x) (hχ.le_one x))
    calc ∫ x in B', ‖p x - r x‖ ^ 2 = ∫ x in B', χ x ^ 2 * ‖p x - r x‖ ^ 2 := by
          refine setIntegral_congr_fun hB'o.measurableSet fun x hx => ?_
          have : x ∈ openSquare y (2 * (R / 8)) := fun i => by
            rw [hB', Metric.mem_ball, dist_eq_norm] at hx
            exact ((PiLp.norm_apply_le (x - y) i).trans_lt hx).trans_eq (by ring)
          simp [h1 x this]
      _ ≤ ∫ x in B, χ x ^ 2 * ‖p x - r x‖ ^ 2 :=
          setIntegral_mono_set hi (ae_of_all _ fun x => by positivity) hBB.eventuallyLE
      _ ≤ _ := hc
      _ ≤ 4 * (ν + m) ^ 2 / ν ^ 2 * ω' ^ 2 * (16 * Kc ^ 2) := by gcongr
      _ = _ := by rw [hC₂]; ring
  -- the logarithmic modulus
  have hh' := H1Restrict.proof _ _ hB'o hBB _ _ hh
  have hψ' := hψ.mono_measure (Measure.restrict_mono_set volume hBB)
  have hsol : IsWeakSolution B' ν ψ 0 (fun x => u x - w x) (fun x => p x - r x) := by
    refine ⟨hh', fun η s hη => ?_⟩
    have := eq_of_isTest (lam := 0) (f := fun _ => 0) hh'.memLp (memLp_flux (ν := ν) hψ'
      hh'.gradMemLp) (by simp) (fun φ hφ => eqn_restrict hBB (lam := 0) (f := fun _ => 0)
        (fun φ hφ => by simpa using hheq φ hφ) hφ) hη
    simpa using this
  obtain ⟨v, -, hvu, hv⟩ := hmod B' hB'o Metric.isBounded_ball ν ψ _ _ hν hψ' hsol
  refine ⟨v y, ?_⟩
  have hsmall : Metric.ball y (Real.exp (-L) / 32 * R) ⊆ B' :=
    Metric.ball_subset_ball (by nlinarith)
  have near : ∀ x ∈ Metric.ball y (Real.exp (-L) / 32 * R), |v x - v y| ≤ ω' / 2 := by
    intro x hx
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx
    rcases (norm_nonneg (y - x)).eq_or_lt with h0 | h0
    · rw [sub_eq_zero.1 (norm_eq_zero.1 h0.symm), sub_self, abs_zero]; positivity
    have h2 := hv (R / 16) y x (by positivity) (Metric.closedBall_subset_ball (by linarith))
      (by nlinarith)
    have h3 : L ≤ Real.log (R / 16 / ‖y - x‖) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h0]
      have h4 : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp L * ‖y - x‖ ≤ Real.exp L * (Real.exp (-L) / 32 * R) := by gcongr
        _ = Real.exp L * Real.exp (-L) * (R / 32) := by ring
        _ ≤ R / 16 := by rw [h4]; linarith
    have h5 : (v y - v x) ^ 2 * L ≤ CM * (C₂ * ω' ^ 2) :=
      (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans
        (h2.trans (mul_le_mul_of_nonneg_left hE hCM.le))
    have hLpos : 0 < CM * C₂ := by
      rw [hC₂]; positivity
    have h6 : (v y - v x) ^ 2 ≤ (ω' / 2) ^ 2 := by
      have : CM * C₂ * (4 * (v y - v x) ^ 2) ≤ CM * C₂ * ω' ^ 2 := by
        rw [hL] at h5; linarith
      have := le_of_mul_le_mul_left this hLpos
      linarith
    rw [abs_sub_comm]
    exact abs_le_of_sq_le_sq h6 (by positivity)
  have hsB := hsmall.trans hBB
  filter_upwards [ae_mono (Measure.restrict_mono_set volume hsmall) hvu,
    ae_mono (Measure.restrict_mono_set volume hsB) hwb',
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with x h2 h3 h4
  have h5 := near x h4
  rw [h2] at h5
  have h6 : 0 ≤ K * R ^ 2 := by positivity
  calc |u x - v y| = |(u x - w x - v y) + w x| := by ring_nf
    _ ≤ |u x - w x - v y| + |w x| := abs_add_le _ _
    _ ≤ ω' / 2 + C₀ * K * R ^ 2 := add_le_add h5 h3
    _ ≤ _ := by rw [hω']; linarith

end PlanarASD.Interior
