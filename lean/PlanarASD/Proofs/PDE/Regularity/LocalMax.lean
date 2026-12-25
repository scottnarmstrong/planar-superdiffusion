module

public import PlanarASD.Statements.Background.PDE.Regularity
public import PlanarASD.Proofs.PDE.Regularity.Circles
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Proof of `LocalMaximum.Stmt`, the bound of a non-negative
subsolution at a point by its norm in `L²` on the unit disk, with the factor `1 + D / ν` where `D`
is the oscillation of `ψ`. No Moser iteration: a Caccioppoli inequality with the constant `ψ x`
removed from the skew part, a circle of radius in `(1/4, 1/2)` on which smooth approximations are
bounded, and the maximum principle on the disk inside that circle. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace Real

namespace PlanarASD.Regularity

private theorem continuous_rot : Continuous rot := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 _ 1).neg
  · exact PiLp.continuous_apply 2 _ 0

private theorem norm_rot (v : Plane) : ‖rot v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [rot, add_comm]

private theorem inner_rot_self (v : Plane) : ⟪rot v, v⟫ = 0 := by
  simp only [rot, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The Caccioppoli inequality for a non-negative subsolution and a cutoff `χ`. -/
private theorem caccioppoli {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {ν D c G : ℝ} (hν : 0 < ν) (hD : 0 ≤ D) {ψ w χ : Plane → ℝ} {p : Plane → Plane}
    (hψm : AEStronglyMeasurable ψ (volume.restrict U)) (hψ : ∀ y ∈ U, |ψ y - c| ≤ D)
    (hw : IsH1 U w p) (hw0 : ∀ y ∈ U, 0 ≤ w y)
    (hsub : ∀ η r, IsH10 U η r → 0 ≤ᵐ[volume.restrict U] η →
      ∫ y in U, ⟪flux ν ψ p y, r y⟫ ≤ 0)
    (hχ : IsTest U χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1) (hG : ∀ y, ‖∇ χ y‖ ≤ G) :
    ∫ y in U, χ y ^ 2 * ‖p y‖ ^ 2 ≤ 4 * (1 + D / ν) ^ 2 * G ^ 2 * ∫ y in U, w y ^ 2 := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h1 := H1Cutoff.proof U hU w p χ hw hχ
  have h2 := H1Cutoff.proof U hU _ _ χ h1.toIsH1 hχ
  set η : Plane → ℝ := fun y => χ y * (χ y * w y) with hη
  set r : Plane → Plane := fun y =>
    χ y • (χ y • p y + w y • ∇ χ y) + (χ y * w y) • ∇ χ y with hr
  have hη0 : 0 ≤ᵐ[volume.restrict U] η :=
    (ae_restrict_mem hU.measurableSet).mono fun y hy =>
      mul_nonneg (hχ0 y) (mul_nonneg (hχ0 y) (hw0 y hy))
  have hle := hsub η r h2 hη0
  have hrot := integral_rot_grad hw h2
  have hψb : MemLp ψ ∞ (volume.restrict U) := by
    refine memLp_top_of_bound hψm (|c| + D) ((ae_restrict_mem hU.measurableSet).mono fun y hy => ?_)
    rw [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (ψ y) c
    linarith [hψ y hy]
  have hp : MemLp p 2 (volume.restrict U) := hw.gradMemLp
  have hrm : MemLp r 2 (volume.restrict U) := h2.gradMemLp
  have hrp : MemLp (fun y => rot (p y)) 2 (volume.restrict U) :=
    hp.of_le (continuous_rot.comp_aestronglyMeasurable hp.aestronglyMeasurable)
      (Eventually.of_forall fun y => (norm_rot _).le)
  have hflux : MemLp (flux ν ψ p) 2 (volume.restrict U) := by
    have h : MemLp (fun y => ψ y • rot (p y)) 2 (volume.restrict U) := MemLp.smul hψb hrp
    exact (hp.const_smul ν).add h
  have hinner : ∀ a b : Plane → Plane, MemLp a 2 (volume.restrict U) →
      MemLp b 2 (volume.restrict U) → Integrable (fun y => ⟪a y, b y⟫) (volume.restrict U) :=
    fun a b ha hb => (ha.norm.integrable_mul (p := 2) (q := 2) hb.norm).mono'
      (ha.aestronglyMeasurable.inner hb.aestronglyMeasurable)
      (Eventually.of_forall fun y => norm_inner_le_norm _ _)
  have i1 := hinner _ _ hflux hrm
  have i2 := (hinner _ _ hrp hrm).const_mul c
  set F : Plane → ℝ := fun y => ⟪flux ν ψ p y, r y⟫ - c * ⟪rot (p y), r y⟫ with hF
  have hF0 : ∫ y in U, F y ≤ 0 := by
    rw [hF, integral_sub i1 i2, integral_const_mul, hrot, mul_zero, sub_zero]
    exact hle
  have iχ : Integrable (fun y => χ y ^ 2 * ‖p y‖ ^ 2) (volume.restrict U) := by
    refine ((memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp).mono'
      (((hχ.contDiff.continuous.pow 2).aestronglyMeasurable).mul
        (hp.aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ0 y) (hχ1 y))
  have iw : Integrable (fun y => w y ^ 2) (volume.restrict U) :=
    (memLp_two_iff_integrable_sq hw.memLp.aestronglyMeasurable).mp hw.memLp
  set A := 2 * (ν + D) ^ 2 * G ^ 2 / ν with hA
  have hlow : ∀ y ∈ U, ν / 2 * (χ y ^ 2 * ‖p y‖ ^ 2) - A * w y ^ 2 ≤ F y := by
    intro y hy
    have hry : r y = χ y ^ 2 • p y + (2 * χ y * w y) • ∇ χ y := by
      simp only [hr]
      module
    have e : F y = ν * (χ y ^ 2 * ‖p y‖ ^ 2) +
        2 * χ y * w y * (ν * ⟪p y, ∇ χ y⟫ + (ψ y - c) * ⟪rot (p y), ∇ χ y⟫) := by
      simp only [hF, flux, hry, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, inner_rot_self, real_inner_self_eq_norm_sq]
      ring
    have hb1 : |ν * ⟪p y, ∇ χ y⟫ + (ψ y - c) * ⟪rot (p y), ∇ χ y⟫| ≤
        (ν + D) * (‖p y‖ * G) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hν, add_mul]
      have h3 : |⟪p y, ∇ χ y⟫| ≤ ‖p y‖ * G :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hG y) (norm_nonneg _))
      have h4 : |⟪rot (p y), ∇ χ y⟫| ≤ ‖p y‖ * G := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_rot]
        exact mul_le_mul_of_nonneg_left (hG y) (norm_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left h3 hν.le)
        (mul_le_mul (hψ y hy) h4 (abs_nonneg _) hD)
    set a := χ y * ‖p y‖ with ha
    set b := (ν + D) * G * w y with hbdef
    have hcross : |2 * χ y * w y * (ν * ⟪p y, ∇ χ y⟫ + (ψ y - c) * ⟪rot (p y), ∇ χ y⟫)| ≤
        2 * (a * b) := by
      have h0 : 0 ≤ 2 * χ y * w y := mul_nonneg (mul_nonneg two_pos.le (hχ0 y)) (hw0 y hy)
      rw [abs_mul, abs_of_nonneg h0]
      refine (mul_le_mul_of_nonneg_left hb1 h0).trans_eq ?_
      rw [ha, hbdef]
      ring
    have hy2 : 2 * (a * b) ≤ ν / 2 * a ^ 2 + 2 / ν * b ^ 2 := by
      have h : ν / 2 * a ^ 2 + 2 / ν * b ^ 2 - 2 * (a * b) = (ν * a - 2 * b) ^ 2 / (2 * ν) := by
        field_simp
        ring
      have : 0 ≤ (ν * a - 2 * b) ^ 2 / (2 * ν) := by positivity
      linarith
    have ea : χ y ^ 2 * ‖p y‖ ^ 2 = a ^ 2 := by rw [ha]; ring
    have eb : A * w y ^ 2 = 2 / ν * b ^ 2 := by rw [hA, hbdef]; ring
    rw [e, ea, eb]
    have := (abs_le.mp (hcross.trans hy2)).1
    linarith
  have iF : Integrable F (volume.restrict U) := i1.sub i2
  have hint : ∫ y in U, (ν / 2 * (χ y ^ 2 * ‖p y‖ ^ 2) - A * w y ^ 2) ≤ ∫ y in U, F y :=
    integral_mono_ae ((iχ.const_mul _).sub (iw.const_mul _)) iF
      ((ae_restrict_mem hU.measurableSet).mono hlow)
  rw [integral_sub (iχ.const_mul _) (iw.const_mul _), integral_const_mul, integral_const_mul]
    at hint
  have h := hint.trans hF0
  have e : 4 * (1 + D / ν) ^ 2 * G ^ 2 = A * (2 / ν) := by
    rw [hA]
    field_simp
    ring
  have h' := mul_le_mul_of_nonneg_left (sub_nonpos.mp h) (show (0 : ℝ) ≤ 2 / ν by positivity)
  have e1 : ∀ t : ℝ, 2 / ν * (ν / 2 * t) = t := fun t => by field_simp
  rw [e1] at h'
  rw [e]
  exact h'.trans_eq (by ring)

/-- A smooth function at a point of a circle of radius at most `1`, by its integrals there. -/
private theorem sq_enorm_le_of_mem_sphere {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) {x y : Plane}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hy : y ∈ Metric.sphere x ρ) :
    ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * π) *
      ∫⁻ θ in Ioo (-π) π,
        (‖f (x + ρ • angle θ)‖ₑ ^ 2 + ‖∇ f (x + ρ • angle θ)‖ₑ ^ 2) := by
  set z : ℝ → Plane := fun θ => x + ρ • angle θ with hz
  have hzc : Continuous z := continuous_const.add (continuous_angle.const_smul ρ)
  have hgc : Continuous (∇ f) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hf.continuous_fderiv (by norm_num))
  have hfm : Measurable fun θ => ‖f (z θ)‖ₑ := (hf.continuous.comp hzc).enorm.measurable
  have hgm : Measurable fun θ => ‖∇ f (z θ)‖ₑ := (hgc.comp hzc).enorm.measurable
  have h2π : ENNReal.ofReal (2 * π) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * π) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.two_le_pi])
  have hvol : volume (Ioo (-π) π) = ENNReal.ofReal (2 * π) := by
    rw [Real.volume_Ioo]; ring_nf
  have hmem : ∀ θ, z θ ∈ Metric.sphere x ρ := fun θ => by
    rw [mem_sphere_iff_norm, hz]
    simp only [add_sub_cancel_left, norm_smul, norm_angle, mul_one, Real.norm_of_nonneg hρ]
  have hpt : ∀ θ, ‖f y‖ₑ ≤ ‖f (z θ)‖ₑ +
      ∫⁻ τ in Ioo (-π) π, ENNReal.ofReal ρ * ‖∇ f (z τ)‖ₑ := by
    intro θ
    have h := abs_sub_le_of_mem_sphere hf hρ hy (hmem θ)
    rw [← Real.enorm_eq_ofReal_abs] at h
    refine le_trans ?_ (add_le_add le_rfl h)
    refine le_trans (le_of_eq ?_) (enorm_add_le _ _)
    rw [add_sub_cancel]
  have hsum : ‖f y‖ₑ ≤ ∫⁻ θ in Ioo (-π) π, (‖f (z θ)‖ₑ + ‖∇ f (z θ)‖ₑ) := by
    refine (ENNReal.mul_le_mul_iff_right h2π ENNReal.ofReal_ne_top).mp ?_
    have h := setLIntegral_mono (μ := volume) (s := Ioo (-π) π)
      (f := fun _ => ‖f y‖ₑ) (hfm.add_const _) fun θ _ => hpt θ
    rw [setLIntegral_const, hvol, lintegral_add_right _ measurable_const, setLIntegral_const,
      hvol, mul_comm] at h
    refine h.trans ?_
    rw [lintegral_add_left hfm, mul_add]
    refine add_le_add (le_mul_of_one_le_left zero_le h1le) ?_
    rw [mul_comm]
    refine mul_le_mul_right (lintegral_mono fun τ => ?_) _
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hρ1)
  have hCS := sq_lintegral_angle_le (g := fun θ => ‖f (z θ)‖ₑ + ‖∇ f (z θ)‖ₑ)
    (hfm.add hgm).aemeasurable
  refine (pow_le_pow_left₀ zero_le hsum 2).trans (hCS.trans ?_)
  have h2 : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    intro a b
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
    norm_num at h
    exact h
  have e : ENNReal.ofReal (4 * π) = ENNReal.ofReal (2 * π) * 2 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  rw [e, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact mul_le_mul_right (lintegral_mono fun θ => h2 _ _) _

end PlanarASD.Regularity

namespace PlanarASD

open PlanarASD.Regularity

/-- The local maximum principle with the oscillation of `ψ`. -/
theorem LocalMaximum.proof : LocalMaximum.Stmt := by
  set χ₀ : ContDiffBump (0 : Plane) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩ with hχ₀
  have hχ₀c : ContDiff ℝ (⊤ : ℕ∞) χ₀ := χ₀.contDiff
  obtain ⟨G, hG⟩ := (χ₀.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ₀c.continuous_fderiv (by simp))
  set K₀ := 4 * G ^ 2 + 1 with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨24 * Real.sqrt (π * K₀), by positivity, ?_⟩
  intro x ν D ψ w p hν hψc hψ hw hwc hw0 hsub
  set U := Metric.ball x 1 with hUdef
  have hU : IsOpen U := Metric.isOpen_ball
  have hb : Bornology.IsBounded U := Metric.isBounded_ball
  have hxU : x ∈ U := Metric.mem_ball_self one_pos
  have hD : 0 ≤ D := by simpa using hψ x hxU x hxU
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  set I := ∫ y in U, w y ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun y => sq_nonneg _
  have hk1 : 1 ≤ 1 + D / ν := le_add_of_nonneg_right (div_nonneg hD hν.le)
  -- the cutoff
  set χ : Plane → ℝ := fun y => χ₀ (y - x) with hχdef
  have hsupp : Function.support χ ⊆ Metric.closedBall x (3 / 4) := by
    intro y hy
    have h : y - x ∈ Function.support χ₀ := hy
    rw [χ₀.support_eq, mem_ball_zero_iff] at h
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h.le
  have hχ : IsTest U χ :=
    ⟨hχ₀c.comp (contDiff_id.sub contDiff_const),
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (3 / 4)) hsupp,
      (closure_minimal hsupp Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by norm_num))⟩
  have hχG : ∀ y, ‖∇ χ y‖ ≤ G := by
    intro y
    rw [gradient, hχdef, fderiv_comp_sub]
    exact ((InnerProductSpace.toDual ℝ Plane).symm.norm_map _).trans_le (hG _)
  have hcac := caccioppoli (c := ψ x) hU hb hν hD
    (hψc.aestronglyMeasurable measurableSet_ball) (fun y hy => hψ y hy x hxU) hw hw0 hsub hχ
    (fun y => χ₀.nonneg) (fun y => χ₀.le_one) hχG
  -- the energy on the disk of radius one half
  set B := Metric.ball x (1 / 2) with hB
  set μ := volume.restrict B with hμ
  have hBU : B ⊆ U := Metric.ball_subset_ball (by norm_num)
  have hμU : μ ≤ volume.restrict U := Measure.restrict_mono hBU le_rfl
  have hwB : MemLp w 2 μ := hw.memLp.mono_measure hμU
  have hpB : MemLp p 2 μ := hw.gradMemLp.mono_measure hμU
  have iw : Integrable (fun y => w y ^ 2) (volume.restrict U) :=
    (memLp_two_iff_integrable_sq hw.memLp.aestronglyMeasurable).mp hw.memLp
  have ip : Integrable (fun y => ‖p y‖ ^ 2) (volume.restrict U) :=
    (memLp_two_iff_integrable_sq_norm hw.gradMemLp.aestronglyMeasurable).mp hw.gradMemLp
  have h1 : ∫ y in B, ‖w y‖ ^ 2 ≤ I := by
    simp only [Real.norm_eq_abs, sq_abs]
    exact setIntegral_mono_set iw (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hBU)
  have h2 : ∫ y in B, ‖p y‖ ^ 2 ≤ 4 * (1 + D / ν) ^ 2 * G ^ 2 * I := by
    refine le_trans ?_ hcac
    have iχ : Integrable (fun y => χ y ^ 2 * ‖p y‖ ^ 2) (volume.restrict U) := by
      refine ip.mono' (((hχ.contDiff.continuous.pow 2).aestronglyMeasurable).mul
        (hw.gradMemLp.aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ χ₀.nonneg χ₀.le_one)
    have e : ∫ y in B, ‖p y‖ ^ 2 = ∫ y in B, χ y ^ 2 * ‖p y‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have : χ y = 1 := by
        refine χ₀.one_of_mem_closedBall ?_
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        exact (Metric.mem_ball.mp hy).le
      simp only [this, one_pow, one_mul]
    rw [e]
    exact setIntegral_mono_set iχ
      (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Eventually.of_forall hBU)
  have hE : eLpNorm w 2 μ ^ 2 + eLpNorm p 2 μ ^ 2 ≤
      ENNReal.ofReal (K₀ * (1 + D / ν) ^ 2 * I) := by
    rw [sq_eLpNorm_two_eq_ofReal hwB, sq_eLpNorm_two_eq_ofReal hpB,
      ← ENNReal.ofReal_add (integral_nonneg fun y => sq_nonneg _)
        (integral_nonneg fun y => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((add_le_add h1 h2).trans ?_)
    have h3 : I ≤ (1 + D / ν) ^ 2 * I := le_mul_of_one_le_left hI0 (one_le_pow₀ hk1)
    rw [hK₀]
    nlinarith
  -- smooth approximations
  have hcl : Metric.closedBall x (1 / 2) ⊆ U := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨f₀, hf₀, hfu₀, hfp₀⟩ := exists_approx hU hw hcl
  have htm : TendstoInMeasure μ f₀ atTop w :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hfu₀
  obtain ⟨σ, hσ, hae⟩ := htm.exists_seq_tendsto_ae
  set f : ℕ → Plane → ℝ := fun n => f₀ (σ n) with hfdef
  have hf : ∀ n, IsTest U (f n) := fun n => hf₀ (σ n)
  have hfu : Tendsto (fun n => eLpNorm (fun y => f n y - w y) 2 μ) atTop (𝓝 0) :=
    hfu₀.comp hσ.tendsto_atTop
  have hfp : Tendsto (fun n => eLpNorm (fun y => ∇ (f n) y - p y) 2 μ) atTop (𝓝 0) :=
    hfp₀.comp hσ.tendsto_atTop
  have hgc : ∀ n, Continuous (∇ (f n)) := fun n =>
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      ((hf n).contDiff.continuous_fderiv (by simp))
  set g : ℕ → Plane → ℝ≥0∞ := fun n y => ‖f n y‖ₑ ^ 2 + ‖∇ (f n) y‖ₑ ^ 2 with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    ((hf n).contDiff.continuous.enorm.measurable.pow_const 2).add
      ((hgc n).enorm.measurable.pow_const 2)
  set Φ : ℕ → ℝ → ℝ≥0∞ := fun n ρ =>
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * g n (x + ρ • angle θ) with hΦ
  have hcm : ∀ n, Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * g n (x + q.1 • angle q.2) :=
    fun n => measurable_fst.ennreal_ofReal.mul ((hgm n).comp (measurable_const.add
      (measurable_fst.smul (continuous_angle.measurable.comp measurable_snd))))
  have hΦm : ∀ n, Measurable (Φ n) := fun n =>
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioo (-π) π)) (hcm n)
  set Φs : ℝ → ℝ≥0∞ := fun ρ => liminf (fun n => Φ n ρ) atTop with hΦs
  -- Fatou's lemma
  have hFatou : ∫⁻ ρ in Ioo (0 : ℝ) (1 / 2), Φs ρ ≤
      ENNReal.ofReal (K₀ * (1 + D / ν) ^ 2 * I) := by
    refine le_trans ((lintegral_liminf_le hΦm).trans ?_) hE
    have hub : Tendsto (fun n => (eLpNorm (fun y => f n y - w y) 2 μ + eLpNorm w 2 μ) ^ 2 +
        (eLpNorm (fun y => ∇ (f n) y - p y) 2 μ + eLpNorm p 2 μ) ^ 2) atTop
        (𝓝 (eLpNorm w 2 μ ^ 2 + eLpNorm p 2 μ ^ 2)) := by
      have h3 := hfu.add (tendsto_const_nhds (x := eLpNorm w 2 μ))
      have h4 := hfp.add (tendsto_const_nhds (x := eLpNorm p 2 μ))
      rw [zero_add] at h3 h4
      exact (((ENNReal.continuous_pow 2).tendsto _).comp h3).add
        (((ENNReal.continuous_pow 2).tendsto _).comp h4)
    refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq hub.liminf_eq
    refine (lintegral_circles_le (hgm n) x (1 / 2)).trans ?_
    have hfc := (hf n).contDiff.continuous
    rw [hg, lintegral_add_left (hfc.enorm.measurable.pow_const 2),
      ← sq_eLpNorm_two hfc.aestronglyMeasurable,
      ← sq_eLpNorm_two (hgc n).aestronglyMeasurable]
    refine add_le_add (pow_le_pow_left₀ zero_le ?_ 2) (pow_le_pow_left₀ zero_le ?_ 2)
    · refine le_trans (le_of_eq (congrArg (eLpNorm · 2 μ) ?_))
        (eLpNorm_add_le (f := fun y => f n y - w y) (g := w) one_le_two)
      funext y
      rw [Pi.add_apply, sub_add_cancel]
    · refine le_trans (le_of_eq (congrArg (eLpNorm · 2 μ) ?_))
        (eLpNorm_add_le (f := fun y => ∇ (f n) y - p y) (g := p) one_le_two)
      funext y
      rw [Pi.add_apply, sub_add_cancel]
  -- the bound, up to an error
  have key : ∀ ε : ℝ, 0 < ε →
      w x ≤ 24 * Real.sqrt (π * (K₀ * (1 + D / ν) ^ 2 * I + ε)) := by
    intro ε hε
    set E := K₀ * (1 + D / ν) ^ 2 * I + ε with hEdef
    have hE0 : 0 < E := by positivity
    obtain ⟨ρ, hρ, hρE⟩ : ∃ ρ ∈ Ioo (1 / 4 : ℝ) (1 / 2), Φs ρ ≤ ENNReal.ofReal (8 * E) := by
      by_contra h
      push Not at h
      have h3 : ENNReal.ofReal (2 * E) ≤ ∫⁻ ρ in Ioo (1 / 4 : ℝ) (1 / 2), Φs ρ := by
        refine le_trans (le_of_eq ?_)
          (setLIntegral_mono' measurableSet_Ioo fun ρ hρ => (h ρ hρ).le)
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
      have h4 := h3.trans ((lintegral_mono_set
        (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 4))).trans hFatou)
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
      linarith
    have hρ0 : 0 < ρ := lt_trans (by norm_num) hρ.1
    have hfreq : ∃ᶠ n in atTop, Φ n ρ < ENNReal.ofReal (9 * E) :=
      frequently_lt_of_liminf_lt (h := lt_of_le_of_lt hρE
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)))
    set R := Real.sqrt (144 * π * E) with hR
    have hR0 : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hbd : ∃ᶠ n in atTop, ∀ y ∈ Metric.sphere x ρ, f n y < R := by
      refine hfreq.mono fun n hn y hy => ?_
      have hf1 : ContDiff ℝ 1 (f n) := (hf n).contDiff.of_le (by exact_mod_cast le_top)
      have h3 := sq_enorm_le_of_mem_sphere hf1 hρ0.le (hρ.2.le.trans (by norm_num)) hy
      have h4 : ENNReal.ofReal (1 / 4) * ‖f n y‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * π) * Φ n ρ := by
        refine (mul_le_mul_right h3 _).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        simp only [hΦ]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hρ.1.le) _
      have h5 : ENNReal.ofReal (1 / 4) * ‖f n y‖ₑ ^ 2 < ENNReal.ofReal (36 * π * E) := by
        refine h4.trans_lt ?_
        have e : ENNReal.ofReal (36 * π * E) =
            ENNReal.ofReal (4 * π) * ENNReal.ofReal (9 * E) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          ring_nf
        rw [e]
        exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top hn
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_mul (by norm_num), sq_abs,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h5
      exact (le_abs_self _).trans_lt
        (abs_lt_of_sq_lt_sq (by rw [hR, Real.sq_sqrt (by positivity)]; linarith) hR0.le)
    have hwm : AEMeasurable w μ := hwB.aestronglyMeasurable.aemeasurable
    obtain ⟨L, hL, hL0⟩ := exists_null_level hwm (show R < 2 * R by linarith)
    have hle := ae_le_of_circle hU hb hν hw hsub hcl hf hfu hfp hae hρ.2 hL0
      (hbd.mono fun n h y hy => (h y hy).trans hL.1)
    have hxL : w x ≤ L := by
      by_contra h
      rw [not_le] at h
      have h3 : ∀ᶠ y in 𝓝 x, L < w y :=
        (hwc.continuousAt (hU.mem_nhds hxU)).eventually_const_lt h
      obtain ⟨δ, hδ, hsubδ⟩ := Metric.eventually_nhds_iff_ball.mp h3
      set s := min δ ρ with hs
      have hs0 : 0 < s := lt_min hδ hρ0
      have h5 : ∀ᵐ y ∂volume.restrict (Metric.ball x s), False := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Metric.ball_subset_ball (min_le_right δ ρ)) hle,
          ae_restrict_mem (measurableSet_ball (x := x) (ε := s))] with y h6 h7
        exact absurd (hsubδ y (Metric.ball_subset_ball (min_le_left δ ρ) h7)) (not_lt.mpr h6)
      rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h5
      exact (Metric.measure_ball_pos volume x hs0).ne' h5
    have h24 : 2 * R = 24 * Real.sqrt (π * E) := by
      have : R = 12 * Real.sqrt (π * E) := by
        rw [hR, show 144 * π * E = 12 ^ 2 * (π * E) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      rw [this]; ring
    exact hxL.trans (hL.2.le.trans h24.le)
  -- let the error go to zero
  have hlim : Tendsto (fun ε => 24 * Real.sqrt (π * (K₀ * (1 + D / ν) ^ 2 * I + ε))) (𝓝[>] 0)
      (𝓝 (24 * Real.sqrt (π * (K₀ * (1 + D / ν) ^ 2 * I + 0)))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) 0
  have h := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)
  refine h.trans_eq ?_
  rw [add_zero, show π * (K₀ * (1 + D / ν) ^ 2 * I) = π * K₀ * (1 + D / ν) ^ 2 * I by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  ring

end PlanarASD
