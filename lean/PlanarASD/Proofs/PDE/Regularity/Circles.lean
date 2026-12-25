module

public import PlanarASD.Proofs.PDE.Regularity.Tools
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! Circles in the plane, for `InteriorModulus.Stmt` and `LocalMaximum.Stmt`: polar coordinates, the
oscillation of a smooth function on a circle, and the maximum principle for a subsolution on a disk
whose boundary values are read on smooth approximations. No absolute continuity on lines is used:
if the approximations stay below `K` on the circle, then `(f - K)₊` cut to the disk is a test
function, and its limit is the test function of the maximum principle. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace Real

namespace PlanarASD.Regularity

/-- The point of the unit circle at the angle `θ`. -/
noncomputable def angle (θ : ℝ) : Plane := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem norm_angle (θ : ℝ) : ‖angle θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [angle, Real.cos_sq_add_sin_sq]

theorem continuous_angle : Continuous angle := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- The circle of radius `ρ` around `x` is covered by the angles in `[-π, π]`. -/
theorem exists_angle {x y : Plane} {ρ : ℝ} (hy : y ∈ Metric.sphere x ρ) :
    ∃ θ ∈ Icc (-π) π, y = x + ρ • angle θ := by
  set L : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm with hL
  set z : ℂ := L (y - x) with hz
  have hzn : ‖z‖ = ρ := by
    rw [hz, L.norm_map, ← dist_eq_norm]
    exact hy
  refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  rw [hzn] at h1 h2
  have hzr : ∀ i : Fin 2, (y - x) i = ![z.re, z.im] i := by
    intro i
    have : y - x = L.symm z := by rw [hz, L.symm_apply_apply]
    rw [this, hL, LinearIsometryEquiv.symm_symm, Complex.orthonormalBasisOneI_repr_apply]
  have : y - x = ρ • angle z.arg := by
    refine PiLp.ext fun i => ?_
    rw [hzr i]
    fin_cases i
    · simp [angle, h1]
    · simp [angle, h2]
  rw [← this, add_sub_cancel]

/-- Polar coordinates around `x`, as an inequality on a disk. -/
theorem lintegral_circles_le {g : Plane → ℝ≥0∞} (hg : Measurable g) (x : Plane) (a : ℝ) :
    ∫⁻ ρ in Ioo 0 a, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * g (x + ρ • angle θ) ≤
      ∫⁻ y in Metric.ball x a, g y := by
  set L : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm with hL
  set h : Plane → ℝ≥0∞ := (Metric.ball x a).indicator g with hh
  have hhm : Measurable h := hg.indicator measurableSet_ball
  set k : ℂ → ℝ≥0∞ := fun z => h (x + L.symm z) with hk
  have hkm : Measurable k := hhm.comp (measurable_const.add L.symm.continuous.measurable)
  have hsymm : ∀ p : ℝ × ℝ, L.symm (Complex.polarCoord.symm p) = p.1 • angle p.2 := by
    intro p
    refine L.injective ?_
    rw [L.apply_symm_apply, Complex.polarCoord_symm_apply, hL,
      ← Complex.orthonormalBasisOneI.sum_repr_symm, Fin.sum_univ_two]
    simp only [angle, Complex.coe_orthonormalBasisOneI, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.real_smul]
    push_cast
    ring
  have e1 : ∫⁻ y in Metric.ball x a, g y = ∫⁻ z, k z := by
    rw [← lintegral_indicator measurableSet_ball, ← hh,
      ← lintegral_add_left_eq_self h x]
    exact ((L.symm.measurePreserving).lintegral_comp
      (hhm.comp (measurable_const_add x))).symm
  have e2 := Complex.lintegral_comp_polarCoord_symm k
  simp only [hk, hsymm, smul_eq_mul] at e2
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * h (x + p.1 • angle p.2) :=
    measurable_fst.ennreal_ofReal.mul (hhm.comp
      (measurable_const.add (measurable_fst.smul (continuous_angle.measurable.comp
        measurable_snd))))
  rw [e1, hk, ← e2, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod _ hm.aemeasurable]
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) a ⊆ Ioi 0))
  refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ => ?_
  refine lintegral_mono fun θ => le_of_eq ?_
  have hmem : x + ρ • angle θ ∈ Metric.ball x a := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_angle, mul_one,
      Real.norm_of_nonneg hρ.1.le]
    exact hρ.2
  rw [hh, indicator_of_mem hmem]

/-- The oscillation of a smooth function on a circle is at most the integral of the gradient. -/
theorem abs_sub_le_of_mem_sphere {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) {x y y' : Plane} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hy : y ∈ Metric.sphere x ρ) (hy' : y' ∈ Metric.sphere x ρ) :
    ENNReal.ofReal |f y - f y'| ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * ‖∇ f (x + ρ • angle θ)‖ₑ := by
  obtain ⟨s, hs, rfl⟩ := exists_angle hy
  obtain ⟨t, ht, rfl⟩ := exists_angle hy'
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg : Continuous fun θ => ∇ f (x + ρ • angle θ) :=
    ((InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (hf.continuous_fderiv (by norm_num))).comp
        (continuous_const.add (continuous_angle.const_smul ρ))
  set d : ℝ → Plane := fun θ => WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] with hd
  have hdn : ∀ θ, ‖d θ‖ = 1 := by
    intro θ
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hd, Real.sin_sq_add_cos_sq]
  have hda : ∀ θ, HasDerivAt angle (d θ) θ := by
    intro θ
    have h : HasDerivAt (fun τ => ![Real.cos τ, Real.sin τ]) ![-Real.sin θ, Real.cos θ] θ := by
      refine hasDerivAt_pi.mpr fun i => ?_
      fin_cases i
      · exact Real.hasDerivAt_cos θ
      · exact Real.hasDerivAt_sin θ
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap
      ).hasFDerivAt.comp_hasDerivAt θ h
  set c : ℝ → ℝ := fun θ => f (x + ρ • angle θ) with hc
  have hcd : ∀ θ, HasDerivAt c (fderiv ℝ f (x + ρ • angle θ) (ρ • d θ)) θ := fun θ =>
    (hfd _).hasFDerivAt.comp_hasDerivAt θ (((hda θ).const_smul ρ).const_add x)
  set G : ℝ → ℝ := fun θ => ρ * ‖∇ f (x + ρ • angle θ)‖ with hG
  have hGc : Continuous G := continuous_const.mul hg.norm
  have hbound : ∀ θ, ‖fderiv ℝ f (x + ρ • angle θ) (ρ • d θ)‖ ≤ G θ := by
    intro θ
    refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    rw [norm_smul, hdn, mul_one, Real.norm_of_nonneg hρ, hG, mul_comm]
    congr 1
    exact ((InnerProductSpace.toDual ℝ Plane).symm.norm_map _).symm
  have hcc : Continuous fun θ => fderiv ℝ f (x + ρ • angle θ) (ρ • d θ) := by
    have hdc : Continuous d := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact Real.continuous_sin.neg
      · exact Real.continuous_cos
    exact ((hf.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_angle.const_smul ρ))).clm_apply (hdc.const_smul ρ)
  have key : |c s - c t| ≤ ∫ θ in Ioo (-π) π, G θ := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hcd θ)
      (hcc.intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    have hsub : uIoc t s ⊆ Ioc (-π) π := by
      rw [uIoc]
      exact Ioc_subset_Ioc (le_min ht.1 hs.1) (max_le ht.2 hs.2)
    have hGi : IntegrableOn G (Ioc (-π) π) := hGc.integrableOn_Ioc
    rw [← integral_Ioc_eq_integral_Ioo]
    refine le_trans ?_ (setIntegral_mono_set hGi
      (Eventually.of_forall fun θ => mul_nonneg hρ (norm_nonneg _))
      (Eventually.of_forall hsub))
    exact setIntegral_mono hcc.norm.integrableOn_uIoc (hGi.mono_set hsub) hbound
  refine (ENNReal.ofReal_le_ofReal key).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hGc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (Eventually.of_forall fun θ => mul_nonneg hρ (norm_nonneg _))]
  refine lintegral_congr fun θ => ?_
  rw [hG, ENNReal.ofReal_mul hρ, ofReal_norm]

/-- The Cauchy-Schwarz inequality for the integral over the angles. -/
theorem sq_lintegral_angle_le {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g) :
    (∫⁻ θ in Ioo (-π) π, g θ) ^ 2 ≤ ENNReal.ofReal (2 * π) * ∫⁻ θ in Ioo (-π) π, g θ ^ 2 := by
  have hpq : Real.HolderConjugate 2 2 := by
    constructor <;> norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (-π) π)) hpq
    (f := fun _ : ℝ => (1 : ℝ≥0∞)) (g := g) aemeasurable_const hg.restrict
  have hroot : ∀ a : ℝ≥0∞, (a ^ ((1 : ℝ) / 2)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  have hvol : volume (Ioo (-π) π) = ENNReal.ofReal (2 * π) := by
    rw [Real.volume_Ioo]; ring_nf
  have e : ∫⁻ θ in Ioo (-π) π, ((fun _ : ℝ => (1 : ℝ≥0∞)) * g) θ = ∫⁻ θ in Ioo (-π) π, g θ :=
    lintegral_congr fun θ => by simp
  have e1 : ∫⁻ _ in Ioo (-π) π, (1 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (2 * π) := by
    simp [hvol]
  have e2 : ∫⁻ θ in Ioo (-π) π, g θ ^ (2 : ℝ) = ∫⁻ θ in Ioo (-π) π, g θ ^ 2 :=
    lintegral_congr fun θ => ENNReal.rpow_two _
  rw [e, e1, e2] at h
  refine (pow_le_pow_left₀ zero_le h 2).trans_eq ?_
  rw [mul_pow, hroot, hroot]

/-- Between any two numbers there is a level which the function takes on a null set only. -/
theorem exists_null_level {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {u : α → ℝ} (hu : AEMeasurable u μ) {c d : ℝ} (h : c < d) :
    ∃ K ∈ Ioo c d, μ {y | u y = K} = 0 := by
  have hc : {t : ℝ | 0 < μ {y | u y = t}}.Countable :=
    Measure.countable_meas_level_set_pos₀ hu.nullMeasurable
  obtain ⟨K, hK, h1, h2⟩ :=
    (Set.Countable.dense_compl ℝ (s := {t : ℝ | 0 < μ {y | u y = t}}) hc).exists_between h
  exact ⟨K, ⟨h1, h2⟩, nonpos_iff_eq_zero.mp (not_lt.mp hK)⟩

/-- The square of the norm of `L²` as a lower integral. -/
theorem sq_eLpNorm_two {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num) hf
  have e : ((2 : NNReal) : ℝ≥0∞) = 2 := rfl
  simpa [e, ENNReal.rpow_two] using h

/-- The square of the norm of `L²` as an integral. -/
theorem sq_eLpNorm_two_eq_ofReal {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [sq_eLpNorm_two hf.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Dominated convergence for the norm of `L²`. -/
private theorem tendsto_eLpNorm_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : MemLp g 2 μ)
    (hfg : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖g x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hsq : ∀ n, eLpNorm (f n) 2 μ ^ 2 = ∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ := fun n =>
    sq_eLpNorm_two (hf n)
  have hfin : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ ≠ ∞ := by
    rw [← sq_eLpNorm_two hg.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hg.ne
  have key : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n x => ‖f n x‖ₑ ^ 2) (f := fun _ => 0) (fun x => ‖g x‖ₑ ^ 2)
      (fun n => (hf n).enorm.pow_const 2)
      (fun n => (hfg n).mono fun x hx =>
        pow_le_pow_left₀ zero_le (enorm_le_iff_norm_le.mpr hx) 2)
      hfin (hlim.mono fun x hx => by
        have := (ENNReal.continuous_pow 2).tendsto _ |>.comp (continuous_enorm.tendsto 0 |>.comp hx)
        simpa [Function.comp_def] using this)
    simpa using h
  have h := (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).tendsto 0 |>.comp key
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply, ← hsq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- The maximum principle on a disk, with the boundary values read on smooth approximations: if
they stay below `K` on the circle infinitely often, then `u ≤ K` almost everywhere in the disk. -/
theorem ae_le_of_circle {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) {ν : ℝ}
    (hν : 0 < ν) {ψ u : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 U u p)
    (hsub : ∀ w r, IsH10 U w r → 0 ≤ᵐ[volume.restrict U] w →
      ∫ y in U, ⟪flux ν ψ p y, r y⟫ ≤ 0)
    {x : Plane} {a : ℝ} (hxa : Metric.closedBall x a ⊆ U) {f : ℕ → Plane → ℝ}
    (hf : ∀ n, IsTest U (f n))
    (hfu : Tendsto (fun n => eLpNorm (fun y => f n y - u y) 2
      (volume.restrict (Metric.ball x a))) atTop (𝓝 0))
    (hfp : Tendsto (fun n => eLpNorm (fun y => ∇ (f n) y - p y) 2
      (volume.restrict (Metric.ball x a))) atTop (𝓝 0))
    (hae : ∀ᵐ y ∂volume.restrict (Metric.ball x a), Tendsto (fun n => f n y) atTop (𝓝 (u y)))
    {ρ : ℝ} (hρa : ρ < a) {K : ℝ}
    (hK : volume.restrict (Metric.ball x a) {y | u y = K} = 0)
    (hfreq : ∃ᶠ n in atTop, ∀ y ∈ Metric.sphere x ρ, f n y < K) :
    ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), u y ≤ K := by
  obtain ⟨φ, hφ, hφK⟩ := extraction_of_frequently_atTop hfreq
  have hφt := hφ.tendsto_atTop
  obtain ⟨F, hF, hF0, hFd0, hFd1, hFmax, C, hC0, hC⟩ := exists_smoothPos
  set B := Metric.ball x ρ with hB
  set A := Metric.ball x a with hA
  have hBA : B ⊆ A := Metric.ball_subset_ball hρa.le
  have hAU : A ⊆ U := Metric.ball_subset_closedBall.trans hxa
  have hBU : B ⊆ U := hBA.trans hAU
  have hcBU : Metric.closedBall x ρ ⊆ U := (Metric.closedBall_subset_closedBall hρa.le).trans hxa
  have hμBA : volume.restrict B ≤ volume.restrict A := Measure.restrict_mono hBA le_rfl
  have hμAU : volume.restrict A ≤ volume.restrict U := Measure.restrict_mono hAU le_rfl
  have hμBU : volume.restrict B ≤ volume.restrict U := hμBA.trans hμAU
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδ
  have hδ0 : ∀ k, 0 < δ k := fun k => by positivity
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set S : ℕ → ℝ → ℝ := fun k t => δ k * F ((t - K) / δ k) with hS
  have hSsm : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (S k) := fun k =>
    contDiff_const.mul (hF.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hSd : ∀ k t, HasDerivAt (S k) (deriv F ((t - K) / δ k)) t := by
    intro k t
    have h := (((hF.differentiable (by simp)) _).hasDerivAt.comp t
      (((hasDerivAt_id t).sub_const K).div_const (δ k))).const_mul (δ k)
    refine h.congr_deriv ?_
    have := (hδ0 k).ne'
    simp only [id_eq]
    field_simp
  have hS0 : ∀ k t, t ≤ K → S k t = 0 := fun k t ht => by
    simp only [hS]
    rw [hF0 _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (hδ0 k).le), mul_zero]
  set g : ℕ → Plane → ℝ := fun k y => S k (f (φ k) y) with hg
  have hgsm : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k) := fun k => (hSsm k).comp (hf (φ k)).contDiff
  set W : ℕ → Plane → ℝ := fun k => B.indicator (g k) with hW
  -- near the circle the functions vanish
  have hnear : ∀ k, ∀ y ∈ Metric.sphere x ρ, g k =ᶠ[𝓝 y] 0 := by
    intro k y hy
    have h : ∀ᶠ z in 𝓝 y, f (φ k) z < K :=
      (hf (φ k)).contDiff.continuous.continuousAt.eventually_lt_const (hφK k y hy)
    exact h.mono fun z hz => hS0 k _ hz.le
  have hWev : ∀ k y, y ∉ B → W k =ᶠ[𝓝 y] 0 := by
    intro k y hy
    rcases eq_or_lt_of_le (not_lt.mp fun h => hy (Metric.mem_ball.mpr h)) with h | h
    · refine (hnear k y h.symm).mono fun z hz => ?_
      by_cases hzB : z ∈ B
      · simp only [hW, indicator_of_mem hzB, hz]
      · simp only [hW, indicator_of_notMem hzB, Pi.zero_apply]
    · have : ∀ᶠ z in 𝓝 y, ρ < dist z x :=
        (continuous_id.dist continuous_const).continuousAt.eventually_const_lt h
      refine this.mono fun z hz => ?_
      have hzB : z ∉ B := fun hzB => not_lt.mpr hz.le (Metric.mem_ball.mp hzB)
      simp only [hW, indicator_of_notMem hzB, Pi.zero_apply]
  have hWin : ∀ k, ∀ y ∈ B, W k =ᶠ[𝓝 y] g k := fun k y hy =>
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => indicator_of_mem hz _
  have hWtest : ∀ k, IsTest U (W k) := by
    intro k
    have hsupp : Function.support (W k) ⊆ Metric.closedBall x ρ := fun y hy =>
      Metric.ball_subset_closedBall (mem_of_indicator_ne_zero hy)
    refine ⟨contDiff_iff_contDiffAt.mpr fun y => ?_,
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ρ) hsupp,
      (closure_minimal hsupp Metric.isClosed_closedBall).trans hcBU⟩
    by_cases hy : y ∈ B
    · exact (hgsm k).contDiffAt.congr_of_eventuallyEq (hWin k y hy)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hWev k y hy)
  have hgrad : ∀ k y, ∇ (W k) y =
      B.indicator (fun y => deriv F ((f (φ k) y - K) / δ k) • ∇ (f (φ k)) y) y := by
    intro k y
    by_cases hy : y ∈ B
    · have hfd : DifferentiableAt ℝ (f (φ k)) y :=
        (hf (φ k)).contDiff.differentiable (by simp) y
      have h : HasFDerivAt (g k)
          (deriv F ((f (φ k) y - K) / δ k) • fderiv ℝ (f (φ k)) y) y :=
        (hSd k _).comp_hasFDerivAt y hfd.hasFDerivAt
      rw [indicator_of_mem hy, gradient, (hWin k y hy).fderiv_eq, h.fderiv, map_smul]
      rfl
    · rw [indicator_of_notMem hy, gradient, (hWev k y hy).fderiv_eq]
      simp
  -- the limit
  set w : Plane → ℝ := B.indicator fun y => max (u y - K) 0 with hw
  set r : Plane → Plane := B.indicator ({y | K < u y}.indicator p) with hr
  have hpos := isH1_posPart hU hb hu K
  have hwm : MemLp w 2 (volume.restrict U) := hpos.memLp.indicator measurableSet_ball
  have hrm : MemLp r 2 (volume.restrict U) := hpos.gradMemLp.indicator measurableSet_ball
  -- norms of functions supported in the disk
  have hnorm : ∀ {E : Type} [NormedAddCommGroup E] (h : Plane → E),
      eLpNorm (B.indicator h) 2 (volume.restrict U) = eLpNorm h 2 (volume.restrict B) := by
    intro E _ h
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hBU]
  have humB : AEStronglyMeasurable u (volume.restrict B) :=
    hu.memLp.aestronglyMeasurable.mono_measure hμBU
  have hpmB : AEStronglyMeasurable p (volume.restrict B) :=
    hu.gradMemLp.aestronglyMeasurable.mono_measure hμBU
  have hfuB : Tendsto (fun k => eLpNorm (fun y => f (φ k) y - u y) 2 (volume.restrict B))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfu.comp hφt)
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ hμBA
  have hfpB : Tendsto (fun k => eLpNorm (fun y => ∇ (f (φ k)) y - p y) 2 (volume.restrict B))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfp.comp hφt)
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ hμBA
  have hWw : Tendsto (fun k => eLpNorm (fun y => W k y - w y) 2 (volume.restrict U))
      atTop (𝓝 0) := by
    have e : ∀ k, (fun y => W k y - w y) =
        B.indicator fun y => g k y - max (u y - K) 0 := fun k =>
      funext fun y => (congrFun (indicator_sub B (g k) fun y => max (u y - K) 0) y).symm
    simp only [e, hnorm]
    have h1 : Tendsto (fun k => eLpNorm (fun _ : Plane => δ k) 2 (volume.restrict B))
        atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_dominated (g := fun _ => (1 : ℝ))
        (fun _ => aestronglyMeasurable_const) (memLp_const 1) (fun k => ?_)
        (Eventually.of_forall fun _ => hδt)
      refine Eventually.of_forall fun _ => ?_
      rw [Real.norm_of_nonneg (hδ0 k).le, norm_one]
      exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)
    have h2 := h1.add hfuB
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun k => ?_
    have hgm : AEStronglyMeasurable (fun y => g k y - max (u y - K) 0) (volume.restrict B) :=
      (hgsm k).continuous.aestronglyMeasurable.sub
        ((continuous_id.max continuous_const).comp_aestronglyMeasurable
          (humB.sub aestronglyMeasurable_const))
    have hdm : AEStronglyMeasurable (fun y => f (φ k) y - u y) (volume.restrict B) :=
      (hf (φ k)).contDiff.continuous.aestronglyMeasurable.sub humB
    refine le_trans ?_ (eLpNorm_add_le (p := 2) (μ := volume.restrict B)
      (f := fun _ => δ k) (g := fun y => ‖f (φ k) y - u y‖) one_le_two)
      |>.trans_eq (congrArg _ (eLpNorm_norm _ hdm))
    refine eLpNorm_mono_ae hgm (Eventually.of_forall fun y => ?_)
    have h1 := hFmax (δ k) (f (φ k) y - K) (hδ0 k)
    have h2 := abs_max_sub_max_le_abs (f (φ k) y - K) (u y - K) 0
    rw [sub_sub_sub_cancel_right] at h2
    have h3 := abs_sub_le (g k y) (max (f (φ k) y - K) 0) (max (u y - K) 0)
    rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_of_nonneg
      (add_nonneg (hδ0 k).le (norm_nonneg _)), Real.norm_eq_abs]
    exact h3.trans (add_le_add h1 h2)
  have hWr : Tendsto (fun k => eLpNorm (fun y => ∇ (W k) y - r y) 2 (volume.restrict U))
      atTop (𝓝 0) := by
    set d : ℕ → Plane → ℝ := fun k y => deriv F ((f (φ k) y - K) / δ k) with hd
    set d₀ : Plane → ℝ := {y | K < u y}.indicator fun _ => 1 with hd₀
    have e : ∀ k, (fun y => ∇ (W k) y - r y) =
        B.indicator fun y => d k y • ∇ (f (φ k)) y - {y | K < u y}.indicator p y := fun k =>
      funext fun y => by
        rw [hgrad]
        exact (congrFun (indicator_sub B
          (fun y => deriv F ((f (φ k) y - K) / δ k) • ∇ (f (φ k)) y)
          ({y | K < u y}.indicator p)) y).symm
    simp only [e, hnorm]
    have hdc : ∀ k, Continuous (d k) := fun k =>
      (hF.continuous_deriv (by simp)).comp
        (((hf (φ k)).contDiff.continuous.sub continuous_const).div_const _)
    have hgc : ∀ k, Continuous (∇ (f (φ k))) := fun k =>
      (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
        ((hf (φ k)).contDiff.continuous_fderiv (by simp))
    have hset : NullMeasurableSet {y | K < u y} (volume.restrict B) :=
      nullMeasurableSet_lt aemeasurable_const humB.aemeasurable
    have hd₀m : AEStronglyMeasurable d₀ (volume.restrict B) :=
      aestronglyMeasurable_const.indicator₀ hset
    set e₂ : ℕ → Plane → ℝ := fun k y => (d k y - d₀ y) * ‖p y‖ with he₂
    have he₂m : ∀ k, AEStronglyMeasurable (e₂ k) (volume.restrict B) := fun k =>
      ((hdc k).aestronglyMeasurable.sub hd₀m).mul hpmB.norm
    have hKB : ∀ᵐ y ∂volume.restrict B, u y ≠ K := by
      refine ae_mono hμBA (ae_iff.mpr ?_)
      simpa only [ne_eq, not_not] using hK
    have h2 : Tendsto (fun k => eLpNorm (e₂ k) 2 (volume.restrict B)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_dominated (g := fun y => (C + 1) * ‖p y‖) he₂m
        ((hu.gradMemLp.mono_measure hμBU).norm.const_mul _)
        (fun k => Eventually.of_forall fun y => ?_) ?_
      · rw [he₂, norm_mul, norm_mul, norm_norm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (norm_sub_le _ _).trans ?_
        rw [Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ C + 1)]
        refine add_le_add (by rw [Real.norm_eq_abs]; exact hC _) ?_
        rw [hd₀]
        exact (norm_indicator_le_norm_self _ _).trans_eq norm_one
      · filter_upwards [ae_mono hμBA hae, hKB] with y hy hyK
        have hyφ := hy.comp hφt
        have hlim : Tendsto (fun k => d k y) atTop (𝓝 (d₀ y)) := by
          rcases lt_or_gt_of_ne hyK with h | h
          · rw [hd₀, indicator_of_notMem (show y ∉ {y | K < u y} from not_lt.mpr h.le)]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hyφ.eventually_lt_const h] with k hk
            exact (hFd0 _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk.le)
              (hδ0 k).le)).symm
          · rw [hd₀, indicator_of_mem (show y ∈ {y | K < u y} from h)]
            refine tendsto_const_nhds.congr' ?_
            have hm : K < (K + u y) / 2 := by linarith
            filter_upwards [hyφ.eventually_const_lt (show (K + u y) / 2 < u y by linarith),
              hδt.eventually_lt_const (show 0 < (K + u y) / 2 - K by linarith)] with k hk hk'
            simp only [Function.comp_apply] at hk
            exact (hFd1 _ ((one_lt_div (hδ0 k)).mpr (by linarith))).symm
        have := (hlim.sub_const (d₀ y)).mul_const ‖p y‖
        simpa only [sub_self, zero_mul] using this
    have h3 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hfpB
      (Or.inr ENNReal.ofReal_ne_top)).add h2
    rw [mul_zero, add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun k => ?_
    have hdm : AEStronglyMeasurable (fun y => ∇ (f (φ k)) y - p y) (volume.restrict B) :=
      (hgc k).aestronglyMeasurable.sub hpmB
    have hm : AEStronglyMeasurable
        (fun y => d k y • ∇ (f (φ k)) y - {y | K < u y}.indicator p y) (volume.restrict B) :=
      ((hdc k).aestronglyMeasurable.smul (hgc k).aestronglyMeasurable).sub
        (hpmB.indicator₀ hset)
    have hs : eLpNorm (fun y => C * ‖∇ (f (φ k)) y - p y‖) 2 (volume.restrict B) =
        ENNReal.ofReal C * eLpNorm (fun y => ∇ (f (φ k)) y - p y) 2 (volume.restrict B) := by
      have h := eLpNorm_const_smul C (fun y => ‖∇ (f (φ k)) y - p y‖) 2 (volume.restrict B)
      rw [eLpNorm_norm _ hdm, Real.enorm_of_nonneg hC0] at h
      exact h
    have he₂' : eLpNorm (fun y => ‖e₂ k y‖) 2 (volume.restrict B) =
        eLpNorm (e₂ k) 2 (volume.restrict B) := eLpNorm_norm _ (he₂m k)
    rw [← hs, ← he₂']
    refine le_trans ?_ (eLpNorm_add_le (p := 2) (μ := volume.restrict B)
      (f := fun y => C * ‖∇ (f (φ k)) y - p y‖) (g := fun y => ‖e₂ k y‖) one_le_two)
    refine eLpNorm_mono_ae hm (Eventually.of_forall fun y => ?_)
    have e1 : d k y • ∇ (f (φ k)) y - {y | K < u y}.indicator p y =
        d k y • (∇ (f (φ k)) y - p y) + (d k y - d₀ y) • p y := by
      have : {y | K < u y}.indicator p y = d₀ y • p y := by
        by_cases hy : y ∈ {y | K < u y}
        · rw [indicator_of_mem hy, hd₀, indicator_of_mem hy, one_smul]
        · rw [indicator_of_notMem hy, hd₀, indicator_of_notMem hy, zero_smul]
      rw [this, smul_sub, sub_smul]
      abel
    rw [e1, Pi.add_apply, Real.norm_of_nonneg
      (add_nonneg (mul_nonneg hC0 (norm_nonneg _)) (norm_nonneg _))]
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · rw [he₂, norm_smul, norm_mul, norm_norm]
  have h10 : IsH10 U w r := IsH10.of_tendsto_test hWtest hwm hrm hWw hWr
  -- the maximum principle
  have h0 : 0 ≤ᵐ[volume.restrict U] w := Eventually.of_forall fun y => by
    simp only [hw, Pi.zero_apply]
    exact indicator_nonneg (fun _ _ => le_max_right _ _) y
  have hle := hsub w r h10 h0
  have hflux : ∀ y, ⟪flux ν ψ p y, r y⟫ = ν * ‖r y‖ ^ 2 := by
    intro y
    have h : r y = 0 ∨ r y = p y := by
      by_cases hyB : y ∈ B
      · by_cases hyK : y ∈ {y | K < u y}
        · right; rw [hr, indicator_of_mem hyB, indicator_of_mem hyK]
        · left; rw [hr, indicator_of_mem hyB, indicator_of_notMem hyK]
      · left; rw [hr, indicator_of_notMem hyB]
    rcases h with h | h
    · rw [h]; simp
    · have hrot : ⟪rot (p y), p y⟫ = 0 := by
        simp only [rot, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [h, flux, inner_add_left, real_inner_smul_left, real_inner_smul_left, hrot, mul_zero,
        add_zero, real_inner_self_eq_norm_sq]
  simp only [hflux] at hle
  have hint : Integrable (fun y => ‖r y‖ ^ 2) (volume.restrict U) :=
    (memLp_two_iff_integrable_sq_norm hrm.aestronglyMeasurable).mp hrm
  rw [integral_const_mul] at hle
  have hz : ∫ y in U, ‖r y‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun y => sq_nonneg _)
    exact nonpos_of_mul_nonpos_right hle hν
  have hr0 : r =ᵐ[volume.restrict U] 0 := by
    refine ((integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) hint).mp hz).mono
      fun y hy => ?_
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hy)
  have hw0 := ae_eq_zero_of_grad hU hb h10 hr0
  filter_upwards [ae_mono hμBU hw0, ae_restrict_mem (measurableSet_ball (x := x) (ε := ρ))]
    with y hy hyB
  rw [hw, indicator_of_mem hyB, Pi.zero_apply] at hy
  exact sub_nonpos.mp (hy ▸ le_max_left (u y - K) 0)

end PlanarASD.Regularity
