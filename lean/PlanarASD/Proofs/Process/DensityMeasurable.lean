module

public import PlanarASD.Statements.Background.Process.DensityAndExit
public import PlanarASD.Statements.Background.Process.Uniqueness
import PlanarASD.Proofs.Process.KilledResolvent
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# The densities depend measurably on the stream, the time and the two points

Proof of `DensityMeasurable.Stmt` (Proposition 12.4). A continuous density is the limit of the
averages of the law over small balls, which are measurable in all parameters. The existence of the
densities is `DiffusionDensity.Stmt`.
-/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace PlanarASD.Process

/-- The upper limit of the averages of the law of `X_t` over balls around `y`. -/
@[expose] noncomputable def ballDensity (Q : Kernel (C(Plane, ℝ) × Plane) Path)
    (q : C(Plane, ℝ) × ℝ × Plane × Plane) : ℝ :=
  (limsup (fun n : ℕ =>
    Q (q.1, q.2.2.1) {ω | ω q.2.1.toNNReal ∈ Metric.ball q.2.2.2 (1 / (n + 1))} /
      volume (Metric.ball q.2.2.2 (1 / (n + 1)))) atTop).toReal

theorem measurable_ballDensity (Q : Kernel (C(Plane, ℝ) × Plane) Path) [IsMarkovKernel Q] :
    Measurable (ballDensity Q) := by
  refine ENNReal.measurable_toReal.comp (Measurable.limsup fun n => Measurable.div ?_ ?_)
  · have hg : Measurable fun q : C(Plane, ℝ) × ℝ × Plane × Plane => (q.1, q.2.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
    set κ : Kernel (C(Plane, ℝ) × ℝ × Plane × Plane) Path := Q.comap _ hg with hκ
    have : IsMarkovKernel κ := by rw [hκ]; infer_instance
    have hs : MeasurableSet {z : (C(Plane, ℝ) × ℝ × Plane × Plane) × Path |
        z.2 z.1.2.1.toNNReal ∈ Metric.ball z.1.2.2.2 (1 / (n + 1))} := by
      have h1 : Measurable fun z : (C(Plane, ℝ) × ℝ × Plane × Plane) × Path =>
          z.2 z.1.2.1.toNNReal :=
        measurable_eval_time.comp
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      have h2 : Measurable fun z : (C(Plane, ℝ) × ℝ × Plane × Plane) × Path => z.1.2.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
      exact measurableSet_lt (h1.dist h2) measurable_const
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) hs
  · have h : (fun q : C(Plane, ℝ) × ℝ × Plane × Plane =>
        volume (Metric.ball q.2.2.2 (1 / (n + 1)))) =
        fun _ => volume (Metric.ball (0 : Plane) (1 / (n + 1))) := by
      funext q
      exact Measure.addHaar_ball_center _ _ _
    rw [h]
    exact measurable_const

/-- A continuous transition density is the limit of the averages over balls. -/
theorem ballDensity_eq {Q : Kernel (C(Plane, ℝ) × Plane) Path} {χ : C(Plane, ℝ)}
    {p : ℝ → Plane → Plane → ℝ} (hp : IsTransitionDensity (streamLaw Q χ) p) {t : ℝ}
    (ht : 0 < t) (x y : Plane) : ballDensity Q (χ, t, x, y) = p t x y := by
  have htn : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
  have hcont : Continuous fun v => p t x v := by
    refine hp.continuousOn.comp_continuous (f := fun v => (t, x, v)) (by fun_prop) fun v => ?_
    exact ⟨ht, mem_univ _⟩
  have h0 : ∀ v, 0 ≤ p t x v := hp.nonneg t ht x
  have hlaw : (Q (χ, x)).map (fun ω => ω t.toNNReal) =
      volume.withDensity fun v => ENNReal.ofReal (p t x v) := by
    have h := hp.law t.toNNReal htn x
    rw [Real.coe_toNNReal t ht.le] at h
    exact h
  have hev : Measurable fun ω : Path => ω t.toNNReal := ContinuousMap.measurable_eval _
  set r : ℕ → ℝ := fun n => 1 / (n + 1) with hr
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have hmass : ∀ n, Q (χ, x) {ω | ω t.toNNReal ∈ Metric.ball y (r n)} =
      ENNReal.ofReal (∫ v in Metric.ball y (r n), p t x v) := by
    intro n
    have h1 := congrArg (fun μ : Measure Plane => μ (Metric.ball y (r n))) hlaw
    rw [Measure.map_apply hev measurableSet_ball,
      withDensity_apply _ measurableSet_ball] at h1
    refine h1.trans (ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall h0)).symm
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall y (r n))).mono_set
      Metric.ball_subset_closedBall
  have havg : Tendsto (fun n => (volume.real (Metric.ball y (r n)))⁻¹ *
      ∫ v in Metric.ball y (r n), p t x v) atTop (𝓝 (p t x y)) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := y)) (ε / 2)
      (half_pos hε)
    have hr' : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr'.eventually_lt_const hδ)
    refine ⟨N, fun n hn => ?_⟩
    set B := Metric.ball y (r n) with hB
    have hvol : 0 < volume.real B :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (hr0 n)).ne' measure_ball_lt_top.ne
    have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
    have hint : IntegrableOn (fun v => p t x v) B :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall y (r n))).mono_set
        Metric.ball_subset_closedBall
    have h2 : ‖∫ v in B, (p t x v - p t x y)‖ ≤ ε / 2 * volume.real B := by
      refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun v hv => ?_
      have h3 := h (show dist v y < δ from (Metric.mem_ball.1 hv).trans (hN n hn))
      rw [dist_eq_norm] at h3
      exact h3.le
    rw [integral_sub hint (integrable_const _), setIntegral_const, smul_eq_mul] at h2
    have h4 : (volume.real B)⁻¹ * (∫ v in B, p t x v) - p t x y =
        (volume.real B)⁻¹ * ((∫ v in B, p t x v) - volume.real B * p t x y) := by
      rw [mul_sub, inv_mul_cancel_left₀ hvol.ne']
    rw [Real.dist_eq, h4, abs_mul, abs_inv, abs_of_pos hvol, inv_mul_lt_iff₀ hvol]
    rw [Real.norm_eq_abs] at h2
    refine h2.trans_lt ?_
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (half_lt_self hε) hvol
  have heq : ∀ n : ℕ, Q (χ, x) {ω | ω t.toNNReal ∈ Metric.ball y (1 / (n + 1))} /
      volume (Metric.ball y (1 / (n + 1))) =
      ENNReal.ofReal ((volume.real (Metric.ball y (r n)))⁻¹ *
        ∫ v in Metric.ball y (r n), p t x v) := by
    intro n
    have hvol : 0 < volume.real (Metric.ball y (r n)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (hr0 n)).ne' measure_ball_lt_top.ne
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hvol.le), ENNReal.ofReal_inv_of_pos hvol,
      measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_comm,
      ← div_eq_mul_inv, ← hmass n]
  have hlim := ENNReal.tendsto_ofReal havg
  simp only [← heq] at hlim
  change (limsup (fun n : ℕ => Q (χ, x) {ω | ω t.toNNReal ∈ Metric.ball y (1 / (n + 1))} /
    volume (Metric.ball y (1 / (n + 1)))) atTop).toReal = p t x y
  rw [hlim.limsup_eq, ENNReal.toReal_ofReal (h0 y)]

end PlanarASD.Process

namespace PlanarASD

open Process

/-- The densities depend measurably on the stream, the time and the points, from their
existence. -/
theorem DensityMeasurable.proof_of (hD : DiffusionDensity.Stmt) : DensityMeasurable.Stmt := by
  intro ν Q hν hQ
  have := hQ.isMarkovKernel
  obtain ⟨_, -, h⟩ := hD
  refine ⟨ballDensity Q, measurable_ballDensity Q, fun ψ hψ => ?_⟩
  obtain ⟨p, hp, -⟩ := h ν ψ (streamLaw Q ψ) hν hψ (hQ.isDiffusion ψ hψ)
  have heq : ∀ t, 0 < t → ∀ x y, ballDensity Q (ψ, t, x, y) = p t x y :=
    fun t ht x y => ballDensity_eq hp ht x y
  refine ⟨?_, fun t ht x y => ?_, fun t ht x => ?_⟩
  · exact hp.continuousOn.congr fun q hq => heq q.1 hq.1 q.2.1 q.2.2
  · rw [heq t ht]
    exact hp.nonneg t ht x y
  · rw [hp.law t ht x]
    simp only [heq (t : ℝ) (NNReal.coe_pos.2 ht)]

end PlanarASD
