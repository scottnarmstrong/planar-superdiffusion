module

public import PlanarASD.Defs.Shells
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Count

/-! # The integral of the kernel of one shell against a square integrable function

For `ShellShift` (proof of Lemma 4.4, Lemma 4.8). For a function `θ ∈ C_c^∞` with values in a normed
space and `g ∈ L²` on the noise of the shell `λ = 3 ^ n u` put
`shellInt ρ θ n g x = ∫ g(u, y) λ ^ ρ θ (x / λ - y) dμ(u) dy`. This function of `x` is smooth, its
derivative is `shellInt (ρ - 1) (fderiv θ) n g`, and the `j`-th derivative is at most
`C 3 ^ ((ρ - j) n) ‖g‖`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Shells

variable {μ : Measure ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kernel `λ ^ ρ θ (x / λ - y)` of the shell `3 ^ n`, with values in `E`. -/
@[expose] noncomputable def vecKernel (ρ : ℝ) (θ : Plane → E) (n : ℤ) (x : Plane) (q : ℝ × Plane) :
    E := scale (n, q) ^ ρ • θ ((scale (n, q))⁻¹ • x - q.2)

/-- The integral of the kernel of one shell against `g`. -/
@[expose] noncomputable def shellInt (μ : Measure ℝ) (ρ : ℝ) (θ : Plane → E) (n : ℤ)
    (g : ℝ × Plane → ℝ) (x : Plane) : E :=
  ∫ q, g q • vecKernel ρ θ n x q ∂μ.prod volume

private theorem measurable_scale_mk (n : ℤ) : Measurable fun q : ℝ × Plane => scale (n, q) := by
  simp only [scale]
  exact measurable_fst.const_mul _

private theorem measurable_point (n : ℤ) (x : Plane) :
    Measurable fun q : ℝ × Plane => (scale (n, q))⁻¹ • x - q.2 :=
  ((measurable_scale_mk n).inv.smul_const x).sub measurable_snd

private theorem aesm_vecKernel {θ : Plane → E} (hθ : Continuous θ) (ρ : ℝ) (n : ℤ) (x : Plane) :
    AEStronglyMeasurable (vecKernel ρ θ n x) (μ.prod volume) :=
  (((measurable_scale_mk n).pow_const ρ).stronglyMeasurable.smul
    (hθ.comp_stronglyMeasurable (measurable_point n x).stronglyMeasurable)).aestronglyMeasurable

private theorem scale_bounds (n : ℤ) {q : ℝ × Plane} (hq : q.1 ∈ Icc (1 / 3 : ℝ) 1) :
    0 < scale (n, q) ∧ (scale (n, q))⁻¹ ≤ 3 * (3 : ℝ) ^ (-n) := by
  have hn : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have h0 : 0 < q.1 := by linarith [hq.1]
  refine ⟨mul_pos hn h0, ?_⟩
  simp only [scale, mul_inv, zpow_neg]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hn.le)
  rw [inv_le_comm₀ h0 (by norm_num)]
  linarith [hq.1]

private theorem scale_rpow_le {M ρ : ℝ} (hρ : |ρ| ≤ M) (n : ℤ) {q : ℝ × Plane}
    (hq : q.1 ∈ Icc (1 / 3 : ℝ) 1) : scale (n, q) ^ ρ ≤ (3 : ℝ) ^ M * (3 : ℝ) ^ (ρ * n) := by
  have hn : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have h0 : 0 < q.1 := by linarith [hq.1]
  have hM : 0 ≤ M := (abs_nonneg _).trans hρ
  have h1 : q.1 ^ ρ ≤ (3 : ℝ) ^ M := by
    rcases le_total 0 ρ with h | h
    · exact (Real.rpow_le_one h0.le hq.2 h).trans (Real.one_le_rpow (by norm_num) hM)
    · calc q.1 ^ ρ ≤ (1 / 3 : ℝ) ^ ρ := Real.rpow_le_rpow_of_nonpos (by norm_num) hq.1 h
        _ = (3 : ℝ) ^ (-ρ) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
        _ ≤ 3 ^ M := Real.rpow_le_rpow_of_exponent_le (by norm_num) ((neg_le_abs ρ).trans hρ)
  have h2 : ((3 : ℝ) ^ n) ^ ρ = (3 : ℝ) ^ (ρ * n) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), mul_comm]
  simp only [scale]
  rw [Real.mul_rpow hn.le h0.le, h2, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

private theorem ae_scale (hμ : IsScaleMeasure μ) [IsFiniteMeasure μ] :
    ∀ᵐ q ∂μ.prod (volume : Measure Plane), q.1 ∈ Icc (1 / 3 : ℝ) 1 := by
  have : ∀ᵐ u ∂μ, u ∈ Icc (1 / 3 : ℝ) 1 := hμ.concentrated
  exact Measure.quasiMeasurePreserving_fst.ae this

omit [NormedSpace ℝ E] in
/-- A continuous function with compact support is bounded and vanishes outside a ball. -/
private theorem exists_bounds {θ : Plane → E} (h1 : Continuous θ) (h2 : HasCompactSupport θ) :
    ∃ c r : ℝ, 0 ≤ c ∧ (∀ x, ‖θ x‖ ≤ c) ∧ ∀ x, r < ‖x‖ → θ x = 0 := by
  obtain ⟨c, hc⟩ := h2.exists_bound_of_continuous h1
  obtain ⟨r, hr⟩ := h2.isCompact.isBounded.subset_closedBall (0 : Plane)
  refine ⟨c, r, (norm_nonneg _).trans (hc 0), hc, fun x hx => image_eq_zero_of_notMem_tsupport
    fun h => hx.not_ge (mem_closedBall_zero_iff.1 (hr h))⟩

/-- The `L²` norm of the kernel of one shell. -/
theorem exists_kernel_bound [IsFiniteMeasure μ] (hμ : IsScaleMeasure μ) {θ : Plane → E}
    (h1 : Continuous θ) (h2 : HasCompactSupport θ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, |ρ| ≤ M → ∀ (n : ℤ) (x : Plane),
      eLpNorm (vecKernel ρ θ n x) 2 (μ.prod volume) ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (ρ * n)) := by
  obtain ⟨c, r, hc0, hc, hr⟩ := exists_bounds h1 h2
  let V : ℝ≥0∞ := μ univ * volume (Metric.closedBall (0 : Plane) r)
  have hV : V ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne
  refine ⟨3 ^ M * c * (V ^ (1 / 2 : ℝ)).toReal, by positivity, fun ρ hρ n x => ?_⟩
  let S : Set (ℝ × Plane) := {q | ‖(scale (n, q))⁻¹ • x - q.2‖ ≤ r}
  have hS : MeasurableSet S := measurableSet_le (measurable_point n x).norm measurable_const
  have hVS : (μ.prod volume) S ≤ V := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ u, volume (Prod.mk u ⁻¹' S) ∂μ
        ≤ ∫⁻ _, volume (Metric.closedBall (0 : Plane) r) ∂μ := by
          refine lintegral_mono fun u => ?_
          rw [← Measure.addHaar_closedBall_center volume ((scale (n, u, (0 : Plane)))⁻¹ • x) r]
          refine measure_mono fun y hy => ?_
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
          exact hy
      _ = V := by rw [lintegral_const, mul_comm]
  have hb : ∀ᵐ q ∂μ.prod (volume : Measure Plane), ‖vecKernel ρ θ n x q‖ ≤
      ‖S.indicator (fun _ => 3 ^ M * 3 ^ (ρ * n) * c) q‖ := by
    filter_upwards [ae_scale hμ] with q hq
    by_cases h : q ∈ S
    · rw [indicator_of_mem h, Real.norm_of_nonneg (by positivity), vecKernel, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (scale_bounds n hq).1.le _)]
      exact mul_le_mul (scale_rpow_le hρ n hq) (hc _) (norm_nonneg _) (by positivity)
    · rw [vecKernel, hr _ (not_le.1 h), smul_zero, norm_zero]
      exact norm_nonneg _
  refine (eLpNorm_mono_ae (aesm_vecKernel h1 ρ n x) hb).trans ?_
  refine (eLpNorm_indicator_const_le _ _ hS.nullMeasurableSet).trans ?_
  rw [Real.enorm_of_nonneg (by positivity)]
  calc ENNReal.ofReal (3 ^ M * 3 ^ (ρ * n) * c) * (μ.prod volume) S ^ (1 / (2 : ℝ≥0∞).toReal)
      ≤ ENNReal.ofReal (3 ^ M * 3 ^ (ρ * n) * c) * V ^ (1 / 2 : ℝ) := by
        simp only [ENNReal.toReal_ofNat]; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV),
          ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1; ring

/-- The noise of one shell. -/
theorem restrict_shell (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℤ) :
    (noiseMeasure μ).restrict (shells {n}) =
    (μ.prod (volume : Measure Plane)).map (Prod.mk n) := by
  have : shells {n} = ({n} : Set ℤ) ×ˢ (univ : Set (ℝ × Plane)) := by
    ext p; simp [shells]
  rw [this, noiseMeasure, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_singleton, Measure.count_singleton, one_smul, Measure.dirac_prod]

variable [IsFiniteMeasure μ] {g : ℝ × Plane → ℝ}

theorem memLp_vecKernel (hμ : IsScaleMeasure μ) {θ : Plane → E}
    (h1 : Continuous θ) (h2 : HasCompactSupport θ) (ρ : ℝ) (n : ℤ) (x : Plane) :
    MemLp (vecKernel ρ θ n x) 2 (μ.prod volume) := by
  obtain ⟨C, -, h⟩ := exists_kernel_bound hμ h1 h2 |ρ|
  exact (h ρ le_rfl n x).trans_lt ENNReal.ofReal_lt_top

theorem integrable_shellInt (hμ : IsScaleMeasure μ) (hg : MemLp g 2 (μ.prod volume))
    {θ : Plane → E} (h1 : Continuous θ) (h2 : HasCompactSupport θ) (ρ : ℝ) (n : ℤ) (x : Plane) :
    Integrable (fun q => g q • vecKernel ρ θ n x q) (μ.prod volume) :=
  memLp_one_iff_integrable.1 (MemLp.smul hg (memLp_vecKernel hμ h1 h2 ρ n x))

/-- The size of the integral of one shell. -/
theorem exists_shellInt_bound (hμ : IsScaleMeasure μ) {θ : Plane → E}
    (h1 : Continuous θ) (h2 : HasCompactSupport θ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, |ρ| ≤ M → ∀ (n : ℤ) (g : ℝ × Plane → ℝ),
      MemLp g 2 (μ.prod volume) → ∀ x : Plane,
      ‖shellInt μ ρ θ n g x‖ ≤
        C * (3 : ℝ) ^ (ρ * n) * (eLpNorm g 2 (μ.prod volume)).toReal := by
  obtain ⟨C, hC, h⟩ := exists_kernel_bound hμ h1 h2 M
  refine ⟨C, hC, fun ρ hρ n g hg x => ?_⟩
  have h3 : ‖shellInt μ ρ θ n g x‖ₑ ≤ eLpNorm g 2 (μ.prod volume) *
      ENNReal.ofReal (C * (3 : ℝ) ^ (ρ * n)) := by
    have hK := memLp_vecKernel hμ h1 h2 ρ n x
    calc ‖shellInt μ ρ θ n g x‖ₑ ≤ ∫⁻ q, ‖g q • vecKernel ρ θ n x q‖ₑ ∂μ.prod volume :=
          enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (g • vecKernel ρ θ n x) 1 (μ.prod volume) := by
          rw [eLpNorm_one_eq_lintegral_enorm
            (hg.aestronglyMeasurable.smul hK.aestronglyMeasurable)]
          rfl
      _ ≤ eLpNorm g 2 (μ.prod volume) * eLpNorm (vecKernel ρ θ n x) 2 (μ.prod volume) :=
          eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable hK.aestronglyMeasurable
      _ ≤ _ := by gcongr; exact h ρ hρ n x
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.ne ENNReal.ofReal_ne_top) h3
  rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm] at h4

/-- The derivative of the integral of one shell. -/
theorem hasFDerivAt_shellInt (hμ : IsScaleMeasure μ) (hg : MemLp g 2 (μ.prod volume))
    {θ : Plane → E} (h1 : ContDiff ℝ (⊤ : ℕ∞) θ) (h2 : HasCompactSupport θ) (ρ : ℝ) (n : ℤ)
    (x : Plane) :
    HasFDerivAt (shellInt μ ρ θ n g) (shellInt μ (ρ - 1) (fderiv ℝ θ) n g x) x := by
  have c1 : Continuous (fderiv ℝ θ) := h1.continuous_fderiv (by simp)
  obtain ⟨c, r, hc0, hc, hr⟩ := exists_bounds c1 (h2.fderiv ℝ)
  let a : ℝ := 3 ^ |ρ - 1| * 3 ^ ((ρ - 1) * n) * c
  let R : ℝ := r + 3 * (3 : ℝ) ^ (-n) * (‖x‖ + 1)
  let S : Set (ℝ × Plane) := univ ×ˢ Metric.closedBall 0 R
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_closedBall
  have hSf : (μ.prod volume) S ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun q => ‖g q‖ * S.indicator (fun _ => a) q)
    (F' := fun x q => g q • vecKernel (ρ - 1) (fderiv ℝ θ) n x q)
    (Metric.ball_mem_nhds x one_pos)
    (.of_forall fun y => hg.aestronglyMeasurable.smul (aesm_vecKernel h1.continuous ρ n y))
    (integrable_shellInt hμ hg h1.continuous h2 ρ n x)
    (hg.aestronglyMeasurable.smul (aesm_vecKernel c1 (ρ - 1) n x)) ?_
    (hg.norm.integrable_mul (memLp_indicator_const 2 hS a (Or.inr hSf))) ?_
  · filter_upwards [ae_scale hμ] with q hq y hy
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases h : q ∈ S
    · rw [indicator_of_mem h, vecKernel, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (scale_bounds n hq).1.le _)]
      exact mul_le_mul (scale_rpow_le le_rfl n hq) (hc _) (norm_nonneg _) (by positivity)
    · rw [indicator_of_notMem h, vecKernel, hr, smul_zero, norm_zero]
      have hq2 : R < ‖q.2‖ := by
        by_contra h'
        exact h ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 h')⟩
      have hy' : ‖y‖ ≤ ‖x‖ + 1 := by
        have := norm_le_norm_add_norm_sub' y x
        have := mem_ball_iff_norm.1 hy
        linarith
      have h3 : ‖(scale (n, q))⁻¹ • y‖ ≤ 3 * (3 : ℝ) ^ (-n) * (‖x‖ + 1) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (scale_bounds n hq).1.le)]
        exact mul_le_mul (scale_bounds n hq).2 hy' (norm_nonneg _) (by positivity)
      have h4 := norm_sub_norm_le q.2 ((scale (n, q))⁻¹ • y)
      rw [norm_sub_rev] at h4
      linarith
  · filter_upwards [ae_scale hμ] with q hq y _
    have hs := (scale_bounds n hq).1
    have hd : HasFDerivAt (fun y : Plane => (scale (n, q))⁻¹ • y - q.2)
        ((scale (n, q))⁻¹ • ContinuousLinearMap.id ℝ Plane) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).fun_const_smul (scale (n, q))⁻¹).sub_const q.2
    have := ((((h1.differentiable (by simp)) _).hasFDerivAt.comp y hd).const_smul
      (scale (n, q) ^ ρ)).const_smul (g q)
    refine this.congr_fderiv ?_
    rw [vecKernel, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      Real.rpow_sub_one hs.ne', div_eq_mul_inv, smul_smul (scale (n, q) ^ ρ)]

theorem fderiv_shellInt (hμ : IsScaleMeasure μ) (hg : MemLp g 2 (μ.prod volume))
    {θ : Plane → E} (h1 : ContDiff ℝ (⊤ : ℕ∞) θ) (h2 : HasCompactSupport θ) (ρ : ℝ) (n : ℤ) :
    fderiv ℝ (shellInt μ ρ θ n g) = shellInt μ (ρ - 1) (fderiv ℝ θ) n g :=
  funext fun x => (hasFDerivAt_shellInt hμ hg h1 h2 ρ n x).fderiv

/-- The integral of one shell is smooth. -/
theorem contDiff_shellInt (hμ : IsScaleMeasure μ) (hg : MemLp g 2 (μ.prod volume)) (n : ℤ)
    (j : ℕ) : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : Plane → E),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → ∀ ρ : ℝ,
      ContDiff ℝ j (shellInt μ ρ θ n g) := by
  induction j with
  | zero =>
    intro E _ _ θ h1 h2 ρ
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
      (hasFDerivAt_shellInt hμ hg h1 h2 ρ n x).continuousAt)
  | succ j ih =>
    intro E _ _ θ h1 h2 ρ
    push_cast
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_shellInt hμ hg h1 h2 ρ n x).differentiableAt, by simp, ?_⟩
    rw [fderiv_shellInt hμ hg h1 h2]
    exact ih _ _ (h1.fderiv_right (by simp)) (h2.fderiv ℝ) _

/-- The size of the derivatives of the integral of one shell. -/
theorem exists_iteratedFDeriv_bound (hμ : IsScaleMeasure μ) (j : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : Plane → E),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → ∀ M : ℝ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, |ρ| ≤ M → ∀ (n : ℤ) (g : ℝ × Plane → ℝ),
        MemLp g 2 (μ.prod volume) → ∀ x : Plane,
        ‖iteratedFDeriv ℝ j (shellInt μ ρ θ n g) x‖ ≤
          C * (3 : ℝ) ^ ((ρ - j) * n) * (eLpNorm g 2 (μ.prod volume)).toReal := by
  induction j with
  | zero =>
    intro E _ _ θ h1 h2 M
    simpa using exists_shellInt_bound hμ h1.continuous h2 M
  | succ j ih =>
    intro E _ _ θ h1 h2 M
    obtain ⟨C, hC, h⟩ := ih _ (fderiv ℝ θ) (h1.fderiv_right (by simp)) (h2.fderiv ℝ) (M + 1)
    refine ⟨C, hC, fun ρ hρ n g hg x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_shellInt hμ hg h1 h2]
    have h3 : |ρ - 1| ≤ M + 1 := (abs_sub _ _).trans (by simpa using hρ)
    convert h (ρ - 1) h3 n g hg x using 4
    push_cast; ring

end PlanarASD.Shells
