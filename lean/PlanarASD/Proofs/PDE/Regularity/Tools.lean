module

public import PlanarASD.Proofs.PDE.Spaces.Facts
public import PlanarASD.Proofs.PDE.Spaces.Basic
public import PlanarASD.Proofs.PDE.Spaces.Product
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Facts on `H¹` and `H¹₀` for `InteriorModulus.Stmt` and `LocalMaximum.Stmt`, from those of
`Proofs/PDE/Spaces`: test functions near a solution on a disk, the positive part of `u - M`,
a function of `H¹₀` with vanishing gradient, a smooth positive part, and `∫ J∇u · ∇w = 0`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Regularity

/-- An `H¹(U)` function is, on a disk whose closure lies in `U`, the limit in `H¹` of test
functions of `U`. -/
theorem exists_approx {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} {p : Plane → Plane}
    (hu : IsH1 U u p) {x : Plane} {a : ℝ} (hxa : Metric.closedBall x a ⊆ U) :
    ∃ f : ℕ → Plane → ℝ, (∀ n, IsTest U (f n)) ∧
      Tendsto (fun n => eLpNorm (fun y => f n y - u y) 2 (volume.restrict (Metric.ball x a)))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun y => ∇ (f n) y - p y) 2 (volume.restrict (Metric.ball x a)))
        atTop (𝓝 0) := by
  obtain ⟨θ, hθ, hθ1⟩ :=
    Spaces.exists_isTest_one_nhds (isCompact_closedBall x a) hU hxa
  obtain ⟨f, hf, h1, h2⟩ := (H1Cutoff.proof U hU u p θ hu hθ).approx
  have hsub : Metric.ball x a ⊆ U := Metric.ball_subset_closedBall.trans hxa
  have hμ : volume.restrict (Metric.ball x a) ≤ volume.restrict U :=
    Measure.restrict_mono hsub le_rfl
  have hone : ∀ y ∈ Metric.ball x a, θ y = 1 ∧ ∇ θ y = 0 := by
    intro y hy
    have h := hθ1 y (Metric.ball_subset_closedBall hy)
    refine ⟨h.self_of_nhds, ?_⟩
    rw [gradient, h.fderiv_eq]
    simp
  have hae := ae_restrict_mem (μ := volume) (measurableSet_ball (x := x) (ε := a))
  refine ⟨f, hf, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    refine (le_of_eq (eLpNorm_congr_ae (hae.mono fun y hy => ?_))).trans (eLpNorm_mono_measure _ hμ)
    simp only [(hone y hy).1, one_mul]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    refine (le_of_eq (eLpNorm_congr_ae (hae.mono fun y hy => ?_))).trans (eLpNorm_mono_measure _ hμ)
    simp only [(hone y hy).1, (hone y hy).2, one_smul, smul_zero, add_zero]

/-- The positive part of `u - M` is in `H¹` of a bounded open set. -/
theorem isH1_posPart {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) {u : Plane → ℝ}
    {p : Plane → Plane} (hu : IsH1 U u p) (M : ℝ) :
    IsH1 U (fun x => max (u x - M) 0) ({x | M < u x}.indicator p) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h := (PositivePart.proof U hU _ _).1 (hu.sub (IsH1.const M))
  have e : {x | 0 < u x - M} = {x | M < u x} := by
    ext x
    exact sub_pos
  simp only [Pi.sub_apply, sub_zero] at h
  rw [e] at h
  exact h

/-- A function of `H¹₀` of a bounded open set whose gradient vanishes is zero. -/
theorem ae_eq_zero_of_grad {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {w : Plane → ℝ} {r : Plane → Plane} (h : IsH10 U w r) (hr : r =ᵐ[volume.restrict U] 0) :
    w =ᵐ[volume.restrict U] 0 := by
  obtain ⟨R, hR, hUR⟩ := Spaces.exists_subset_openSquare hb
  obtain ⟨C, hC, hP⟩ := Poincare.proof
  have hext' := H10Extend.proof U _ hU (Spaces.isOpen_openSquare 0 (2 * R + R))
    (hUR.trans fun x hx i => (hx i).trans_le (by linarith)) w r h
  have h2 := (hP 0 (2 * R + R) (by linarith) _ _).1 hext'
  have hz : U.indicator r =ᵐ[volume] 0 := by
    have := (ae_restrict_iff' hU.measurableSet).mp hr
    filter_upwards [this] with x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, hx hxU]
    · rw [indicator_of_notMem hxU, Pi.zero_apply]
  have h3 : ∫ x in openSquare 0 (2 * R + R), ‖U.indicator r x‖ ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hz] with x hx
    simp [hx]
  rw [h3, mul_zero] at h2
  have hint : Integrable (fun x => U.indicator w x ^ 2)
      (volume.restrict (openSquare 0 (2 * R + R))) := hext'.memLp.integrable_sq
  have h4 : ∫ x in openSquare 0 (2 * R + R), U.indicator w x ^ 2 = 0 :=
    le_antisymm h2 (integral_nonneg fun x => sq_nonneg _)
  have h5 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).mp h4
  have hsub : U ⊆ openSquare 0 (2 * R + R) :=
    hUR.trans fun x hx i => (hx i).trans_le (by linarith)
  have h6 := ae_restrict_of_ae_restrict_of_subset hsub h5
  filter_upwards [h6, ae_restrict_mem hU.measurableSet] with x hx hxU
  simpa [indicator_of_mem hxU] using hx

/-- A smooth function which vanishes on `(-∞, 0]`, is the identity on `[1, ∞)` and has a bounded
derivative. -/
theorem exists_smoothPos : ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ (∀ t ≤ 0, F t = 0) ∧
    (∀ t ≤ 0, deriv F t = 0) ∧ (∀ t, 1 < t → deriv F t = 1) ∧
    (∀ δ t : ℝ, 0 < δ → |δ * F (t / δ) - max t 0| ≤ δ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv F t| ≤ C := by
  set F : ℝ → ℝ := fun t => t * Real.smoothTransition t with hF
  have hs : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_id.mul Real.smoothTransition.contDiff
  have h0 : ∀ t ≤ 0, F t = 0 := fun t ht => by
    simp only [hF, Real.smoothTransition.zero_of_nonpos ht, mul_zero]
  have h1 : ∀ t, 1 ≤ t → F t = t := fun t ht => by
    simp only [hF, Real.smoothTransition.one_of_one_le ht, mul_one]
  have hd0 : ∀ t < 0, deriv F t = 0 := by
    intro t ht
    have : F =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      eventually_of_mem (Iio_mem_nhds ht) fun s hs => h0 s (le_of_lt hs)
    rw [this.deriv_eq, deriv_const]
  have hd1 : ∀ t, 1 < t → deriv F t = 1 := by
    intro t ht
    have : F =ᶠ[𝓝 t] fun s => s :=
      eventually_of_mem (Ioi_mem_nhds ht) fun s hs => h1 s (le_of_lt hs)
    rw [this.deriv_eq, deriv_id'']
  have hdc : Continuous (deriv F) := hs.continuous_deriv (by simp)
  have hd00 : ∀ t ≤ 0, deriv F t = 0 := by
    intro t ht
    have hcl : IsClosed {s : ℝ | deriv F s = 0} := isClosed_eq hdc continuous_const
    have h := closure_minimal (s := Iio (0 : ℝ)) (fun s hs => hd0 s hs) hcl
    rw [closure_Iio] at h
    exact h ht
  refine ⟨F, hs, h0, hd00, hd1, fun δ t hδ => ?_, ?_⟩
  · have hFt : δ * F (t / δ) = t * Real.smoothTransition (t / δ) := by
      simp only [hF]
      field_simp
    have hn := Real.smoothTransition.nonneg (t / δ)
    have hl := Real.smoothTransition.le_one (t / δ)
    rcases le_total t 0 with ht | ht
    · rw [hFt, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg ht hδ.le), mul_zero, max_eq_right ht, sub_self, abs_zero]
      exact hδ.le
    · rw [hFt, max_eq_left ht]
      rcases le_total δ t with htδ | htδ
      · rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr htδ), mul_one, sub_self,
          abs_zero]
        exact hδ.le
      · rw [abs_le]
        have := mul_le_mul_of_nonneg_left hl ht
        have := mul_nonneg ht hn
        constructor <;> linarith
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hdc.continuousOn
    refine ⟨max C 1, le_trans zero_le_one (le_max_right _ _), fun t => ?_⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [hd0 t ht, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    · rw [hd00 0 le_rfl, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
    rcases le_or_gt t 1 with ht1 | ht1
    · exact le_max_of_le_left (by simpa using hC t ⟨ht.le, ht1⟩)
    · rw [hd1 t ht1, abs_one]; exact le_max_right _ _

/-- The rotation of a gradient is orthogonal to the gradients of `H¹₀`. -/
theorem integral_rot_grad {U : Set Plane} {u w : Plane → ℝ} {p r : Plane → Plane}
    (hu : IsH1 U u p) (hw : IsH10 U w r) : ∫ x in U, ⟪rot (p x), r x⟫ = 0 := by
  obtain ⟨φ, hφ, -, hφr⟩ := hw.approx
  set e : Fin 2 → Plane := fun i => EuclideanSpace.single i 1 with hedef
  have hpi : ∀ i : Fin 2, MemLp (fun x => p x i) 2 (volume.restrict U) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hu.gradMemLp
  have hri : ∀ i : Fin 2, MemLp (fun x => r x i) 2 (volume.restrict U) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hw.gradMemLp
  have hdφ : ∀ (i : Fin 2) n, MemLp (fun x => fderiv ℝ (φ n) x (e i)) 2 (volume.restrict U) :=
    fun i n => ((((hφ n).contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
        ((hφ n).compact.fderiv_apply ℝ _)).restrict U
  have hlim : ∀ i : Fin 2, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (φ n) x (e i) - r x i) 2 (volume.restrict U)) atTop (𝓝 0) := by
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφr
      (fun _ => zero_le) fun n => ?_
    refine eLpNorm_mono_ae ((hdφ i n).sub (hri i)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have : fderiv ℝ (φ n) x (e i) - r x i = (∇ (φ n) x - r x) i := by
      have h : ⟪∇ (φ n) x, e i⟫ = fderiv ℝ (φ n) x (e i) := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [PiLp.sub_apply, ← h, hedef, EuclideanSpace.inner_single_right]
      simp
    rw [this]
    exact PiLp.norm_apply_le _ i
  have hI : ∀ i j : Fin 2, Tendsto (fun n => ∫ x in U, p x i * fderiv ℝ (φ n) x (e j)) atTop
      (𝓝 (∫ x in U, p x i * r x j)) := by
    intro i j
    have h := Spaces.tendsto_integral_mul (hdφ j) (hri j) (hpi i) (hlim j)
    simpa only [mul_comm] using h
  -- for a test function the two cross terms agree
  have hcross : ∀ n, ∫ x in U, p x 0 * fderiv ℝ (φ n) x (e 1) =
      ∫ x in U, p x 1 * fderiv ℝ (φ n) x (e 0) := by
    intro n
    have htest : ∀ j : Fin 2, IsTest U fun x => fderiv ℝ (φ n) x (e j) := fun j =>
      ⟨((hφ n).contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)).clm_apply
          contDiff_const,
        (hφ n).compact.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans (hφ n).support⟩
    have h0 := hu.weakGrad _ (htest 1) 0
    have h1 := hu.weakGrad _ (htest 0) 1
    have hsymm : ∀ x, fderiv ℝ (fun y => fderiv ℝ (φ n) y (e 1)) x (e 0) =
        fderiv ℝ (fun y => fderiv ℝ (φ n) y (e 0)) x (e 1) := by
      intro x
      have h2 : ContDiffAt ℝ 2 (φ n) x :=
        (hφ n).contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      have hs := h2.isSymmSndFDerivAt (by simp)
      have hdf : DifferentiableAt ℝ (fderiv ℝ (φ n)) x :=
        ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
      rw [fderiv_clm_apply hdf (differentiableAt_const _),
        fderiv_clm_apply hdf (differentiableAt_const _)]
      simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      exact hs _ _
    refine neg_inj.mp (h0.symm.trans (Eq.trans ?_ h1))
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg (u x * ·) (hsymm x))
  have heq : ∫ x in U, p x 0 * r x 1 = ∫ x in U, p x 1 * r x 0 :=
    tendsto_nhds_unique (hI 0 1) ((hI 1 0).congr fun n => (hcross n).symm)
  have hint : ∀ i j : Fin 2, Integrable (fun x => p x i * r x j) (volume.restrict U) :=
    fun i j => (hpi i).integrable_mul (q := 2) (hri j)
  have hpt : ∀ x, ⟪rot (p x), r x⟫ = p x 0 * r x 1 - p x 1 * r x 0 := by
    intro x
    simp only [rot, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub (hint 0 1) (hint 1 0), heq,
    sub_self]

end PlanarASD.Regularity
