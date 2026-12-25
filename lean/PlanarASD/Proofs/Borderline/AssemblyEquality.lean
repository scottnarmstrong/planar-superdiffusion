module

public import PlanarASD.Proofs.Borderline.AssemblySolution
public import PlanarASD.Statements.Section3.Barrier
public import PlanarASD.Statements.Section3.Contours
public import PlanarASD.Statements.Inverse.Elementary
public import PlanarASD.Statements.Inverse.Variational
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue

/-! Proposition 3.6 from Proposition 11.1: the cost of the barrier lies in `T_n` (11.2), the
identity (11.3), and the contradiction. Hölder's inequality is used once, with three factors,
instead of (11.4) and the exponents `3/2`, `3`. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

open InverseAsm

/-! ## The cost lies in `T_n` -/

theorem depthLen_pos (j : ℕ) : 0 < depthLen j := by unfold depthLen; positivity

theorem depthLen_anti {i j : ℕ} (h : i ≤ j) : depthLen j ≤ depthLen i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem depthLen_five : depthLen 5 = 1 / 243 := by norm_num [depthLen]

theorem depthLen_six : depthLen 6 = 1 / 729 := by norm_num [depthLen]

/-- (11.2), proof of Proposition 3.6, for one point. -/
theorem mem_unseparated_of_near {f : Plane → ℝ} {n : ℕ} (hn : 6 ≤ n) {x : Plane}
    (h : ∃ E : Set Plane, IsConnected E ∧ (Metric.ball x (depthLen n) ∩ E).Nonempty ∧
      3 / 2 ≤ Metric.diam E ∧ (∀ y ∈ E, 3 / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 4) ∧ ∃ h, ∀ y ∈ E, f y = h) :
    x ∈ unseparated f n := by
  obtain ⟨E, hE, ⟨a, hax, haE⟩, hd, hr, h, hh⟩ := h
  have hn' := (depthLen_anti hn).trans depthLen_six.le
  rw [Metric.mem_ball] at hax
  refine ⟨?_, fun j h5 hj => ?_⟩
  · have h1 := norm_sub_norm_le a x
    have h2 := norm_sub_norm_le x a
    rw [← dist_eq_norm] at h1 h2
    rw [dist_comm] at h2
    have h3 := hr a haE
    constructor <;> norm_num <;> linarith [h3.1, h3.2]
  · have hl := depthLen_pos j
    have hl5 := (depthLen_anti h5).trans depthLen_five.le
    have hlj := depthLen_anti hj.le
    obtain ⟨b, hbE, hb⟩ : ∃ b ∈ E, 4 * depthLen j ≤ dist b x := by
      by_contra hc
      push Not at hc
      have : Metric.diam E ≤ 8 * depthLen j :=
        Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz => by
          have := dist_triangle_right y z x
          linarith [hc y hy, hc z hz]
      linarith
    have hI := (hE.isPreconnected.image (fun y => dist y x) (by fun_prop)).ordConnected.out
      (mem_image_of_mem _ haE) (mem_image_of_mem _ hbE)
    obtain ⟨y, hyE, hy⟩ := hI (show 2 * depthLen j ∈ _ from ⟨by linarith, by linarith⟩)
    obtain ⟨z, hzE, hz⟩ := hI (show 4 * depthLen j ∈ _ from ⟨by linarith, hb⟩)
    exact fun hs => Set.disjoint_left.1 hs (mem_image_of_mem f (Metric.mem_sphere.2 hy))
      ⟨z, Metric.mem_sphere.2 hz, by rw [hh z hzE, hh y hyE]⟩

theorem fderiv_eq_zero_of_gradient {V : Plane → ℝ} {x : Plane} (h : ∇ V x = 0) :
    fderiv ℝ V x = 0 := by
  simpa [gradient] using h

/-- The function of the barrier is `1` near `Q₀`, since its gradient vanishes there. -/
theorem IsBarrierPair.eq_one_near {f V : Plane → ℝ} {q : Plane → Plane} (h : IsBarrierPair V q)
    {r : ℝ} (hr : r ≤ 1 / 729) (hp : CostNearContours f r V q) :
    ∀ᶠ x in 𝓝ˢ (closedSquare 0 1), V x = 1 := by
  refine mem_nhdsSet_iff_exists.2 ⟨Metric.ball 0 0.745, Metric.isOpen_ball, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [mem_ball_zero_iff]; exact (norm_lt_one_of_mem hx).trans (by norm_num)
  · have h0 : V 0 = 1 := h.eq_one 0 fun i => by simp
    rw [mem_ofPred_eq, ← h0]
    refine Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (h.contDiff.differentiable (by simp)).differentiableOn (fun y hy => ?_) hx
      (Metric.mem_ball_self (by norm_num))
    refine fderiv_eq_zero_of_gradient (by_contra fun hy' => ?_)
    obtain ⟨E, -, ⟨a, ha, haE⟩, -, hE, -⟩ := hp y (Or.inl hy')
    rw [mem_ball_zero_iff] at hy
    rw [Metric.mem_ball, dist_eq_norm] at ha
    have := norm_sub_norm_le a y
    norm_num at hy
    linarith [(hE a haE).1]

/-! ## The identity for the energy -/

/-- Proof of Proposition 3.6: `κ ≤ 𝔪(T) ∫ ℰ_ν(V,q)` for every set `T` that contains the cost. -/
theorem ringEnergy_le_mass_mul_cost (hR : RingSolution.Stmt) {ν : ℝ} (hν : 0 < ν)
    {f : C(Plane, ℝ)} {V : Plane → ℝ} {q : Plane → Plane} (hb : IsBarrierPair V q)
    (hV1 : ∀ᶠ x in 𝓝ˢ (closedSquare 0 1), V x = 1) {T : Set Plane}
    (hT : ∀ x, ∇ V x ≠ 0 ∨ q x ≠ 0 → x ∈ T) :
    ringEnergy ν f univ ≤
      ringMass ν f T * ∫⁻ x, ENNReal.ofReal (costDensity ν f (∇ V) q x) := by
  obtain ⟨⟨u, p, hu⟩, -, -, hκ0, hκ1, -⟩ := hR ν hν f
  have hVt : IsTest (openSquare 0 3) V := ⟨hb.contDiff,
    (isCompact_closedSquare 0 3).of_isClosed_subset (isClosed_tsupport V)
      (hb.support.trans (openSquare_subset_closed 0 3)), hb.support⟩
  have h10 := hu.isH10_sub hVt hV1
  have hp := hu.isWeakSolution.gradMemLp
  have hgV : MemLp (∇ V) 2 (volume.restrict ringDomain) :=
    (test_memLp_grad hVt).mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
  have hfin : IsFiniteMeasure (volume.restrict ringDomain) :=
    ⟨by simpa using isBounded_ringDomain.measure_lt_top⟩
  have hq : MemLp q 2 (volume.restrict ringDomain) := by
    obtain ⟨C, hC⟩ := hb.bounded_flux
    exact MemLp.of_bound hb.measurable_flux.aestronglyMeasurable C (Eventually.of_forall hC)
  let R : Plane → Plane := fun x => flux ν f (∇ V) x - q x
  have hRL : MemLp R 2 (volume.restrict ringDomain) := (memLp_flux (memLp_top_ring f) hgV).sub hq
  have hgc : Continuous (∇ V) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hb.contDiff.continuous_fderiv (by simp))
  have hRm : Measurable R := by
    refine Measurable.sub (Continuous.measurable ?_) hb.measurable_flux
    exact (hgc.const_smul ν).add (f.continuous.smul (continuous_rot.comp hgc))
  have e1 := hu.eqn h10
  have e2 : ∫ x in ringDomain, ⟪q x, (p - ∇ V) x⟫ = 0 := by
    refine inner_H10_eq_zero hq (fun φ hφ => ?_) h10
    have h1 := hb.divergence_free (fun _ => 1) ⟨0, LipschitzWith.const 1⟩ φ
      ⟨hφ.contDiff, hφ.compact, subset_univ _⟩
    simp only [one_mul] at h1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_, h1]
    have : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hφ.support h)
    simp [gradient, this]
  have hpt : ∀ x, ν * ‖p x‖ ^ 2 = ⟪flux ν (fun x => -f x) p x, (p - ∇ V) x⟫ + ⟪p x, R x⟫ +
      ⟪q x, (p - ∇ V) x⟫ := fun x => by
    have h1 := hb.orthogonal x
    simp only [R, flux, Pi.sub_apply, norm_sq_eq, inner_eq, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, rot_zero', rot_one'] at h1 ⊢
    linear_combination h1
  have hint : ν * ∫ x in ringDomain, ‖p x‖ ^ 2 = ∫ x in ringDomain, ⟪p x, R x⟫ := by
    rw [← integral_const_mul]
    simp only [hpt]
    have i1 := integrable_inner (memLp_flux (ν := ν) (memLp_top_ring_neg f) hp) h10.gradMemLp
    have i2 := integrable_inner hp hRL
    have i3 := integrable_inner hq h10.gradMemLp
    have e3 := integral_add (i1.add i2) i3
    simp only [Pi.add_apply] at e3
    rw [e3, integral_add i1 i2, e1, e2, zero_add, add_zero]
  have hRn : ∀ x, ‖R x‖ₑ ^ 2 = ENNReal.ofReal ν * ENNReal.ofReal (costDensity ν f (∇ V) q x) := by
    intro x
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hν.le]
    congr 1
    have h1 := hb.orthogonal x
    simp only [costDensity, R, flux, norm_sq_eq, inner_eq, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, rot_zero', rot_one'] at h1 ⊢
    field_simp
    linear_combination (-2 * ν) * h1
  let S : Set Plane := {x | R x ≠ 0}
  have hSm : MeasurableSet S := (hRm (measurableSet_singleton 0)).compl
  have hST : S ⊆ T := fun x hx => hT x (by
    by_contra hc
    push Not at hc
    refine hx ?_
    ext i
    fin_cases i <;> simp [R, flux, hc.1, hc.2, rot])
  set A := ∫⁻ x in T ∩ ringDomain, ‖p x‖ₑ ^ 2 with hA
  set B := ∫⁻ x, ENNReal.ofReal (costDensity ν f (∇ V) q x) with hB
  have hκ : ringEnergy ν f univ = ENNReal.ofReal (∫ x in ringDomain, ⟪p x, R x⟫) := by
    rw [ringEnergy_eq hR hν hu, univ_inter, energyOn_eq hν.le hp, hint]
  have hCS : ringEnergy ν f univ ≤ A ^ (1 / 2 : ℝ) * (ENNReal.ofReal ν * B) ^ (1 / 2 : ℝ) := by
    calc ringEnergy ν f univ ≤ ∫⁻ x in ringDomain, ‖p x‖ₑ * ‖R x‖ₑ := by
          rw [hκ]
          refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
          rw [← Real.norm_eq_abs, ofReal_norm]
          refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm (𝕜 := ℝ) _ _)
      _ = ∫⁻ x in S ∩ ringDomain, ‖p x‖ₑ * ‖R x‖ₑ := by
          rw [← Measure.restrict_restrict hSm, ← lintegral_indicator hSm]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ S
          · rw [indicator_of_mem hx]
          · have : R x = 0 := by simpa [S] using hx
            rw [indicator_of_notMem hx, this]; simp
      _ ≤ (∫⁻ x in S ∩ ringDomain, ‖p x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∫⁻ x in S ∩ ringDomain, ‖R x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
            ((hp.aestronglyMeasurable.enorm).mono_measure
              (Measure.restrict_mono inter_subset_right le_rfl)) hRm.enorm.aemeasurable
      _ ≤ _ := by
          simp only [ENNReal.rpow_two]
          refine mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono_set
            (inter_subset_inter_left _ hST)) (by norm_num))
            (ENNReal.rpow_le_rpow ?_ (by norm_num))
          rw [hB, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp only [← hRn]
          exact setLIntegral_le_lintegral _ _
  have hsq : ringEnergy ν f univ * ringEnergy ν f univ ≤ ringEnergy ν f T * B := by
    calc ringEnergy ν f univ * ringEnergy ν f univ
        ≤ (A ^ (1 / 2 : ℝ) * (ENNReal.ofReal ν * B) ^ (1 / 2 : ℝ)) *
          (A ^ (1 / 2 : ℝ) * (ENNReal.ofReal ν * B) ^ (1 / 2 : ℝ)) := by gcongr
      _ = A * (ENNReal.ofReal ν * B) := by
          rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num
      _ = ringEnergy ν f T * B := by
          rw [ringEnergy_eq hR hν hu, energyOn, ← hA]; ring
  rw [ringMass, ENNReal.div_eq_inv_mul, mul_assoc]
  calc ringEnergy ν f univ
      = (ringEnergy ν f univ)⁻¹ * (ringEnergy ν f univ * ringEnergy ν f univ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0.ne' hκ1.ne, one_mul]
    _ ≤ _ := by gcongr

/-- Proof of Proposition 3.6: `1 ≤ tr C_ν(S) κ`. -/
theorem one_le_trace_mul_ringEnergy (hR : RingSolution.Stmt) (hM : MeanResponse.Stmt)
    (hS : SignSymmetry.Stmt) (hN : CoarseNormBounds.Stmt) (hE : H10Extend.Stmt)
    (hH : H1Restrict.Stmt) {ν : ℝ} (hν : 0 < ν) (f : C(Plane, ℝ)) :
    1 ≤ ENNReal.ofReal (coarseInv (openSquare (EuclideanSpace.single 0 1) 1) ν f).trace *
      ringEnergy ν f univ := by
  obtain ⟨⟨u, p, hu⟩, -⟩ := hR ν hν f
  set z : Plane := EuclideanSpace.single 0 1
  have hop := isOpen_openSquare z 1
  have hsub : openSquare z 1 ⊆ ringDomain := ringSquare_subset
  have hc : ContinuousOn (fun x => -f x) (closedSquare z 1) := f.continuous.neg.continuousOn
  have hp := hu.isWeakSolution.gradMemLp
  have hpS := hp.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hw : IsWeakSolution (openSquare z 1) ν (fun x => -f x) 0 u p := by
    refine ⟨hH _ _ hop hsub u p hu.isWeakSolution.toIsH1, fun w r hw => ?_⟩
    have h1 := hu.eqn (hE _ _ hop isOpen_ringDomain hsub w r hw)
    have h2 : (fun x => ⟪flux ν (fun x => -f x) p x, (openSquare z 1).indicator r x⟫) =
        (openSquare z 1).indicator fun x => ⟪flux ν (fun x => -f x) p x, r x⟫ := by
      ext x
      by_cases hx : x ∈ openSquare z 1 <;> simp [hx]
    rw [h2, setIntegral_indicator hop.measurableSet, inter_eq_right.2 hsub] at h1
    rw [h1]; simp
  have h1 := hM z 1 ν one_pos hν _ hc u p hw
  have h2 := (hN z 1 ν one_pos hν _ hc).2.2.2.1
  rw [hS z 1 ν one_pos hν f f.continuous.continuousOn] at h2
  have hfin : IsFiniteMeasure (volume.restrict (openSquare z 1)) := isFiniteMeasure_square z one_pos
  have h3 : (⨍ x in openSquare z 1, p x) 0 = -1 := by
    rw [setAverage_square z one_pos, ← hu.integral_square]
    have := (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).integral_comp_comm
      (hpS.integrable one_le_two)
    simpa using this.symm
  have h4 : 1 ≤ ‖⨍ x in openSquare z 1, p x‖ ^ 2 := by
    rw [norm_sq_eq, h3]; nlinarith [sq_nonneg ((⨍ x in openSquare z 1, p x) 1)]
  have h5 : ⨍ x in openSquare z 1, ‖p x‖ ^ 2 ≤ ∫ x in ringDomain, ‖p x‖ ^ 2 := by
    rw [setAverage_square z one_pos, one_pow, inv_one, one_smul]
    exact setIntegral_mono_set (integrable_sq hp)
      (Eventually.of_forall fun x => by positivity) hsub.eventuallyLE
  have h6 : 0 ≤ ⨍ x in openSquare z 1, ‖p x‖ ^ 2 := by
    rw [setAverage_square z one_pos]
    exact smul_nonneg (by norm_num) (integral_nonneg fun x => by positivity)
  have h7 := (hN z 1 ν one_pos hν _ hc).1
  rw [ringEnergy_eq hR hν hu, univ_inter, energyOn_eq hν.le hp,
    ← ENNReal.ofReal_mul (h7.le.trans h2), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (h4.trans (h1.trans ?_))
  exact mul_le_mul h2 (by gcongr) (by positivity) (h7.le.trans h2)

/-! ## The contradiction -/

/-- Hölder's inequality with three factors. -/
theorem measure_le_of_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : Set Ω}
    (hR : MeasurableSet R) {a b c : Ω → ℝ≥0∞} (ha : AEMeasurable a P) (hb : AEMeasurable b P)
    (hc : AEMeasurable c P) (h : ∀ ω ∈ R, 1 ≤ a ω * b ω * c ω) :
    P R ^ 3 ≤ (∫⁻ ω in R, a ω ∂P) * (∫⁻ ω in R, b ω ∂P) * ∫⁻ ω in R, c ω ∂P := by
  have h1 := ENNReal.lintegral_prod_norm_pow_le (μ := P.restrict R) Finset.univ
    (f := ![a, b, c]) (p := fun _ => 1 / 3)
    (fun i _ => by fin_cases i <;> [exact ha.restrict; exact hb.restrict; exact hc.restrict])
    (by simp) (fun i _ => by norm_num)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  have h2 : P R ≤ ∫⁻ ω in R, a ω ^ (1 / 3 : ℝ) * b ω ^ (1 / 3 : ℝ) * c ω ^ (1 / 3 : ℝ) ∂P := by
    rw [← setLIntegral_one]
    refine setLIntegral_mono' hR fun ω hω => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.mul_rpow_of_nonneg _ _
      (by norm_num)]
    exact ENNReal.one_le_rpow (h ω hω) (by norm_num)
  have h3 : ∀ x : ℝ≥0∞, (x ^ (1 / 3 : ℝ)) ^ 3 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc P R ^ 3 ≤ _ := pow_le_pow_left' (h2.trans h1) 3
    _ = _ := by rw [mul_pow, mul_pow, h3, h3, h3]

/-- **Proposition 3.6**. -/
theorem Equality.proof_of (hL : LittleEnergy.Stmt) (hB : Barrier.Stmt) (hP : RingPositive.Stmt)
    (hR : RingSolution.Stmt) (hm : RingMassMeasurable.Stmt) (hMR : MeanResponse.Stmt)
    (hS : SignSymmetry.Stmt) (hN : CoarseNormBounds.Stmt) (hI : InverseMean.Stmt)
    (hE : H10Extend.Stmt) (hH : H1Restrict.Stmt) : Equality.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα hF Ω _ P _ ψ hψ hbd
  obtain ⟨V, q, hpair, ⟨C, hC, hcost⟩, -⟩ := hB φ μ hφ hμ γ hγ α hα
  obtain ⟨p₀, hp₀, hring⟩ := hP φ μ hφ hμ γ hγ
  have hring := hring Ω P ψ hψ
  have hlim := hL φ μ hφ hμ γ hγ Ω P ψ hψ hbd
  obtain ⟨M, hM⟩ := hbd
  have hψm : Measurable ψ := hψ.choose_spec.2.measurable
  set z : Plane := EuclideanSpace.single 0 1 with hz
  have key : ∀ n : ℕ, 6 ≤ n → ENNReal.ofReal p₀ ^ 3 ≤
      (⨆ (ν : ℝ) (_ : 0 < ν), ∫⁻ ω, ringMass ν (ψ ω) (unseparated (ψ ω) n) ∂P) *
        (ENNReal.ofReal C * ENNReal.ofReal (2 * M)) := by
    intro n hn
    have hr := depthLen_pos n
    have hr1 := (depthLen_anti hn).trans depthLen_six.le
    have hrt : IsTriadic (depthLen n) := ⟨-n, by simp [depthLen]⟩
    set ν := depthLen n ^ γ with hνdef
    have hν : 0 < ν := Real.rpow_pos_of_pos hr γ
    have hν1 : ν ∈ Ioc (0 : ℝ) 1 := ⟨hν, Real.rpow_le_one hr.le (by linarith) hγ.1.le⟩
    have hνb : ν ∈ band γ (depthLen n) :=
      ⟨le_rfl, Real.rpow_lt_rpow hr.le (by linarith) hγ.1⟩
    obtain ⟨G, hG, hG1, hG2⟩ := hcost Ω P ψ hψ (depthLen n) hrt (by linarith) ν hνb
    rw [hF, Real.rpow_zero, mul_one] at hG2
    have hmass : Measurable fun ω => ringMass ν (ψ ω) (unseparated (ψ ω) n) := by
      have h1 := (hm ν hν univ .univ).2 n
      simp only [univ_inter] at h1
      exact (h1.comp hψm).div ((hm ν hν univ .univ).1.comp hψm)
    have hint := fun i => hI φ μ hφ hμ γ hγ Ω P ψ hψ z ν hν i i
    have htr : Integrable (fun ω => (coarseInv (openSquare z 1) ν (ψ ω)).trace) P := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      exact (hint 0).1.add (hint 1).1
    have htr2 : ∫⁻ ω, ENNReal.ofReal (coarseInv (openSquare z 1) ν (ψ ω)).trace ∂P ≤
        ENNReal.ofReal (2 * M) := by
      rw [← ofReal_integral_eq_lintegral_ofReal htr (Eventually.of_forall fun ω => ?_)]
      · refine ENNReal.ofReal_le_ofReal ?_
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        rw [integral_add (hint 0).1 (hint 1).1, (hint 0).2, (hint 1).2]
        simp only [ite_true]
        linarith [hM ν hν1]
      · have h := hN z 1 ν one_pos hν (ψ ω) (ψ ω).continuous.continuousOn
        exact h.1.le.trans h.2.2.2.1
    have hRm : MeasurableSet {ω | ψ ω ∈ ringEvent} := hψm isClosed_ringEvent.measurableSet
    have h1 := measure_le_of_one_le hRm hmass.aemeasurable (hG.comp hψm).aemeasurable
      htr.aestronglyMeasurable.aemeasurable.ennreal_ofReal fun ω hω => by
        obtain ⟨hb, hpl⟩ := hpair (depthLen n) hrt (by linarith) (ψ ω) hω
        have h2 := ringEnergy_le_mass_mul_cost hR hν (f := ψ ω) hb (hb.eq_one_near hr1 hpl)
          fun x hx => mem_unseparated_of_near hn (hpl x hx)
        calc (1 : ℝ≥0∞) ≤ _ := one_le_trace_mul_ringEnergy hR hMR hS hN hE hH hν (ψ ω)
          _ ≤ ENNReal.ofReal (coarseInv (openSquare z 1) ν (ψ ω)).trace *
              (ringMass ν (ψ ω) (unseparated (ψ ω) n) * G (ψ ω)) := by
            gcongr
            exact h2.trans (by gcongr; exact hG1 _ hω)
          _ = _ := mul_comm _ _
    calc ENNReal.ofReal p₀ ^ 3 ≤ P {ω | ψ ω ∈ ringEvent} ^ 3 := by gcongr
      _ ≤ _ := h1
      _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul' ((setLIntegral_le_lintegral _ _).trans ?_)
          (mul_le_mul' hG2 ((setLIntegral_le_lintegral _ _).trans htr2))
        exact le_iSup₂_of_le ν hν le_rfl
  have hlim2 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C * ENNReal.ofReal (2 * M)) hlim
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  rw [zero_mul] at hlim2
  have h0 := ge_of_tendsto hlim2 (eventually_atTop.2 ⟨6, key⟩)
  have h1 : 0 < ENNReal.ofReal p₀ ^ 3 := ENNReal.pow_pos (ENNReal.ofReal_pos.2 hp₀) 3
  exact absurd h0 (not_le.2 h1)

end PlanarASD
