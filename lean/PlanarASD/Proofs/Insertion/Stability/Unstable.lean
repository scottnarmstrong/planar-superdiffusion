module

public import PlanarASD.Statements.Insertion.Squares
import PlanarASD.Proofs.Insertion.Stability.Squares
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Field.Shells.SobolevTools
import PlanarASD.Proofs.Gauss.Shift.Duality
import PlanarASD.Proofs.Topology.Thresholds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The second condition of a stable square fails rarely

Proof of `Unstable.Stmt` (`u.unstable`, (10.6), proof of Lemma 10.4). The field is written as an
independent sum with one bump function in each square (Lemma 4.4(iii)); the threshold in `20S_i`
then moves by a multiple of the `i`-th normal variable.
-/

public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace PlanarASD

open Stability

/-! ## The norm of a moved and rescaled function

The first two lemmas repeat private lemmas of `Proofs/Field/Shells/SobolevTools.lean`. -/

private theorem lintegral_comp_scale {r : ℝ} (hr : 0 < r) (f : Plane → ℝ≥0∞) :
    ENNReal.ofReal (r ^ 2) * ∫⁻ x, f (r • x) = ∫⁻ x, f x := by
  have e : ∫⁻ x : Plane, f (r • x) = ∫⁻ x, f x ∂(volume.map fun x : Plane => r • x) :=
    (lintegral_map_equiv f
      (Homeomorph.smulOfNeZero r hr.ne' : Plane ≃ₜ Plane).toMeasurableEquiv).symm
  rw [e, Measure.map_addHaar_smul _ hr.ne', lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have : Module.finrank ℝ Plane = 2 := by simp
  rw [this, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

private theorem enorm_fourier_rescale (F : Plane → ℝ) (γ : ℝ) {r : ℝ} (hr : 0 < r) (z ξ : Plane) :
    ‖𝓕 (fun x => ((r ^ γ * F (r⁻¹ • (x - z)) : ℝ) : ℂ)) ξ‖ₑ =
      ENNReal.ofReal (r ^ γ * r ^ 2) * ‖𝓕 (fun x => (F x : ℂ)) (r • ξ)‖ₑ := by
  have key : 𝓕 (fun x => ((r ^ γ * F (r⁻¹ • (x - z)) : ℝ) : ℂ)) ξ =
      (Real.fourierChar (-⟪z, ξ⟫) : ℂ) *
        (((r ^ γ * r ^ 2 : ℝ) : ℂ) * 𝓕 (fun x => (F x : ℂ)) (r • ξ)) := by
    simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    let h : Plane → ℂ := fun y =>
      (Real.fourierChar (-⟪z + r • y, ξ⟫) : ℂ) * ((r ^ γ * F y : ℝ) : ℂ)
    have e1 : ∀ x, (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * ((r ^ γ * F (r⁻¹ • (x - z)) : ℝ) : ℂ) =
        h (r⁻¹ • (x - z)) := fun x => by
      simp only [h]
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    simp_rw [e1]
    rw [integral_sub_right_eq_self (fun x => h (r⁻¹ • x)) z,
      Measure.integral_comp_inv_smul_of_nonneg volume h hr.le, ← integral_const_mul,
      ← integral_const_mul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have : Module.finrank ℝ Plane = 2 := by simp
    simp only [h, this, inner_add_left, neg_add, AddChar.map_add_eq_mul, inner_smul_left,
      inner_smul_right, Circle.coe_mul, Complex.real_smul]
    push_cast
    simp only [conj_trivial]
    ring
  rw [key, enorm_mul, enorm_mul, Circle.enorm_coe, one_mul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Moving and rescaling with a factor `r ≤ 1` does not increase the norm of `H^{1+γ}` (proof of
Lemma 10.4). -/
private theorem sobolevSq_rescale_le (F : Plane → ℝ) {γ r : ℝ} (hγ : 0 ≤ γ) (hr : 0 < r)
    (hr1 : r ≤ 1) (z : Plane) :
    sobolevSq (1 + γ) (fun x => r ^ γ * F (r⁻¹ • (x - z))) ≤ sobolevSq (1 + γ) F := by
  unfold sobolevSq
  rw [← lintegral_comp_scale hr (fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 + γ)) *
    ‖𝓕 (fun x => (F x : ℂ)) ξ‖ₑ ^ 2), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [enorm_fourier_rescale F γ hr, mul_pow, ← ENNReal.ofReal_pow (by positivity), ← mul_assoc,
    ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set s := 1 + γ with hs
  have h1 : (1 + ‖ξ‖ ^ 2) ≤ (r ^ 2)⁻¹ * (1 + ‖r • ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    nlinarith
  have h3 : (1 + ‖ξ‖ ^ 2) ^ s ≤ ((r ^ 2)⁻¹) ^ s * (1 + ‖r • ξ‖ ^ 2) ^ s := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h1 (by linarith)
  have h4 : ((r ^ 2)⁻¹) ^ s * (r ^ γ * r ^ 2) ^ 2 = r ^ 2 := by
    have e1 : ((r ^ 2)⁻¹) ^ s = (r ^ (2 * s))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      norm_num
    have e2 : (r ^ γ * r ^ 2) ^ 2 = r ^ (2 * s) * r ^ 2 := by
      have : r ^ (2 * s) = r ^ 2 * (r ^ γ) ^ 2 := by
        rw [hs, mul_add, Real.rpow_add hr, mul_one, Real.rpow_two, two_mul, Real.rpow_add hr, sq
          (r ^ γ)]
      rw [this]; ring
    rw [e1, e2, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr _).ne']
  calc (1 + ‖ξ‖ ^ 2) ^ s * (r ^ γ * r ^ 2) ^ 2
      ≤ ((r ^ 2)⁻¹) ^ s * (1 + ‖r • ξ‖ ^ 2) ^ s * (r ^ γ * r ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = r ^ 2 * (1 + ‖r • ξ‖ ^ 2) ^ s := by rw [mul_right_comm, h4]

private theorem sobolevSq_const_mul (s k : ℝ) (F : Plane → ℝ) :
    sobolevSq s (fun x => k * F x) = ENNReal.ofReal (k ^ 2) * sobolevSq s F := by
  unfold sobolevSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  have h : 𝓕 (fun x => ((k * F x : ℝ) : ℂ)) ξ = (k : ℂ) * 𝓕 (fun x => (F x : ℂ)) ξ := by
    simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    push_cast
    ring
  rw [h, enorm_mul, mul_pow, ← ofReal_norm (k : ℂ), Complex.norm_real,
    ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  ring

/-- The function `χ` of the proof of Lemma 10.4, normalized: constant on `[-10,10]²`, supported in
`[-20,20]²`. -/
private theorem exists_chi {γ : ℝ} (hγ : γ ≤ 1) : ∃ (χ : Plane → ℝ) (c : ℝ), 0 < c ∧
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x, χ x ≠ 0 → x ∈ closedSquare 0 40) ∧
    (∀ x ∈ closedSquare 0 20, χ x = c) ∧ sobolevSq (1 + γ) χ ≤ 1 := by
  set β : ContDiffBump (0 : Plane) := ⟨15, 20, by norm_num, by norm_num⟩ with hβ
  have hβs : ContDiff ℝ (⊤ : ℕ∞) β := β.contDiff
  set M := (sobolevSq (1 + γ) β).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have htop : sobolevSq (1 + γ) β ≠ ∞ :=
    Shift.sobolevSq_ne_top (by linarith) hβs β.hasCompactSupport
  set c : ℝ := (1 + M)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨fun x => c * β x, c, hc0, contDiff_const.mul hβs, fun x hx i => ?_, fun x hx => ?_, ?_⟩
  · have h1 : x ∈ Function.support β := right_ne_zero_of_mul hx
    rw [β.support_eq, mem_ball_zero_iff] at h1
    change ‖x‖ < 20 at h1
    have h2 := (PiLp.norm_apply_le x i).trans h1.le
    rw [Real.norm_eq_abs] at h2
    rw [PiLp.zero_apply, sub_zero]
    linarith
  · have h1 : x ∈ Metric.closedBall (0 : Plane) β.rIn := by
      change x ∈ Metric.closedBall (0 : Plane) 15
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      have h2 : ∀ i, ‖x i‖ ^ 2 ≤ 10 ^ 2 := fun i => by
        have h3 := hx i
        rw [PiLp.zero_apply, sub_zero] at h3
        exact pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; linarith) 2
      nlinarith [h2 0, h2 1]
    simp only [β.one_of_mem_closedBall h1, mul_one]
  · rw [sobolevSq_const_mul, ← ENNReal.ofReal_toReal htop, ← hM,
      ← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_le_one, hc, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith

/-! ## Thresholds and the normal variable -/

private theorem threshold_congr {X : Type*} [TopologicalSpace X] {K E E' : Set X} {g g' : X → ℝ}
    (h : EqOn g g' K) : threshold K E E' g = threshold K E E' g' := by
  unfold threshold thresholdValues
  congr 1
  ext m
  refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hc => ?_
  have e : (fun t => g (c t)) = fun t => g' (c t) := funext fun t => h (hc t)
  rw [e]

/-- The threshold is a continuous function of the stream. -/
private theorem continuous_threshold {K : Set Plane} (hK : IsCompact K) {x y : Plane}
    (hxy : JoinedIn K x y) : Continuous fun f : C(Plane, ℝ) => threshold K {x} {y} f := by
  refine continuous_iff_continuousAt.2 fun f => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 f)) K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 (ε / 2) (half_pos hε)] with f' hf'
  have h2 := (Thresholds.proof Plane K {x} {y} f hK f.continuous.continuousOn
    ⟨x, rfl, y, rfl, hxy⟩).2.2 f' (ε / 2) f'.continuous.continuousOn fun z hz => by
      rw [← Real.dist_eq]; exact (hf' z hz).le
  rw [Real.dist_eq, abs_sub_comm]
  linarith

private theorem gaussian_small (a : ℝ) {κ τ : ℝ} (hκ : 0 < κ) :
    gaussianReal 0 1 {s | |a + κ * s| ≤ τ} ≤ ENNReal.ofReal (τ / κ) := by
  have hsub : {s | |a + κ * s| ≤ τ} ⊆ Icc ((-τ - a) / κ) ((τ - a) / κ) := by
    intro s hs
    have h := abs_le.1 (mem_ofPred_eq ▸ hs)
    rw [mem_Icc, div_le_iff₀ hκ, le_div_iff₀ hκ]
    constructor <;> linarith [h.1, h.2]
  have hpdf : ∀ x, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := by
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have h1 : (2 : ℝ) ≤ √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [NNReal.coe_one, mul_one]
      nlinarith [Real.two_le_pi]
    have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        rw [NNReal.coe_one]; exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 (sq_nonneg _)) (by norm_num))
    calc (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
        ≤ 2⁻¹ * 1 := mul_le_mul (inv_anti₀ two_pos h1) h2 (Real.exp_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  refine (measure_mono hsub).trans ?_
  rw [gaussianReal_apply 0 one_ne_zero]
  refine (lintegral_mono fun x => hpdf x).trans ?_
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  exact le_of_eq (congrArg _ (by field_simp; ring))

/-! ## The bound -/

/-- Step `u.unstable`, (10.6), proof of Lemma 10.4. -/
theorem Unstable.proof : Unstable.Stmt := by
  intro φ μ _ hφ hμ γ hγ C₀
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  obtain ⟨χ, c₁, hc₁, hχs, hχsupp, hχ1, hχn⟩ := exists_chi hγ1.le
  set b₀ := min γ (1 - γ) with hb₀
  have hb0 : 0 < b₀ := lt_min hγ0 (by linarith)
  obtain ⟨c, hc, hsplit⟩ := IndependentCoordinatesTilde.proof φ μ hφ hμ b₀ hb0
  set K : ℝ := max (2 * C₀ ^ 2 / (c * c₁)) 1 with hK
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨K, hK0, fun Ω _ P _ W ψ hW hψ L hL hL1 Λ hΛ b T hT => ?_⟩
  have hL0 : 0 < L := by
    obtain ⟨n, rfl⟩ := hL
    exact zpow_pos (by norm_num) n
  set τ := saddleGap γ L with hτ
  -- the bumps
  set n := T.card with hn
  set e : Fin n ≃ T := T.equivFin.symm with he
  set z : Fin n → Plane := fun j => meshCentre L (e j).1 with hz
  have hFs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun x => L ^ γ * χ (L⁻¹ • (x - z j)) := fun j =>
    contDiff_const.mul (hχs.comp ((contDiff_id.sub contDiff_const).const_smul _))
  set F : Fin n → C(Plane, ℝ) := fun j => ⟨_, (hFs j).continuous⟩ with hF
  have hsupp : ∀ j x, F j x ≠ 0 → x ∈ closedSquare (z j) (40 * L) := by
    intro j x hx i
    have h1 := hχsupp _ (right_ne_zero_of_mul hx) i
    rw [PiLp.zero_apply, sub_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 hL0), inv_mul_le_iff₀ hL0] at h1
    linarith
  have htsupp : ∀ j, tsupport (F j) ⊆ closedSquare (z j) (40 * L) := fun j =>
    closure_minimal (fun x hx => hsupp j x hx) (isClosed_closedSquare _ _)
  have hdisj : ∀ (j l : Fin n) x, x ∈ closedSquare (z j) (40 * L) →
      x ∈ closedSquare (z l) (40 * L) → j = l := by
    intro j l x hj hl
    by_contra hne
    have h1 : ((e j).1 : Fin 2 → ℤ) ≠ (e l).1 := fun h => hne (e.injective (Subtype.ext h))
    exact disjoint_left.1 (hT (e j).2 (e l).2 h1) hj hl
  have hγb : γ ∈ Icc b₀ (1 - b₀) :=
    ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨ν, hν, -, hlaw⟩ := hsplit γ hγb n 1 F le_rfl hFs
    (fun j => HasCompactSupport.of_support_subset_isCompact (isCompact_closedSquare _ _)
      fun x hx => hsupp j x hx)
    (fun j => (sobolevSq_rescale_le χ hγ0.le hL0 hL1 (z j)).trans hχn)
    (fun x => by
      have h1 : {j | x ∈ tsupport (F j)}.Subsingleton := fun j hj l hl =>
        hdisj j l x (htsupp j hj) (htsupp l hl)
      exact (ncard_le_one h1.finite).2 fun j hj l hl => h1 hj hl)
  have hlaw' := hlaw Ω P W ψ hW hψ
  set Φ : C(Plane, ℝ) × (Fin n → ℝ) → C(Plane, ℝ) :=
    fun q => q.1 + (c / √((1 : ℕ) : ℝ)) • ∑ j, q.2 j • F j with hΦ
  -- the bad set of streams
  set Λk : Fin n → Set Plane := fun j => siteNet Λ L (e j).1 with hΛk
  set Q : Fin n → Set Plane := fun j => bigSite L 20 (e j).1 with hQ
  set S : Fin n → Set C(Plane, ℝ) := fun j => ⋃ x ∈ Λk j, ⋃ y ∈ Λk j,
    {f | |threshold (Q j) {x} {y} f - b| ≤ τ} ∪ {f | |thresholdBelow (Q j) {x} {y} f - b| ≤ τ}
    with hS
  have hΛfin : ∀ j, (Λk j).Finite := fun j => hΛ.finite.image _
  have hΛQ : ∀ j, Λk j ⊆ Q j := by
    rintro j _ ⟨u, hu, rfl⟩ i
    have h1 : ‖u‖ ≤ 5 * L := by
      have h := (hΛ.subset hu).2
      rwa [dist_zero_right] at h
    have h2 := (PiLp.norm_apply_le u i).trans h1
    rw [Real.norm_eq_abs] at h2
    change |(z j + u) i - z j i| ≤ 20 * L / 2
    rw [PiLp.add_apply, add_sub_cancel_left]
    linarith
  have hjoin : ∀ j, ∀ x ∈ Λk j, ∀ y ∈ Λk j, JoinedIn (Q j) x y := fun j x hx y hy =>
    JoinedIn.of_segment_subset
      ((convex_closedSquare _ _).segment_subset (hΛQ j hx) (hΛQ j hy))
  have hQc : ∀ j, IsCompact (Q j) := fun j => isCompact_closedSquare _ _
  have hSm : ∀ j, IsClosed (S j) := by
    intro j
    refine (hΛfin j).isClosed_biUnion fun x hx => (hΛfin j).isClosed_biUnion fun y hy => ?_
    have h1 := continuous_threshold (hQc j) (hjoin j x hx y hy)
    refine (isClosed_le (h1.sub continuous_const).abs continuous_const).union
      (isClosed_le (Continuous.abs ?_) continuous_const)
    have e1 : (fun f : C(Plane, ℝ) => thresholdBelow (Q j) {x} {y} f - b) =
        fun f => -threshold (Q j) {x} {y} (⇑(-f : C(Plane, ℝ))) - b := by
      funext f
      rw [thresholdBelow_eq]
      rfl
    rw [e1]
    exact (h1.comp continuous_neg).neg.sub continuous_const
  set A : Set C(Plane, ℝ) := ⋂ j, S j with hA
  have hAm : MeasurableSet A := (isClosed_iInter hSm).measurableSet
  have hsub : {ω | ∀ k ∈ T, ¬ ∀ x ∈ siteNet Λ L k, ∀ y ∈ siteNet Λ L k,
      τ < |threshold (bigSite L 20 k) {x} {y} (ψ ω) - b| ∧
      τ < |thresholdBelow (bigSite L 20 k) {x} {y} (ψ ω) - b|} ⊆ ψ ⁻¹' A := by
    intro ω hω
    refine mem_iInter.2 fun j => ?_
    have h1 := hω (e j).1 (e j).2
    push Not at h1
    obtain ⟨x, hx, y, hy, h2⟩ := h1
    refine mem_biUnion hx (mem_biUnion hy ?_)
    by_cases h3 : τ < |threshold (bigSite L 20 (e j).1) {x} {y} (ψ ω) - b|
    · exact Or.inr (h2 h3)
    · exact Or.inl (not_lt.1 h3)
  refine (measure_mono hsub).trans ((Measure.le_map_apply hψ.measurable.aemeasurable _).trans ?_)
  have hΦm : Measurable Φ := by
    have : Continuous Φ := by
      simp only [hΦ]
      fun_prop
    exact this.measurable
  rw [hlaw', Measure.map_apply hΦm hAm, Measure.prod_apply (hΦm hAm)]
  -- the probability for one square
  set p : ℝ≥0∞ := ENNReal.ofReal (K * L ^ (3 * γ / 100)) with hp
  set κ := c * c₁ * L ^ γ with hκ
  have hκ0 : 0 < κ := by
    have := Real.rpow_pos_of_pos hL0 γ
    positivity
  have hbound : ∀ g : C(Plane, ℝ), (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (Prod.mk g ⁻¹' (Φ ⁻¹' A)) ≤ p ^ n := by
    intro g
    set B : Fin n → Set ℝ := fun j => ⋃ x ∈ (hΛfin j).toFinset, ⋃ y ∈ (hΛfin j).toFinset,
      {s | |(threshold (Q j) {x} {y} g - b) + κ * s| ≤ τ} ∪
      {s | |(thresholdBelow (Q j) {x} {y} g - b) + κ * s| ≤ τ} with hB
    have hincl : Prod.mk g ⁻¹' (Φ ⁻¹' A) ⊆ univ.pi B := by
      intro t ht j _
      have htj : Φ (g, t) ∈ S j := mem_iInter.1 ht j
      have hEq : EqOn (Φ (g, t)) (fun x => g x + κ * t j) (Q j) := by
        intro x hx
        have h40 : x ∈ closedSquare (z j) (40 * L) := fun i => by
          have h1 : |x i - z j i| ≤ 20 * L / 2 := hx i
          linarith
        have h1 : ∀ l, l ≠ j → F l x = 0 := fun l hl => by
          by_contra h
          exact hl (hdisj l j x (hsupp l x h) h40)
        have h2 : F j x = L ^ γ * c₁ := by
          have h3 : L⁻¹ • (x - z j) ∈ closedSquare 0 20 := fun i => by
            have h4 : |x i - z j i| ≤ 20 * L / 2 := hx i
            rw [PiLp.zero_apply, sub_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
              abs_of_pos (inv_pos.2 hL0), inv_mul_le_iff₀ hL0]
            linarith
          exact congrArg (L ^ γ * ·) (hχ1 _ h3)
        have h5 : (∑ l, t l • F l) x = t j * F j x := by
          rw [ContinuousMap.sum_apply]
          refine (Finset.sum_eq_single j (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ j) h)
          rw [ContinuousMap.smul_apply, h1 l hl, smul_zero]
        simp only [hΦ, ContinuousMap.add_apply, ContinuousMap.smul_apply, Nat.cast_one,
          Real.sqrt_one, div_one, smul_eq_mul]
        rw [h5, h2, hκ]
        ring
      simp only [hS, mem_iUnion] at htj
      obtain ⟨x, hx, y, hy, h⟩ := htj
      simp only [hB, mem_iUnion]
      refine ⟨x, (hΛfin j).mem_toFinset.2 hx, y, (hΛfin j).mem_toFinset.2 hy, ?_⟩
      have hth := fun (f : Plane → ℝ) (hf : ContinuousOn f (Q j)) =>
        (Thresholds.proof Plane (Q j) {x} {y} f (hQc j) hf
          ⟨x, rfl, y, rfl, hjoin j x hx y hy⟩).2.1
      have e1 : threshold (Q j) {x} {y} (Φ (g, t)) =
          threshold (Q j) {x} {y} g + κ * t j := by
        rw [threshold_congr hEq, hth g g.continuous.continuousOn]
      have e2 : thresholdBelow (Q j) {x} {y} (Φ (g, t)) =
          thresholdBelow (Q j) {x} {y} g + κ * t j := by
        have h1 : EqOn (fun u => -Φ (g, t) u) (fun u => -g u + -(κ * t j)) (Q j) :=
          fun u hu => by
            have h := hEq hu
            simp only at h ⊢
            rw [h]; ring
        rw [thresholdBelow_eq, thresholdBelow_eq, threshold_congr h1,
          hth (fun u => -g u) g.continuous.neg.continuousOn]
        ring
      rcases h with h | h
      · left
        change |threshold (Q j) {x} {y} g - b + κ * t j| ≤ τ
        rw [mem_ofPred_eq, e1] at h
        rwa [sub_add_eq_add_sub]
      · right
        change |thresholdBelow (Q j) {x} {y} g - b + κ * t j| ≤ τ
        rw [mem_ofPred_eq, e2] at h
        rwa [sub_add_eq_add_sub]
    have hone : ∀ j, gaussianReal 0 1 (B j) ≤ p := by
      intro j
      set N := (hΛfin j).toFinset.card with hN
      have hq : 0 ≤ τ / κ := by
        have : 0 ≤ τ := Real.rpow_nonneg hL0.le _
        positivity
      have h1 : gaussianReal 0 1 (B j) ≤
          ∑ x ∈ (hΛfin j).toFinset, ∑ y ∈ (hΛfin j).toFinset,
            (ENNReal.ofReal (τ / κ) + ENNReal.ofReal (τ / κ)) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        exact (measure_union_le _ _).trans
          (add_le_add (gaussian_small _ hκ0) (gaussian_small _ hκ0))
      refine h1.trans ?_
      rw [Finset.sum_const, Finset.sum_const, ← hN, smul_smul, nsmul_eq_mul,
        ← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hNle : (N : ℝ) ≤ C₀ * L ^ (-(γ / 100)) := by
        refine le_trans ?_ hΛ.card_le
        rw [hN, ← ncard_eq_toFinset_card _ (hΛfin j)]
        exact_mod_cast ncard_image_le hΛ.finite
      have hNsq : (N : ℝ) ^ 2 ≤ (C₀ * L ^ (-(γ / 100))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hNle 2
      have hpow : (L ^ (-(γ / 100))) ^ 2 * τ = L ^ (3 * γ / 100) * L ^ γ := by
        rw [hτ, saddleGap, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add hL0,
          ← Real.rpow_add hL0]
        congr 1
        push_cast
        ring
      have hLγ : 0 < L ^ γ := Real.rpow_pos_of_pos hL0 _
      calc ((N * N : ℕ) : ℝ) * (τ / κ + τ / κ) = 2 * (N : ℝ) ^ 2 * (τ / κ) := by
            push_cast; ring
        _ ≤ 2 * (C₀ * L ^ (-(γ / 100))) ^ 2 * (τ / κ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNsq two_pos.le) hq
        _ = 2 * C₀ ^ 2 / (c * c₁) * (((L ^ (-(γ / 100))) ^ 2 * τ) / L ^ γ) := by
            rw [hκ]; field_simp
        _ = 2 * C₀ ^ 2 / (c * c₁) * L ^ (3 * γ / 100) := by
            rw [hpow, mul_div_cancel_right₀ _ hLγ.ne']
        _ ≤ K * L ^ (3 * γ / 100) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL0.le _)
    refine (measure_mono hincl).trans ?_
    rw [Measure.pi_pi]
    refine (Finset.prod_le_prod fun j _ => hone j).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (lintegral_mono hbound).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

end PlanarASD
