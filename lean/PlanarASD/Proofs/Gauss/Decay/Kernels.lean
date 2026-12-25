module

public import PlanarASD.Statements.Background.Gauss.Field

/-! # Shell projections, the dilation of the noise, and the shells below a length

For `DecayOfCorrelations.Stmt` and `IndependentCoordinatesTilde.Stmt`. In the noise
space the projection `Π_{>u}` of the proof of Lemma 4.6 is the restriction
to the shells `l > 3 ^ n`; the scaling is a unitary map; and the values of the shells
`l ≤ 3 ^ n` are square integrable and depend on the noise near the point. -/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace PlanarASD.Decay

section Restrict

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Multiplication by the indicator of a measurable set on `L²`. -/
noncomputable def restr (S : Set α) (hS : MeasurableSet S) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).indicator hS).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (f + g)).indicator hS).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).indicator hS).toLp _) (((Lp.memLp g).indicator hS).toLp _),
          ((Lp.memLp f).indicator hS).coeFn_toLp, ((Lp.memLp g).indicator hS).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx]
          exact h5
        · simp [Set.indicator_of_notMem hx]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (c • f)).indicator hS).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hS).toLp _),
          ((Lp.memLp f).indicator hS).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ S
        · simp [Set.indicator_of_mem hx, h4]
        · simp [Set.indicator_of_notMem hx] }
    1 (fun f => by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [((Lp.memLp f).indicator hS).coeFn_toLp] with x h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, h]
      exact norm_indicator_le_norm_self _ _)

theorem restr_coeFn (S : Set α) (hS : MeasurableSet S) (f : Lp ℝ 2 ν) :
    restr S hS f =ᵐ[ν] S.indicator f :=
  ((Lp.memLp f).indicator hS).coeFn_toLp

theorem inner_eq_integral (f g : Lp ℝ 2 ν) : ⟪f, g⟫ = ∫ x, f x * g x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change ⟪f x, g x⟫ = f x * g x
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The inner product splits into the parts in `S` and outside `S`. -/
theorem inner_split (S : Set α) (hS : MeasurableSet S) (f g : Lp ℝ 2 ν) :
    ⟪f, g⟫ = ⟪restr S hS f, restr S hS g⟫ + ⟪restr Sᶜ hS.compl f, restr Sᶜ hS.compl g⟫ := by
  rw [inner_eq_integral, inner_eq_integral, inner_eq_integral,
    ← integral_add ((Lp.memLp _).integrable_mul (Lp.memLp _))
      ((Lp.memLp _).integrable_mul (Lp.memLp _))]
  refine integral_congr_ae ?_
  filter_upwards [restr_coeFn S hS f, restr_coeFn S hS g, restr_coeFn Sᶜ hS.compl f,
    restr_coeFn Sᶜ hS.compl g] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (show x ∉ Sᶜ from not_not_intro hx)]
  · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ Sᶜ from hx)]

theorem inner_restr_left (S : Set α) (hS : MeasurableSet S) (f g : Lp ℝ 2 ν) :
    ⟪restr S hS f, restr S hS g⟫ = ⟪restr S hS f, g⟫ := by
  rw [inner_eq_integral, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [restr_coeFn S hS f, restr_coeFn S hS g] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ S <;> simp [hx]

theorem inner_restr_right (S : Set α) (hS : MeasurableSet S) (f g : Lp ℝ 2 ν) :
    ⟪restr S hS f, restr S hS g⟫ = ⟪f, restr S hS g⟫ := by
  rw [real_inner_comm, inner_restr_left, real_inner_comm]

end Restrict

section Noise

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem measurableSet_shells (J : Set ℤ) : MeasurableSet (shells J) :=
  (MeasurableSet.of_discrete (s := J)).preimage measurable_fst

/-- The variable `u` of a noise point lies in `[1/3, 1]`. -/
theorem ae_scale_mem (hμ : IsScaleMeasure μ) :
    ∀ᵐ p ∂noiseMeasure μ, p.2.1 ∈ Icc (1 / 3 : ℝ) 1 := by
  have h : ∀ᵐ u ∂μ, u ∈ Icc (1 / 3 : ℝ) 1 := by
    rw [ae_iff]
    exact hμ.concentrated
  have q : Measure.QuasiMeasurePreserving (fun p : NoisePoint => p.2.1) (noiseMeasure μ) μ :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
  exact q.ae h

theorem measurable_scale : Measurable scale := by
  unfold scale
  exact ((measurable_from_top (f := fun k : ℤ => (3 : ℝ) ^ k)).comp measurable_fst).mul
    (measurable_fst.comp measurable_snd)

theorem measurable_shellKernel {φ : Plane → ℝ} (hφ : Continuous φ) (γ : ℝ) (x : Plane) :
    Measurable (shellKernel γ φ x) := by
  unfold shellKernel
  refine (measurable_scale.pow_const γ).mul (hφ.measurable.comp ?_)
  exact (measurable_scale.inv.smul_const x).sub (measurable_snd.comp measurable_snd)

/-- The shells `l ≤ 3 ^ n` of a kernel are square integrable if the single shells are bounded by a
geometric sequence. -/
theorem memLp_shellsLe {φ : Plane → ℝ} (hφ : Continuous φ) {γ b C : ℝ} (hb : 0 < b) (hγ : b ≤ γ)
    (x : Plane)
    (hshell : ∀ k : ℤ, MemLp (partKernel (shells {k}) (shellKernel γ φ) x) 2 (noiseMeasure μ) ∧
      ∫ p, partKernel (shells {k}) (shellKernel γ φ) x p ^ 2 ∂noiseMeasure μ ≤
        C * (3 : ℝ) ^ (2 * γ * k)) (n : ℤ) :
    MemLp (partKernel (shells (Iic n)) (shellKernel γ φ) x) 2 (noiseMeasure μ) ∧
      ∫ p, partKernel (shells (Iic n)) (shellKernel γ φ) x p ^ 2 ∂noiseMeasure μ ≤
        max C 0 * (1 - (3 : ℝ) ^ (-(2 * b)))⁻¹ * (3 : ℝ) ^ (2 * γ * n) := by
  have hγ0 : 0 < γ := hb.trans_le hγ
  set q : ℝ := (3 : ℝ) ^ (-(2 * γ)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hqb : q ≤ (3 : ℝ) ^ (-(2 * b)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hb1 : (3 : ℝ) ^ (-(2 * b)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq1 : q < 1 := hqb.trans_lt hb1
  have hf : Measurable (partKernel (shells (Iic n)) (shellKernel γ φ) x) :=
    (measurable_shellKernel hφ γ x).indicator (measurableSet_shells _)
  set a : ℤ → ℝ≥0∞ := fun k =>
    ∫⁻ r, ‖shellKernel γ φ x (k, r)‖ₑ ^ 2 ∂(μ.prod (volume : Measure Plane)) with ha
  have hsplit : ∀ J : Set ℤ,
      ∫⁻ p, ‖partKernel (shells J) (shellKernel γ φ) x p‖ₑ ^ 2 ∂noiseMeasure μ =
        ∑' k, J.indicator a k := by
    intro J
    have hm : Measurable (partKernel (shells J) (shellKernel γ φ) x) :=
      (measurable_shellKernel hφ γ x).indicator (measurableSet_shells _)
    rw [noiseMeasure, lintegral_prod _ (hm.enorm.pow_const 2).aemeasurable, lintegral_count]
    refine tsum_congr fun k => ?_
    by_cases hk : k ∈ J
    · rw [Set.indicator_of_mem hk]
      refine lintegral_congr fun r => ?_
      rw [partKernel, Set.indicator_of_mem (show (k, r) ∈ shells J from hk)]
    · rw [Set.indicator_of_notMem hk]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun r => ?_)
      simp [partKernel, shells, hk]
  have hsq : ∀ (f : NoisePoint → ℝ), MemLp f 2 (noiseMeasure μ) →
      ∫⁻ p, ‖f p‖ₑ ^ 2 ∂noiseMeasure μ = ENNReal.ofReal (∫ p, f p ^ 2 ∂noiseMeasure μ) := by
    intro f hf2
    rw [ofReal_integral_eq_lintegral_ofReal hf2.integrable_sq
      (Filter.Eventually.of_forall fun p => sq_nonneg _)]
    refine lintegral_congr fun p => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hak : ∀ k, a k ≤ ENNReal.ofReal (max C 0 * (3 : ℝ) ^ (2 * γ * k)) := by
    intro k
    have h1 := hsplit {k}
    rw [tsum_eq_single k (fun j hj => Set.indicator_of_notMem (by simpa using hj) _),
      Set.indicator_of_mem (mem_singleton k)] at h1
    rw [← h1, hsq _ (hshell k).1]
    exact ENNReal.ofReal_le_ofReal ((hshell k).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by norm_num) _)))
  set B : ℝ := max C 0 * (1 - (3 : ℝ) ^ (-(2 * b)))⁻¹ * (3 : ℝ) ^ (2 * γ * n) with hB
  have hterm : ∀ j : ℕ, (3 : ℝ) ^ (2 * γ * ((n - j : ℤ) : ℝ)) = (3 : ℝ) ^ (2 * γ * n) * q ^ j := by
    intro j
    rw [hq, ← Real.rpow_natCast ((3 : ℝ) ^ (-(2 * γ))) j, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hsum : ∑' k, (Iic n).indicator a k ≤ ENNReal.ofReal B := by
    have hinj : Function.Injective fun j : ℕ => n - (j : ℤ) := fun i j h => by
      simpa using h
    have hsupp : Function.support ((Iic n).indicator a) ⊆ range fun j : ℕ => n - (j : ℤ) := by
      intro k hk
      have hkn : k ≤ n := by
        by_contra h
        exact hk (Set.indicator_of_notMem (by simpa using h) _)
      exact ⟨(n - k).toNat, by simp [Int.toNat_of_nonneg (sub_nonneg.mpr hkn)]⟩
    rw [← hinj.tsum_eq hsupp]
    have hj : ∀ j : ℕ, (Iic n).indicator a (n - (j : ℤ)) ≤
        ENNReal.ofReal (max C 0 * (3 : ℝ) ^ (2 * γ * n) * q ^ j) := by
      intro j
      rw [Set.indicator_of_mem (show n - (j : ℤ) ∈ Iic n by simp)]
      refine (hak _).trans (le_of_eq ?_)
      rw [hterm]
      congr 1
      ring
    refine (ENNReal.tsum_le_tsum hj).trans ?_
    have hs : Summable fun j : ℕ => max C 0 * (3 : ℝ) ^ (2 * γ * n) * q ^ j :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => ?_) hs, tsum_mul_left,
      tsum_geometric_of_lt_one hq0 hq1]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [hB, mul_right_comm]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
        (Real.rpow_nonneg (by norm_num) _)
      exact inv_anti₀ (by linarith) (by linarith)
    · exact mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _))
        (pow_nonneg hq0 _)
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (inv_nonneg.mpr (by linarith)))
      (Real.rpow_nonneg (by norm_num) _)
  have hle : ∫⁻ p, ‖partKernel (shells (Iic n)) (shellKernel γ φ) x p‖ₑ ^ 2 ∂noiseMeasure μ ≤
      ENNReal.ofReal B := (hsplit _).le.trans hsum
  have hmem : MemLp (partKernel (shells (Iic n)) (shellKernel γ φ) x) 2 (noiseMeasure μ) := by
    refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => sq_nonneg _)]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun p => ?_))
      (hle.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine ⟨hmem, ?_⟩
  rw [hsq _ hmem] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hle

/-- The shift of the shell index by `m`. -/
def shiftShell (m : ℤ) (p : NoisePoint) : NoisePoint := (p.1 + m, p.2)

theorem measurePreserving_shiftShell (m : ℤ) :
    MeasurePreserving (shiftShell m) (noiseMeasure μ) (noiseMeasure μ) :=
  (measurePreserving_add_right (Measure.count : Measure ℤ) m).prod (MeasurePreserving.id _)

/-- The unitary map of the noise space that shifts the shells by `m`: the scaling of the proof of
Lemma 4.6. -/
noncomputable def dil (m : ℤ) : NoiseSpace μ →ₗᵢ[ℝ] NoiseSpace μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (shiftShell m) (measurePreserving_shiftShell m)

theorem dil_coeFn (m : ℤ) (f : NoiseSpace μ) :
    dil m f =ᵐ[noiseMeasure μ] f ∘ shiftShell m :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_shiftShell m)

/-- The dilation commutes with the restriction to the long shells. -/
theorem dil_restr (m n : ℤ) (f : NoiseSpace μ) :
    dil m (restr (shells (Ioi n)) (measurableSet_shells _) f) =
      restr (shells (Ioi (n - m))) (measurableSet_shells _) (dil m f) := by
  refine Lp.ext ?_
  have h1 := dil_coeFn m (restr (shells (Ioi n)) (measurableSet_shells _) f)
  have h2 := (measurePreserving_shiftShell (μ := μ) m).quasiMeasurePreserving.ae
    (restr_coeFn (shells (Ioi n)) (measurableSet_shells _) f)
  filter_upwards [h1, h2, restr_coeFn (shells (Ioi (n - m))) (measurableSet_shells _) (dil m f),
    dil_coeFn m f] with p e1 e2 e3 e4
  rw [e1, Function.comp_apply, e2, e3]
  have hiff : shiftShell m p ∈ shells (Ioi n) ↔ p ∈ shells (Ioi (n - m)) := by
    change n < p.1 + m ↔ n - m < p.1
    omega
  by_cases hp : p ∈ shells (Ioi (n - m))
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hiff.mpr hp), e4, Function.comp_apply]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hiff.mp hp)]

/-- Scaling of the shell kernel, for a positive scale. -/
theorem shellKernel_shiftShell (γ : ℝ) (φ : Plane → ℝ) (m : ℤ) (x : Plane) {p : NoisePoint}
    (hp : 0 ≤ p.2.1) :
    shellKernel γ φ x (shiftShell m p) =
      ((3 : ℝ) ^ m) ^ γ * shellKernel γ φ (((3 : ℝ) ^ m)⁻¹ • x) p := by
  have h3 : (0 : ℝ) < 3 ^ m := zpow_pos (by norm_num) _
  have hs : scale (shiftShell m p) = (3 : ℝ) ^ m * scale p := by
    change (3 : ℝ) ^ (p.1 + m) * p.2.1 = (3 : ℝ) ^ m * ((3 : ℝ) ^ p.1 * p.2.1)
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    ring
  have hs0 : 0 ≤ scale p := mul_nonneg (zpow_pos (by norm_num) _).le hp
  unfold shellKernel
  rw [hs, Real.mul_rpow h3.le hs0, smul_smul, mul_inv_rev, mul_assoc]
  rfl

/-- The shells `l ≤ 3 ^ n` of two points that are far apart use disjoint parts of the noise. -/
theorem shellKernel_mul_eq_zero {φ : Plane → ℝ} {A₀ γ : ℝ} (hA : ∀ v, A₀ ≤ ‖v‖ → φ v = 0)
    {x x' : Plane} {n : ℤ} (hxx : 2 * A₀ * (3 : ℝ) ^ n ≤ ‖x - x'‖) {p : NoisePoint}
    (hA0 : 0 ≤ A₀) (hp : p.2.1 ∈ Icc (1 / 3 : ℝ) 1) :
    partKernel (shells (Iic n)) (shellKernel γ φ) x p *
      partKernel (shells (Iic n)) (shellKernel γ φ) x' p = 0 := by
  by_cases hn : p ∈ shells (Iic n)
  swap
  · simp [partKernel, hn]
  rw [partKernel, partKernel, Set.indicator_of_mem hn, Set.indicator_of_mem hn]
  have hs : 0 < scale p :=
    mul_pos (zpow_pos (by norm_num) _) (lt_of_lt_of_le (by norm_num) hp.1)
  have hsn : scale p ≤ (3 : ℝ) ^ n := by
    have h1 : (3 : ℝ) ^ p.1 ≤ 3 ^ n := zpow_le_zpow_right₀ (by norm_num) hn
    calc scale p ≤ (3 : ℝ) ^ p.1 * 1 :=
          mul_le_mul_of_nonneg_left hp.2 (zpow_pos (by norm_num) _).le
      _ ≤ 3 ^ n := by rwa [mul_one]
  have near : ∀ z : Plane, shellKernel γ φ z p ≠ 0 → ‖z - scale p • p.2.2‖ < A₀ * 3 ^ n := by
    intro z hz
    have h1 : ‖(scale p)⁻¹ • z - p.2.2‖ < A₀ := by
      by_contra h
      exact hz (by rw [shellKernel, hA _ (not_lt.mp h), mul_zero])
    have h2 : z - scale p • p.2.2 = scale p • ((scale p)⁻¹ • z - p.2.2) := by
      rw [smul_sub, smul_inv_smul₀ hs.ne']
    have h3 : ‖z - scale p • p.2.2‖ < scale p * A₀ := by
      rw [h2, norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_lt_mul_of_pos_left h1 hs
    calc ‖z - scale p • p.2.2‖ < scale p * A₀ := h3
      _ ≤ 3 ^ n * A₀ := mul_le_mul_of_nonneg_right hsn hA0
      _ = A₀ * 3 ^ n := mul_comm _ _
  by_contra h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  have h3 := norm_sub_le_norm_sub_add_norm_sub x (scale p • p.2.2) x'
  rw [norm_sub_rev (scale p • p.2.2) x'] at h3
  linarith [near x h1, near x' h2]

end Noise

end PlanarASD.Decay
