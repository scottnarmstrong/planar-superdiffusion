module

public import PlanarASD.Defs.Field
public import Mathlib.Analysis.Fourier.FourierTransform
import PlanarASD.Proofs.Gauss.Shift.Fourier
import PlanarASD.Proofs.Gauss.Shift.Gagliardo
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Data.Int.Log

/-! # The Fourier multiplier of the shifts

Tool for `SmoothShift`: the multiplier `w` of (4.9), proof of Lemma 4.4. The
square norm of a combination of kernels is at least `∫ |S(ξ)|² w(ξ) dξ`, where `S` is the
trigonometric sum of the points, and `w(ξ) ≥ c |ξ|^{-2-2γ}`, also with the shells `l ≤ 1` only and
`1 + |ξ|` in place of `|ξ|`. -/

public section

open MeasureTheory Set
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace PlanarASD.Shift

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- The transform of a kernel function. -/
@[expose] noncomputable def kernelHat (φ : E₂ → ℝ) : E₂ → ℂ := 𝓕 fun y => (φ y : ℂ)

theorem continuous_kernelHat {φ : E₂ → ℝ} (hφ : IsKernel φ) : Continuous (kernelHat φ) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun y => (φ y : ℂ) := Complex.ofRealCLM.contDiff.comp hφ.contDiff
  have hc : HasCompactSupport fun y => (φ y : ℂ) :=
    hφ.hasCompactSupport.comp_left Complex.ofReal_zero
  exact (𝓕 (hc.toSchwartzMap hs) : SchwartzMap E₂ ℂ).continuous

private theorem kernelHat_zero {φ : E₂ → ℝ} (hφ : IsKernel φ) : kernelHat φ 0 ≠ 0 := by
  have : kernelHat φ 0 = ((∫ y, φ y : ℝ) : ℂ) := by
    rw [kernelHat, Real.fourier_eq, ← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by simp)
  rw [this]
  exact_mod_cast hφ.integral_ne_zero

/-- Plancherel's theorem for a combination of translates of `φ (· / λ)`, in the variables of the
noise: (4.9) for one `λ`. -/
theorem lintegral_sum_translates {φ : E₂ → ℝ} (hφ : IsKernel φ) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (x : ι → E₂) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y, ‖∑ i, (c i : ℂ) * (φ (y - r⁻¹ • x i) : ℂ)‖ₑ ^ 2 =
      ENNReal.ofReal (r ^ 2) * ∫⁻ ξ, ‖kernelHat φ (r • ξ)‖ₑ ^ 2 *
        ‖∑ i, (c i : ℂ) * (𝐞 (-⟪x i, ξ⟫) : ℂ)‖ₑ ^ 2 := by
  set g : E₂ → ℂ := fun y => (φ y : ℂ) with hg
  have hs : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp hφ.contDiff
  have hc : HasCompactSupport g := hφ.hasCompactSupport.comp_left Complex.ofReal_zero
  set t : ι → E₂ → ℂ := fun i y => (c i : ℂ) * g (y + -(r⁻¹ • x i)) with ht
  have hts : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (t i) := fun i =>
    contDiff_const.mul (hs.comp (contDiff_id.add contDiff_const))
  have htc : ∀ i, HasCompactSupport (t i) := fun i =>
    (hc.comp_homeomorph (Homeomorph.addRight (-(r⁻¹ • x i)))).mul_left (f := fun _ => (c i : ℂ))
  have hti : ∀ i, Integrable (t i) := fun i =>
    (hts i).continuous.integrable_of_hasCompactSupport (htc i)
  have hsumc : HasCompactSupport fun y => ∑ i, t i y :=
    HasCompactSupport.intro (isCompact_iUnion fun i => (htc i).isCompact) fun z hz =>
      Finset.sum_eq_zero fun i _ =>
        image_eq_zero_of_notMem_tsupport fun h => hz (mem_iUnion.2 ⟨i, h⟩)
  have hF : ∀ η, 𝓕 (fun y => ∑ i, t i y) η =
      kernelHat φ η * ∑ i, (c i : ℂ) * (𝐞 (-⟪r⁻¹ • x i, η⟫) : ℂ) := by
    intro η
    have h1 : 𝓕 (fun y => ∑ i, t i y) η = ∑ i, 𝓕 (t i) η := by
      simp only [Real.fourier_eq, Finset.smul_sum]
      exact integral_finsetSum _ fun i _ => (Real.fourierIntegral_convergent_iff η).2 (hti i)
    have h2 : ∀ i, 𝓕 (t i) η =
        (c i : ℂ) * ((𝐞 (-⟪r⁻¹ • x i, η⟫) : ℂ) * kernelHat φ η) := by
      intro i
      have h3 : 𝓕 (t i) η = (c i : ℂ) * 𝓕 (fun y => g (y + -(r⁻¹ • x i))) η := by
        simp only [Real.fourier_eq, ht]
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun v => by
          simp only [Circle.smul_def, smul_eq_mul]
          ring)
      rw [h3, fourier_comp_add, inner_neg_left]
      rfl
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h2]; ring
  have h1 : ∫⁻ y, ‖∑ i, (c i : ℂ) * (φ (y - r⁻¹ • x i) : ℂ)‖ₑ ^ 2 =
      ∫⁻ y, ‖∑ i, t i y‖ₑ ^ 2 := by
    simp only [ht, hg, sub_eq_add_neg]
  have h2 : ∫⁻ y, ‖∑ i, t i y‖ₑ ^ 2 = ∫⁻ η, ‖𝓕 (fun y => ∑ i, t i y) η‖ₑ ^ 2 :=
    (lintegral_enorm_sq_fourier (ContDiff.sum fun i _ => hts i) hsumc).symm
  set G : E₂ → ℝ≥0∞ := fun η => ‖kernelHat φ η‖ₑ ^ 2 *
    ‖∑ i, (c i : ℂ) * (𝐞 (-⟪r⁻¹ • x i, η⟫) : ℂ)‖ₑ ^ 2 with hG
  have hGm : Measurable G := by
    have h3 : Continuous fun η : E₂ => ∑ i, (c i : ℂ) * (𝐞 (-⟪r⁻¹ • x i, η⟫) : ℂ) := by
      fun_prop
    exact ((continuous_kernelHat hφ).measurable.enorm.pow_const 2).mul
      (h3.measurable.enorm.pow_const 2)
  have h4 : ∫⁻ η, ‖𝓕 (fun y => ∑ i, t i y) η‖ₑ ^ 2 = ∫⁻ η, G η :=
    lintegral_congr fun η => by rw [hF, enorm_mul, mul_pow]
  have h5 : ∀ ξ, G (r • ξ) = ‖kernelHat φ (r • ξ)‖ₑ ^ 2 *
      ‖∑ i, (c i : ℂ) * (𝐞 (-⟪x i, ξ⟫) : ℂ)‖ₑ ^ 2 := by
    intro ξ
    have h6 : ∀ i, ⟪r⁻¹ • x i, r • ξ⟫ = ⟪x i, ξ⟫ := fun i => by
      rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hr.ne']
    simp only [hG, h6]
  rw [h1, h2, h4]
  simp_rw [← h5]
  rw [lintegral_comp_smul_plane hGm hr, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'),
    ENNReal.ofReal_one, one_mul]

/-- One shell of the multiplier `w` of (4.9). -/
private noncomputable def shellWeight (φ : E₂ → ℝ) (μ : Measure ℝ) (γ : ℝ) (k : ℤ) (ξ : E₂) :
    ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (((3 : ℝ) ^ k * u) ^ (2 * γ + 2)) *
    ‖kernelHat φ (((3 : ℝ) ^ k * u) • ξ)‖ₑ ^ 2 ∂μ

/-- The lower bound of the multiplier: one shell is enough. -/
private theorem le_shellWeight {φ : E₂ → ℝ} (hφ : IsKernel φ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : IsScaleMeasure μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ (ξ : E₂) (K : ℝ), 0 < K → ‖ξ‖ ≤ K →
      ∃ k : ℤ, (1 ≤ K → k ≤ 0) ∧
        ENNReal.ofReal (c * K ^ (-(2 + 2 * γ))) ≤ shellWeight φ μ γ k ξ := by
  set a : ℝ := ‖kernelHat φ 0‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 (kernelHat_zero hφ)
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ η : E₂, ‖η‖ ≤ δ →
      a / 2 ≤ ‖kernelHat φ η‖ := by
    have h1 : ∀ᶠ η in nhds (0 : E₂), a / 2 < ‖kernelHat φ η‖ :=
      (continuous_kernelHat hφ).norm.continuousAt.eventually_const_lt
        (show a / 2 < ‖kernelHat φ 0‖ by linarith [ha])
    obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun η hη => (h2 ?_).le⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hη.trans (min_le_left _ _)
  set m : ℝ := μ.real (Icc (1 / 3) 1) with hm
  have hμI : μ (Icc (1 / 3) 1) ≠ 0 := by
    intro h0
    refine hμ.ne_zero (Measure.measure_univ_eq_zero.1 ?_)
    rw [← measure_add_measure_compl (μ := μ) (measurableSet_Icc (a := (1 : ℝ) / 3) (b := 1)),
      h0, hμ.concentrated, add_zero]
  have hm0 : 0 < m := ENNReal.toReal_pos hμI (measure_ne_top _ _)
  refine ⟨(a / 2) ^ 2 * (δ / 9) ^ 4 * m, by positivity, fun γ hγ ξ K hK hξ => ?_⟩
  set k : ℤ := Int.log 3 (δ / K) with hk
  have hq : 0 < δ / K := div_pos hδ0 hK
  have h1 : (3 : ℝ) ^ k ≤ δ / K := by
    exact_mod_cast Int.zpow_log_le_self (b := 3) (by norm_num) hq
  have h2 : δ / K < (3 : ℝ) ^ (k + 1) := by
    exact_mod_cast Int.lt_zpow_succ_log_self (b := 3) (by norm_num) (δ / K)
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  refine ⟨k, fun hK1 => ?_, ?_⟩
  · have : (3 : ℝ) ^ k ≤ 3 ^ (0 : ℤ) := by
      rw [zpow_zero]
      exact h1.trans ((div_le_one hK).2 (hδ1.trans hK1))
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 this
  set v : ℝ := (a / 2) ^ 2 * (δ / 9) ^ 4 * K ^ (-(2 + 2 * γ)) with hv
  have hpt : ∀ u ∈ Icc (1 / 3 : ℝ) 1, ENNReal.ofReal v ≤
      ENNReal.ofReal (((3 : ℝ) ^ k * u) ^ (2 * γ + 2)) *
        ‖kernelHat φ (((3 : ℝ) ^ k * u) • ξ)‖ₑ ^ 2 := by
    intro u hu
    set l : ℝ := (3 : ℝ) ^ k * u with hl
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have hl0 : 0 < l := mul_pos h3k hu0
    have hln : ‖l • ξ‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg hl0.le]
      calc l * ‖ξ‖ ≤ (3 : ℝ) ^ k * K :=
            mul_le_mul (mul_le_of_le_one_right h3k.le hu.2) hξ (norm_nonneg _) h3k.le
        _ ≤ δ := (le_div_iff₀ hK).1 h1
    have hlow : δ / 9 / K ≤ l := by
      have h4 : δ / K < 3 ^ k * 3 := by rwa [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at h2
      have h5 : (3 : ℝ) ^ k * (1 / 3) ≤ l := mul_le_mul_of_nonneg_left hu.1 h3k.le
      have h6 : δ / 9 / K = δ / K / 9 := by ring
      linarith
    have hpow : (δ / 9) ^ 4 * K ^ (-(2 + 2 * γ)) ≤ l ^ (2 * γ + 2) := by
      have hd9 : 0 < δ / 9 := by positivity
      have h7 : (δ / 9 / K) ^ (2 * γ + 2) =
          (δ / 9) ^ (2 * γ + 2) * K ^ (-(2 + 2 * γ)) := by
        rw [Real.div_rpow hd9.le hK.le, Real.rpow_neg hK.le, div_eq_mul_inv, add_comm (2 * γ)]
      have h8 : (δ / 9) ^ 4 ≤ (δ / 9) ^ (2 * γ + 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hd9 (by linarith)
          (by push_cast; linarith [hγ.2])
      calc (δ / 9) ^ 4 * K ^ (-(2 + 2 * γ))
          ≤ (δ / 9) ^ (2 * γ + 2) * K ^ (-(2 + 2 * γ)) :=
            mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hK.le _)
        _ = (δ / 9 / K) ^ (2 * γ + 2) := h7.symm
        _ ≤ l ^ (2 * γ + 2) :=
            Real.rpow_le_rpow (by positivity) hlow (by linarith [hγ.1])
    have hhat : ENNReal.ofReal ((a / 2) ^ 2) ≤ ‖kernelHat φ (l • ξ)‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hδ _ hln) 2)
    have h9 : ENNReal.ofReal v =
        ENNReal.ofReal ((δ / 9) ^ 4 * K ^ (-(2 + 2 * γ))) * ENNReal.ofReal ((a / 2) ^ 2) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hK.le _)), hv]
      congr 1
      ring
    rw [h9]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) hhat
  have hae : ∀ᵐ u ∂μ.restrict (Icc (1 / 3) 1), ENNReal.ofReal v ≤
      ENNReal.ofReal (((3 : ℝ) ^ k * u) ^ (2 * γ + 2)) *
        ‖kernelHat φ (((3 : ℝ) ^ k * u) • ξ)‖ₑ ^ 2 :=
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hpt)
  have h10 : ENNReal.ofReal ((a / 2) ^ 2 * (δ / 9) ^ 4 * m * K ^ (-(2 + 2 * γ))) =
      ∫⁻ _ in Icc (1 / 3 : ℝ) 1, ENNReal.ofReal v ∂μ := by
    rw [setLIntegral_const, hm, ← ofReal_measureReal (measure_ne_top _ _),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hK.le _))]
    congr 1
    ring
  rw [h10]
  exact (lintegral_mono_ae hae).trans (setLIntegral_le_lintegral _ _)

/-- A combination of kernels, whose transform in `y` on the shells `J` has the sum `S`, has a
square norm of at least `c ∫ |S(ξ)|² K(ξ)^{-2-2γ} dξ`. -/
theorem le_lintegral_noise {φ : E₂ → ℝ} (hφ : IsKernel φ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : IsScaleMeasure μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ (J : Set ℤ) (K : E₂ → ℝ), Measurable K →
      (∀ ξ, ξ ≠ 0 → 0 < K ξ ∧ ‖ξ‖ ≤ K ξ ∧ ∀ k : ℤ, (1 ≤ K ξ → k ≤ 0) → k ∈ J) →
      ∀ (S : E₂ → ℂ), Measurable S → ∀ m : NoisePoint → ℝ, Measurable m →
      (∀ k ∈ J, ∀ u ∈ Icc (1 / 3 : ℝ) 1, ∫⁻ y : E₂, ‖m (k, u, y)‖ₑ ^ 2 =
        ENNReal.ofReal (((3 : ℝ) ^ k * u) ^ (2 * γ + 2)) *
          ∫⁻ ξ, ‖kernelHat φ (((3 : ℝ) ^ k * u) • ξ)‖ₑ ^ 2 * ‖S ξ‖ₑ ^ 2) →
      ENNReal.ofReal c * ∫⁻ ξ, ‖S ξ‖ₑ ^ 2 * ENNReal.ofReal (K ξ ^ (-(2 + 2 * γ))) ≤
        ∫⁻ p, ‖m p‖ₑ ^ 2 ∂noiseMeasure μ := by
  obtain ⟨c, hc, hw⟩ := le_shellWeight hφ hμ
  refine ⟨c, hc, fun γ hγ J K hKm hK S hSm m hmm hm => ?_⟩
  have hI : ∀ᵐ u ∂μ, u ∈ Icc (1 / 3 : ℝ) 1 := mem_ae_iff.2 hμ.concentrated
  have hhat := (continuous_kernelHat hφ).measurable
  have hw2 : ∀ k : ℤ, Measurable fun p : ℝ × E₂ =>
      ENNReal.ofReal (((3 : ℝ) ^ k * p.1) ^ (2 * γ + 2)) *
        ‖kernelHat φ (((3 : ℝ) ^ k * p.1) • p.2)‖ₑ ^ 2 := by
    intro k
    have h1 : Measurable fun p : ℝ × E₂ => ((3 : ℝ) ^ k * p.1) • p.2 :=
      (measurable_fst.const_mul _).smul measurable_snd
    exact (((measurable_fst.const_mul _).pow_const _).ennreal_ofReal).mul
      ((hhat.comp h1).enorm.pow_const 2)
  have hwm : ∀ k : ℤ, Measurable (shellWeight φ μ γ k) := fun k =>
    Measurable.lintegral_prod_left' (hw2 k)
  have hshell : ∀ k ∈ J, ∫⁻ q : ℝ × E₂, ‖m (k, q.1, q.2)‖ₑ ^ 2 ∂μ.prod volume =
      ∫⁻ ξ, ‖S ξ‖ₑ ^ 2 * shellWeight φ μ γ k ξ := by
    intro k hk
    have h1 : Measurable fun q : ℝ × E₂ => ‖m (k, q.1, q.2)‖ₑ ^ 2 :=
      ((hmm.comp measurable_prodMk_left).enorm).pow_const 2
    have h2 : Measurable fun p : ℝ × E₂ =>
        (ENNReal.ofReal (((3 : ℝ) ^ k * p.1) ^ (2 * γ + 2)) *
          ‖kernelHat φ (((3 : ℝ) ^ k * p.1) • p.2)‖ₑ ^ 2) * ‖S p.2‖ₑ ^ 2 :=
      (hw2 k).mul ((hSm.comp measurable_snd).enorm.pow_const 2)
    have h3 : ∀ᵐ u ∂μ, ∫⁻ y : E₂, ‖m (k, u, y)‖ₑ ^ 2 =
        ∫⁻ ξ, (ENNReal.ofReal (((3 : ℝ) ^ k * u) ^ (2 * γ + 2)) *
          ‖kernelHat φ (((3 : ℝ) ^ k * u) • ξ)‖ₑ ^ 2) * ‖S ξ‖ₑ ^ 2 := by
      filter_upwards [hI] with u hu
      rw [hm k hk u hu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun ξ => (mul_assoc _ _ _).symm
    rw [lintegral_prod _ h1.aemeasurable, lintegral_congr_ae h3,
      lintegral_lintegral_swap h2.aemeasurable]
    refine lintegral_congr fun ξ => ?_
    have h4 : Measurable fun u => ENNReal.ofReal (((3 : ℝ) ^ k * u) ^ (2 * γ + 2)) *
        ‖kernelHat φ (((3 : ℝ) ^ k * u) • ξ)‖ₑ ^ 2 := (hw2 k).comp measurable_prodMk_right
    rw [lintegral_mul_const _ h4, mul_comm]
    rfl
  have hSw : ∀ k : ℤ, Measurable fun ξ => ‖S ξ‖ₑ ^ 2 * shellWeight φ μ γ k ξ := fun k =>
    (hSm.enorm.pow_const 2).mul (hwm k)
  have htot : ∫⁻ p, ‖m p‖ₑ ^ 2 ∂noiseMeasure μ =
      ∑' k : ℤ, ∫⁻ q : ℝ × E₂, ‖m (k, q.1, q.2)‖ₑ ^ 2 ∂μ.prod volume := by
    rw [noiseMeasure, lintegral_prod _ (hmm.enorm.pow_const 2).aemeasurable, lintegral_count]
  rw [htot, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  classical
  have hle : ∫⁻ ξ, ∑' k : ℤ, J.indicator (fun k => ‖S ξ‖ₑ ^ 2 * shellWeight φ μ γ k ξ) k ≤
      ∑' k : ℤ, ∫⁻ q : ℝ × E₂, ‖m (k, q.1, q.2)‖ₑ ^ 2 ∂μ.prod volume := by
    have h1 : ∀ k : ℤ, Measurable fun ξ =>
        J.indicator (fun k => ‖S ξ‖ₑ ^ 2 * shellWeight φ μ γ k ξ) k := by
      intro k
      by_cases hk : k ∈ J
      · simp only [indicator_of_mem hk]
        exact hSw k
      · simp only [indicator_of_notMem hk]
        exact measurable_const
    rw [lintegral_tsum fun k => (h1 k).aemeasurable]
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases hk : k ∈ J
    · simp only [indicator_of_mem hk]
      exact (hshell k hk).ge
    · simp [indicator_of_notMem hk]
  refine le_trans (lintegral_mono_ae ?_) hle
  have h0 : ∀ᵐ ξ : E₂, ξ ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with ξ hξ
  obtain ⟨hK0, hKξ, hKJ⟩ := hK ξ hξ
  obtain ⟨k, hk0, hk⟩ := hw γ hγ ξ (K ξ) hK0 hKξ
  refine le_trans ?_ (ENNReal.le_tsum k)
  rw [indicator_of_mem (hKJ k hk0)]
  rw [ENNReal.ofReal_mul hc.le] at hk
  calc ENNReal.ofReal c * (‖S ξ‖ₑ ^ 2 * ENNReal.ofReal (K ξ ^ (-(2 + 2 * γ))))
      = ‖S ξ‖ₑ ^ 2 * (ENNReal.ofReal c * ENNReal.ofReal (K ξ ^ (-(2 + 2 * γ)))) := by ring
    _ ≤ ‖S ξ‖ₑ ^ 2 * shellWeight φ μ γ k ξ := mul_le_mul_right hk _

end PlanarASD.Shift
