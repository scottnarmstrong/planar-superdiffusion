module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Background.Gauss.Shift
import PlanarASD.Proofs.Gauss.Shift.Multiplier
import PlanarASD.Proofs.Gauss.Shift.Duality

/-! # Shifts by smooth functions

Proof of `SmoothShift.Stmt` (Lemma 4.4 (i)), from `KernelIncrement.Stmt`. The paper writes `h` as an
explicit function; here `h` is the representative of the functional `g_x ↦ F x - F 0` on the span
of the kernels, and the bound of this functional uses only the lower bound of the multiplier and the
inequality of Cauchy and Schwarz. The constant does not depend on `b`. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace PlanarASD.Shift

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private theorem measurable_shellKernel {φ : E₂ → ℝ} (hφ : IsKernel φ) (γ : ℝ) (x : E₂) :
    Measurable (shellKernel γ φ x) := by
  have h3 : Measurable fun p : NoisePoint => (3 : ℝ) ^ p.1 :=
    (measurable_from_top (f := fun k : ℤ => (3 : ℝ) ^ k)).comp measurable_fst
  have hs : Measurable scale := h3.mul (measurable_fst.comp measurable_snd)
  exact (hs.pow_const γ).mul (hφ.contDiff.continuous.measurable.comp
    ((hs.inv.smul_const x).sub (measurable_snd.comp measurable_snd)))

private theorem measurableSet_shells (J : Set ℤ) : MeasurableSet (shells J) :=
  measurable_fst (MeasurableSet.of_discrete (s := J))

private theorem measurable_streamKernel {φ : E₂ → ℝ} (hφ : IsKernel φ) (γ : ℝ) (x : E₂) :
    Measurable (streamKernel γ φ x) :=
  (measurable_shellKernel hφ γ x).sub (measurable_shellKernel hφ γ 0)

/-- The square of the norm in `L²` as a lower integral. -/
private theorem lintegral_enorm_sq_Lp {μ : Measure ℝ} (g : NoiseSpace μ) :
    ∫⁻ p, ‖g p‖ₑ ^ 2 ∂noiseMeasure μ = ENNReal.ofReal (‖g‖ ^ 2) := by
  have h1 : ‖g‖ ^ 2 = ∫ p, g p ^ 2 ∂noiseMeasure μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by simp [pow_two])
  rw [h1, ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).integrable_sq
    (Filter.Eventually.of_forall fun p => sq_nonneg _)]
  exact lintegral_congr fun p => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- The transform in `y` of a combination of kernels, on one shell and at one `u`. -/
private theorem lintegral_kernel_sum {φ : E₂ → ℝ} (hφ : IsKernel φ) {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (x : ι → E₂) (t γ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y : E₂, ‖∑ i, a i * (r ^ γ * (φ (r⁻¹ • x i - y) - t * φ (-y)))‖ₑ ^ 2 =
      ENNReal.ofReal (r ^ (2 * γ + 2)) * ∫⁻ ξ, ‖kernelHat φ (r • ξ)‖ₑ ^ 2 *
        ‖∑ i, (a i : ℂ) * ((𝐞 (-⟪x i, ξ⟫) : ℂ) - t)‖ₑ ^ 2 := by
  set c : ι ⊕ ι → ℝ := Sum.elim a fun i => -(t * a i) with hc
  set z : ι ⊕ ι → E₂ := Sum.elim x fun _ => 0 with hz
  have h1 : ∀ y : E₂, ‖∑ i, a i * (r ^ γ * (φ (r⁻¹ • x i - y) - t * φ (-y)))‖ₑ ^ 2 =
      ENNReal.ofReal ((r ^ γ) ^ 2) *
        ‖∑ j, (c j : ℂ) * (φ (y - r⁻¹ • z j) : ℂ)‖ₑ ^ 2 := by
    intro y
    have h2 : ∑ i, a i * (r ^ γ * (φ (r⁻¹ • x i - y) - t * φ (-y))) =
        r ^ γ * ∑ j, c j * φ (y - r⁻¹ • z j) := by
      have h3 : ∀ v : E₂, φ (v - y) = φ (y - v) := fun v => hφ.radial _ _ (norm_sub_rev _ _)
      have h4 : φ (-y) = φ y := hφ.radial _ _ (norm_neg y)
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc, hz, Sum.elim_inl, Sum.elim_inr, smul_zero, sub_zero, h3, h4]
      ring
    have h5 : ∑ j, (c j : ℂ) * (φ (y - r⁻¹ • z j) : ℂ) =
        ((∑ j, c j * φ (y - r⁻¹ • z j) : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, h5, ← ofReal_norm ((_ : ℝ) : ℂ), Complex.norm_real, ofReal_norm, enorm_mul,
      mul_pow, Real.enorm_of_nonneg (Real.rpow_nonneg hr.le _),
      ENNReal.ofReal_pow (Real.rpow_nonneg hr.le _)]
  have h6 : ∀ ξ : E₂, ∑ j, (c j : ℂ) * (𝐞 (-⟪z j, ξ⟫) : ℂ) =
      ∑ i, (a i : ℂ) * ((𝐞 (-⟪x i, ξ⟫) : ℂ) - t) := by
    intro ξ
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc, hz, Sum.elim_inl, Sum.elim_inr, inner_zero_left, neg_zero,
      AddChar.map_zero_eq_one, Circle.coe_one]
    push_cast
    ring
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sum_translates hφ c z hr,
    ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [h6]
  congr 2
  rw [Real.rpow_add hr, Real.rpow_two, two_mul, Real.rpow_add hr, pow_two (r ^ γ)]

/-- The shift for a family of kernels `m` that agree with `λ^γ (φ(x/λ - y) - t φ(-y))` on the
shells `J`. -/
private theorem exists_shift_aux {φ : E₂ → ℝ} (hφ : IsKernel φ) {μ : Measure ℝ}
    {γ c : ℝ} (hc : 0 < c) (t : ℝ) (J : Set ℤ) (K : E₂ → ℝ) (hKm : Measurable K)
    (hK : ∀ ξ, ξ ≠ 0 → 0 < K ξ)
    (hlow : ∀ (S : E₂ → ℂ), Measurable S → ∀ m : NoisePoint → ℝ, Measurable m →
      (∀ k ∈ J, ∀ u ∈ Icc (1 / 3 : ℝ) 1, ∫⁻ y : E₂, ‖m (k, u, y)‖ₑ ^ 2 =
        ENNReal.ofReal (((3 : ℝ) ^ k * u) ^ (2 * γ + 2)) *
          ∫⁻ ξ, ‖kernelHat φ (((3 : ℝ) ^ k * u) • ξ)‖ₑ ^ 2 * ‖S ξ‖ₑ ^ 2) →
      ENNReal.ofReal c * ∫⁻ ξ, ‖S ξ‖ₑ ^ 2 * ENNReal.ofReal (K ξ ^ (-(2 + 2 * γ))) ≤
        ∫⁻ p, ‖m p‖ₑ ^ 2 ∂noiseMeasure μ)
    (m : E₂ → NoisePoint → ℝ) (hmm : ∀ x, Measurable (m x))
    (hmL : ∀ x, MemLp (m x) 2 (noiseMeasure μ))
    (hm : ∀ x, ∀ k ∈ J, ∀ u ∈ Icc (1 / 3 : ℝ) 1, ∀ y : E₂, m x (k, u, y) =
      ((3 : ℝ) ^ k * u) ^ γ * (φ (((3 : ℝ) ^ k * u)⁻¹ • x - y) - t * φ (-y)))
    {F : E₂ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    {N : ℝ≥0∞} (hN : N ≠ ∞)
    (hFN : ∫⁻ ξ, ‖𝓕 (fun x => (F x : ℂ)) ξ‖ₑ ^ 2 *
      ENNReal.ofReal (K ξ ^ (2 + 2 * γ)) ≤ N) :
    ∃ h : NoiseSpace μ, ‖h‖ₑ ^ 2 ≤ ENNReal.ofReal c⁻¹ * N ∧
      ∀ x, ∫ p, m x p * h p ∂noiseMeasure μ = F x - t * F 0 := by
  set e : E₂ → NoiseSpace μ := fun x => (hmL x).toLp (m x) with he
  have hb : ∀ (s : Finset E₂) (a : E₂ → ℝ),
      (∑ x ∈ s, a x * (F x - t * F 0)) ^ 2 ≤
        c⁻¹ * N.toReal * ‖∑ x ∈ s, a x • e x‖ ^ 2 := by
    intro s a
    set S : E₂ → ℂ := fun ξ => ∑ x ∈ s, (a x : ℂ) * ((𝐞 (-⟪x, ξ⟫) : ℂ) - t) with hS
    set f : NoisePoint → ℝ := fun p => ∑ x ∈ s, a x * m x p with hf
    have hfm : Measurable f := Finset.measurable_fun_sum _ fun x _ => (hmm x).const_mul _
    have hSm : Measurable S := by
      have : Continuous S := by rw [hS]; fun_prop
      exact this.measurable
    have hae : f =ᵐ[noiseMeasure μ] (∑ x ∈ s, a x • e x : NoiseSpace μ) := by
      have h1 : ∀ᵐ p ∂noiseMeasure μ, ∀ x ∈ s,
          (a x • e x : NoiseSpace μ) p = a x * m x p := by
        refine (ae_ball_iff s.countable_toSet).2 fun x _ => ?_
        filter_upwards [Lp.coeFn_smul (a x) (e x), (hmL x).coeFn_toLp] with p h2 h3
        rw [h2, Pi.smul_apply, smul_eq_mul]
        exact congrArg _ h3
      filter_upwards [h1, Lp.coeFn_finsetSum s fun x => a x • e x] with p h2 h3
      rw [h3, Finset.sum_apply]
      exact (Finset.sum_congr rfl h2).symm
    have hfn : ∫⁻ p, ‖f p‖ₑ ^ 2 ∂noiseMeasure μ =
        ENNReal.ofReal (‖∑ x ∈ s, a x • e x‖ ^ 2) := by
      rw [← lintegral_enorm_sq_Lp]
      exact lintegral_congr_ae (hae.mono fun p hp => by simp only [hp])
    have h1 : ENNReal.ofReal c * ∫⁻ ξ, ‖S ξ‖ₑ ^ 2 * ENNReal.ofReal (K ξ ^ (-(2 + 2 * γ))) ≤
        ENNReal.ofReal (‖∑ x ∈ s, a x • e x‖ ^ 2) := by
      rw [← hfn]
      refine hlow S hSm f hfm fun k hk u hu => ?_
      have hr : 0 < (3 : ℝ) ^ k * u :=
        mul_pos (by positivity) (lt_of_lt_of_le (by norm_num) hu.1)
      have h2 := lintegral_kernel_sum hφ (fun x : s => a x) (fun x : s => (x : E₂)) t γ hr
      have h3 : ∀ ξ, ∑ x : s, (a x : ℂ) * ((𝐞 (-⟪(x : E₂), ξ⟫) : ℂ) - t) = S ξ := fun ξ =>
        Finset.sum_coe_sort s fun x => (a x : ℂ) * ((𝐞 (-⟪x, ξ⟫) : ℂ) - t)
      simp_rw [h3] at h2
      rw [← h2]
      refine lintegral_congr fun y => ?_
      have h4 : f (k, u, y) = ∑ x : s, a x * (((3 : ℝ) ^ k * u) ^ γ *
          (φ (((3 : ℝ) ^ k * u)⁻¹ • (x : E₂) - y) - t * φ (-y))) := by
        rw [hf]
        simp only
        rw [← Finset.sum_coe_sort s]
        exact Finset.sum_congr rfl fun x _ => by rw [hm x k hk u hu y]
      rw [h4]
    have h2 := sq_sum_le_fourier hF hFc s a id t K hKm hK (2 + 2 * γ)
    simp only [id_eq] at h2
    have h3 : ENNReal.ofReal c * ENNReal.ofReal ((∑ x ∈ s, a x * (F x - t * F 0)) ^ 2) ≤
        N * ENNReal.ofReal (‖∑ x ∈ s, a x • e x‖ ^ 2) := by
      calc ENNReal.ofReal c * ENNReal.ofReal ((∑ x ∈ s, a x * (F x - t * F 0)) ^ 2)
          ≤ ENNReal.ofReal c * (N *
              ∫⁻ ξ, ‖S ξ‖ₑ ^ 2 * ENNReal.ofReal (K ξ ^ (-(2 + 2 * γ)))) :=
            mul_le_mul_right (h2.trans (mul_le_mul_left hFN _)) _
        _ = N * (ENNReal.ofReal c *
              ∫⁻ ξ, ‖S ξ‖ₑ ^ 2 * ENNReal.ofReal (K ξ ^ (-(2 + 2 * γ)))) := by ring
        _ ≤ _ := mul_le_mul_right h1 _
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top hN ENNReal.ofReal_ne_top) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at h4
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact h4
  obtain ⟨h, hn, hh⟩ := exists_inner_eq e (fun x => F x - t * F 0)
    (mul_nonneg (inv_nonneg.2 hc.le) ENNReal.toReal_nonneg) hb
  refine ⟨h, ?_, fun x => ?_⟩
  · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hn).trans_eq ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ENNReal.ofReal_toReal hN]
  · rw [← hh x, L2.inner_def]
    refine integral_congr_ae ((hmL x).coeFn_toLp.mono fun p hp => ?_)
    simp only [he, RCLike.inner_apply, conj_trivial, hp, mul_comm]

/-- The kernels of the shells `l ≤ 1` are square integrable. -/
private theorem memLp_short {φ : E₂ → ℝ} (hφ : IsKernel φ) {μ : Measure ℝ}
    {γ C : ℝ} (hγ : 0 < γ) (x : E₂)
    (h : ∀ n : ℤ, MemLp (partKernel (shells {n}) (shellKernel γ φ) x) 2 (noiseMeasure μ) ∧
      ∫ p, partKernel (shells {n}) (shellKernel γ φ) x p ^ 2 ∂noiseMeasure μ ≤
        C * (3 : ℝ) ^ (2 * γ * n)) :
    MemLp (partKernel (shells (Iic 0)) (shellKernel γ φ) x) 2 (noiseMeasure μ) := by
  have hm : Measurable (partKernel (shells (Iic 0)) (shellKernel γ φ) x) :=
    (measurable_shellKernel hφ γ x).indicator (measurableSet_shells _)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => sq_nonneg _)]
  have hU : shells (Iic 0) = ⋃ j : ℕ, shells {-(j : ℤ)} := by
    ext p
    simp only [shells, mem_ofPred_eq, mem_Iic, mem_iUnion, mem_singleton_iff]
    exact ⟨fun hp => ⟨(-p.1).toNat, by omega⟩, fun ⟨j, hj⟩ => by omega⟩
  have h1 : ∀ J : Set ℤ, ∫⁻ p, ENNReal.ofReal
        (partKernel (shells J) (shellKernel γ φ) x p ^ 2) ∂noiseMeasure μ =
      ∫⁻ p in shells J, ENNReal.ofReal (shellKernel γ φ x p ^ 2) ∂noiseMeasure μ := by
    intro J
    rw [← lintegral_indicator (measurableSet_shells _)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ shells J <;> simp [partKernel, hp]
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ => shells {-(j : ℤ)}) := by
    intro i j hij
    refine Set.disjoint_left.2 fun p hi hj => hij ?_
    simp only [shells, mem_ofPred_eq, mem_singleton_iff] at hi hj
    omega
  set q : ℝ := (3 : ℝ) ^ (-(2 * γ)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : ∀ j : ℕ, ∫⁻ p in shells {-(j : ℤ)}, ENNReal.ofReal (shellKernel γ φ x p ^ 2)
      ∂noiseMeasure μ ≤ ENNReal.ofReal (|C| * q ^ j) := by
    intro j
    rw [← h1, ← ofReal_integral_eq_lintegral_ofReal (h _).1.integrable_sq
      (Filter.Eventually.of_forall fun p => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((h _).2.trans ?_)
    have h3 : (3 : ℝ) ^ (2 * γ * ((-(j : ℤ) : ℤ) : ℝ)) = q ^ j := by
      rw [hq, ← Real.rpow_mul_natCast (by norm_num)]
      push_cast
      ring_nf
    rw [h3]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hq0 _)
  rw [h1, hU, lintegral_iUnion (fun j => measurableSet_shells _) hdisj]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum h2) (lt_top_iff_ne_top.2 ?_)
  exact Summable.tsum_ofReal_ne_top ((summable_geometric_of_lt_one hq0 hq1).mul_left _)

end PlanarASD.Shift

namespace PlanarASD

open Shift

/-- Lemma 4.4 (i), from the variance bounds of the kernels. -/
theorem SmoothShift.proof_of (hKI : KernelIncrement.Stmt) : SmoothShift.Stmt := by
  intro φ μ _ hφ hμ b hb
  obtain ⟨c, hc, hlow⟩ := le_lintegral_noise hφ hμ
  obtain ⟨CK, hCK⟩ := hKI φ μ hφ hμ b hb
  refine ⟨Real.toNNReal (4 / c), fun γ hγ F hF hFc => ?_⟩
  have hγ0 : 0 < γ := lt_of_lt_of_le hb hγ.1
  have hγ1 : γ < 1 := by linarith [hγ.2]
  have hsob : sobolevSq (1 + γ) F ≠ ∞ := sobolevSq_ne_top (by linarith) hF hFc
  have hC : (Real.toNNReal (4 / c) : ℝ≥0∞) = ENNReal.ofReal c⁻¹ * 4 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_eq_div]
    rfl
  have hp : 0 ≤ 2 * (1 + γ) := by linarith
  have hhom : ∫⁻ ξ, ‖𝓕 (fun x => (F x : ℂ)) ξ‖ₑ ^ 2 * ENNReal.ofReal (‖ξ‖ ^ (2 + 2 * γ)) =
      homSobolevSq (1 + γ) F := by
    refine lintegral_congr fun ξ => ?_
    rw [← ofReal_norm ξ, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, mul_comm,
      show 2 * (1 + γ) = 2 + 2 * γ by ring]
  have hhomt : homSobolevSq (1 + γ) F ≠ ∞ := by
    refine ne_top_of_le_ne_top hsob (lintegral_mono fun ξ => mul_le_mul_left ?_ _)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) (by linarith)
  constructor
  · obtain ⟨h, hn, hh⟩ := exists_shift_aux (μ := μ) (γ := γ) hφ hc 1 univ (fun ξ => ‖ξ‖)
      measurable_norm (fun ξ hξ => norm_pos_iff.2 hξ)
      (hlow γ ⟨hγ0, hγ1⟩ univ (fun ξ => ‖ξ‖) measurable_norm fun ξ hξ =>
        ⟨norm_pos_iff.2 hξ, le_rfl, fun _ _ => mem_univ _⟩)
      (streamKernel γ φ) (measurable_streamKernel hφ γ)
      (fun x => (hCK γ hγ x x).2.1) (fun x k _ u _ y => by
        simp only [streamKernel, shellKernel, scale, smul_zero, zero_sub, one_mul]
        ring) hF hFc hhomt hhom.le
    refine ⟨h, hn.trans ?_, fun x => by rw [hh x, one_mul]⟩
    rw [hC]
    exact mul_le_mul_left (le_mul_of_one_le_right' (by norm_num)) _
  · set m : Plane → NoisePoint → ℝ := fun x => partKernel (shells (Iic 0)) (shellKernel γ φ) x
      with hm
    have hmm : ∀ x, Measurable (m x) := fun x =>
      (measurable_shellKernel hφ γ x).indicator (measurableSet_shells _)
    have hmL : ∀ x, MemLp (m x) 2 (noiseMeasure μ) := fun x =>
      memLp_short hφ hγ0 x fun n => ⟨((hCK γ hγ x x).1 n).1, ((hCK γ hγ x x).1 n).2.1⟩
    set K : Plane → ℝ := fun ξ => 1 + ‖ξ‖ with hKdef
    have hKm : Measurable K := measurable_norm.const_add 1
    have hK0 : ∀ ξ : Plane, 0 < K ξ := fun ξ => by
      simp only [hKdef]
      positivity
    have hFN : ∫⁻ ξ, ‖𝓕 (fun x => (F x : ℂ)) ξ‖ₑ ^ 2 * ENNReal.ofReal (K ξ ^ (2 + 2 * γ)) ≤
        4 * sobolevSq (1 + γ) F := by
      unfold sobolevSq
      rw [← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun ξ => ?_
      rw [← mul_assoc, mul_comm]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : K ξ ^ (2 + 2 * γ) = (K ξ ^ 2) ^ (1 + γ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (hK0 ξ).le]
        ring_nf
      have h2 : K ξ ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 2) := by
        simp only [hKdef]
        nlinarith [sq_nonneg (‖ξ‖ - 1)]
      have h3 : (2 : ℝ) ^ (1 + γ) ≤ 4 := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two
          (show 1 + γ ≤ 2 by linarith)
        rw [Real.rpow_two] at this
        linarith
      rw [h1]
      calc (K ξ ^ 2) ^ (1 + γ) ≤ (2 * (1 + ‖ξ‖ ^ 2)) ^ (1 + γ) :=
            Real.rpow_le_rpow (sq_nonneg _) h2 (by linarith)
        _ = 2 ^ (1 + γ) * (1 + ‖ξ‖ ^ 2) ^ (1 + γ) := Real.mul_rpow zero_le_two (by positivity)
        _ ≤ 4 * (1 + ‖ξ‖ ^ 2) ^ (1 + γ) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by positivity) _)
    obtain ⟨h, hn, hh⟩ := exists_shift_aux (μ := μ) (γ := γ) hφ hc 0 (Iic 0) K hKm
      (fun ξ _ => hK0 ξ)
      (hlow γ ⟨hγ0, hγ1⟩ (Iic 0) K hKm fun ξ _ =>
        ⟨hK0 ξ, le_add_of_nonneg_left zero_le_one,
          fun k hk => hk (le_add_of_nonneg_right (norm_nonneg _))⟩)
      m hmm hmL (fun x k hk u _ y => by
        have hmem : (k, u, y) ∈ shells (Iic 0) := hk
        simp only [hm, partKernel, indicator_of_mem hmem, shellKernel, scale, zero_mul,
          sub_zero]) hF hFc (ENNReal.mul_ne_top (by norm_num) hsob) hFN
    set A : Set NoisePoint := shells (Iic 0) with hA
    have hi : MemLp (A.indicator (h : NoisePoint → ℝ)) 2 (noiseMeasure μ) :=
      (Lp.memLp h).indicator (measurableSet_shells _)
    have hle : ‖hi.toLp _‖ ≤ ‖h‖ :=
      Lp.norm_le_norm_of_ae_le (hi.coeFn_toLp.mono fun p hp => by
        rw [hp]
        exact norm_indicator_le_norm_self _ _)
    refine ⟨hi.toLp _, ?_, ?_, fun x => ?_⟩
    · have hle' : ‖hi.toLp _‖ₑ ≤ ‖h‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hle
      refine (pow_le_pow_left' hle' 2).trans (hn.trans (le_of_eq ?_))
      rw [hC, mul_assoc]
    · refine hi.coeFn_toLp.mono fun p hp hp0 => ?_
      have : p ∉ A := fun h1 => absurd h1 (not_le.2 hp0)
      rw [hp, indicator_of_notMem this]
    · have h1 : ∫ p, tildeKernel γ φ x p * (hi.toLp _ : NoiseSpace μ) p ∂noiseMeasure μ =
          ∫ p, m x p * h p ∂noiseMeasure μ := by
        refine integral_congr_ae (hi.coeFn_toLp.mono fun p hp => ?_)
        simp only [hp]
        by_cases h2 : p ∈ A
        · have h3 : ¬ 0 < p.1 := not_lt.2 h2
          simp only [hm, partKernel, indicator_of_mem h2, tildeKernel, ite_eq_right h3, sub_zero]
        · simp only [hm, partKernel, indicator_of_notMem h2, mul_zero, zero_mul]
      rw [h1, hh x, zero_mul, sub_zero]

end PlanarASD
