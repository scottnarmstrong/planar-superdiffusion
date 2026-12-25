module

public import PlanarASD.Defs.SobolevNorm
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The norms of `Ḣ^s` and `H^s` bounded by derivatives

For `DecayOfCorrelations.Stmt`: the step
`‖H‖_{H^2} ≤ C ‖·‖_{C^2}` of the proof of Lemma 4.6, for a function supported in a disk of radius
two. -/

public section

open MeasureTheory Set SchwartzMap LineDeriv
open scoped ENNReal FourierTransform

namespace PlanarASD.Decay

/-- The norm of `Ḣ^{1+γ}` is at most the norm of `H^2`. -/
theorem homSobolevSq_le_sobolevSq_two {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (H : Plane → ℝ) :
    homSobolevSq (1 + γ) H ≤ sobolevSq 2 H := by
  unfold homSobolevSq sobolevSq
  refine lintegral_mono fun ξ => mul_le_mul_left ?_ _
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg ξ) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_mul (norm_nonneg ξ), Real.rpow_two]
  calc (‖ξ‖ ^ 2) ^ (1 + γ) ≤ (1 + ‖ξ‖ ^ 2) ^ (1 + γ) :=
        Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by linarith)
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) (by linarith)

/-- A smooth function on the disk of radius two whose derivatives up to the order two are bounded
by `M` has a norm in `H^2` of at most a constant times `M`. -/
theorem exists_sobolevSq_two_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (H : Plane → ℝ), ContDiff ℝ (⊤ : ℕ∞) H → ∀ c : Plane,
      tsupport H ⊆ Metric.closedBall c 2 → ∀ M : ℝ, 0 ≤ M →
      (∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j H x‖ ≤ M) →
      sobolevSq 2 H ≤ ENNReal.ofReal (K * M ^ 2) := by
  set V : ℝ := volume.real (Metric.closedBall (0 : Plane) 2) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨10 * V + 1, by positivity, fun H hH c hsupp M hM hbd => ?_⟩
  have hcs : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c 2)
      ((subset_tsupport H).trans hsupp)
  set f : Plane → ℂ := Complex.ofRealLI ∘ H with hf
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealLI.toContinuousLinearMap.contDiff.comp hH
  have hfc : HasCompactSupport f := hcs.comp_left (map_zero _)
  set G : 𝓢(Plane, ℂ) := hfc.toSchwartzMap hfs with hG
  have hGf : ⇑G = f := rfl
  have hDf : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
    intro j hj x
    rw [hf, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hH.contDiffAt (x := x)) (WithTop.coe_le_coe.mpr le_top)]
    exact hbd j hj x
  have h0f : ∀ j : ℕ, ∀ x ∉ Metric.closedBall c 2, iteratedFDeriv ℝ j f x = 0 := by
    intro j x hx
    refine image_eq_zero_of_notMem_tsupport fun h => hx (hsupp ?_)
    have h1 : tsupport f ⊆ tsupport H :=
      closure_mono (Function.support_comp_subset (map_zero Complex.ofRealLI) H)
    exact h1 (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) j h)
  have hL2 : ∀ (g : 𝓢(Plane, ℂ)), (∀ x, ‖g x‖ ≤ M) → (∀ x ∉ Metric.closedBall c 2, g x = 0) →
      ∫ ξ, ‖𝓕 g ξ‖ ^ 2 ≤ M ^ 2 * V := by
    intro g hg hg0
    rw [integral_norm_sq_fourier]
    have hzero : ∀ x ∉ Metric.closedBall c 2, ‖g x‖ ^ 2 = 0 := fun x hx => by simp [hg0 x hx]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have hvol : volume.real (Metric.closedBall c 2) = V := by
      rw [hV, measureReal_def, measureReal_def, Measure.addHaar_closedBall_center]
    rw [← hvol]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun x _ => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg x) 2
  set e : Fin 2 → Plane := fun i => EuclideanSpace.single i 1 with he
  set D : Fin 2 → 𝓢(Plane, ℂ) := fun i => ∂^{![e i, e i]} G with hD
  have hDapp : ∀ i x, D i x = iteratedFDeriv ℝ 2 f x ![e i, e i] := by
    intro i x
    rw [hD]
    exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
  have hDb : ∀ i, ∫ ξ, ‖𝓕 (D i) ξ‖ ^ 2 ≤ M ^ 2 * V := by
    intro i
    refine hL2 _ (fun x => ?_) fun x hx => ?_
    · rw [hDapp]
      refine ((iteratedFDeriv ℝ 2 f x).le_opNorm _).trans ?_
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he,
        PiLp.norm_single, norm_one, mul_one]
      exact hDf 2 le_rfl x
    · rw [hDapp, h0f 2 x hx]
      rfl
  have hG2 : ∫ ξ, ‖𝓕 G ξ‖ ^ 2 ≤ M ^ 2 * V := by
    refine hL2 G (fun x => ?_) fun x hx => ?_
    · have := hDf 0 (by norm_num) x
      rwa [norm_iteratedFDeriv_zero] at this
    · have := congrArg norm (h0f 0 x hx)
      rw [norm_iteratedFDeriv_zero, norm_zero, norm_eq_zero] at this
      exact this
  have hD4 : ∀ i ξ, ξ i ^ 4 * ‖𝓕 G ξ‖ ^ 2 ≤ ‖𝓕 (D i) ξ‖ ^ 2 := by
    intro i ξ
    have hstep : ∀ (g : 𝓢(Plane, ℂ)), ‖𝓕 (∂_{e i} g) ξ‖ = 2 * Real.pi * |ξ i| * ‖𝓕 g ξ‖ := by
      intro g
      have ht : (inner ℝ · (e i) : Plane → ℝ).HasTemperateGrowth :=
        ((innerSL ℝ).flip (e i)).hasTemperateGrowth
      have hin : inner ℝ ξ (e i) = ξ i := by
        rw [he, EuclideanSpace.inner_single_right]
        simp
      rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply ht, hin, norm_smul, norm_smul]
      simp [abs_of_pos Real.pi_pos, mul_assoc]
    have h2 : D i = ∂_{e i} (∂_{e i} G) := rfl
    have hsq : ξ i ^ 4 = (|ξ i| * |ξ i|) ^ 2 := by
      rw [abs_mul_abs_self]
      ring
    rw [h2, hstep, hstep, hsq]
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hle : |ξ i| * |ξ i| * ‖𝓕 G ξ‖ ≤
        2 * Real.pi * |ξ i| * (2 * Real.pi * |ξ i| * ‖𝓕 G ξ‖) := by
      have : |ξ i| * |ξ i| * ‖𝓕 G ξ‖ * 1 ≤
          |ξ i| * |ξ i| * ‖𝓕 G ξ‖ * ((2 * Real.pi) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hpi hpi) (by positivity)
      linarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hint : ∀ g : 𝓢(Plane, ℂ), Integrable fun ξ => ‖𝓕 g ξ‖ ^ 2 := fun g =>
    ((𝓕 g).memLp 2 volume).integrable_norm_pow two_ne_zero
  set R : Plane → ℝ := fun ξ =>
    2 * ‖𝓕 G ξ‖ ^ 2 + 4 * (‖𝓕 (D 0) ξ‖ ^ 2 + ‖𝓕 (D 1) ξ‖ ^ 2) with hR
  have i1 : Integrable fun ξ => 2 * ‖𝓕 G ξ‖ ^ 2 := (hint G).const_mul 2
  have i2 : Integrable fun ξ => ‖𝓕 (D 0) ξ‖ ^ 2 + ‖𝓕 (D 1) ξ‖ ^ 2 := (hint (D 0)).add (hint (D 1))
  have hRint : Integrable R := i1.add (i2.const_mul 4)
  have hpt : ∀ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (2 : ℝ)) *
      ‖𝓕 (fun x => (H x : ℂ)) ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (R ξ) := by
    intro ξ
    have hco : 𝓕 (fun x => (H x : ℂ)) ξ = 𝓕 G ξ := by
      rw [SchwartzMap.fourier_coe, hGf]
      rfl
    rw [hco, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sq_abs]
    have hw : (1 + ‖ξ‖ ^ 2) ^ (2 : ℝ) ≤ 2 + 4 * (ξ 0 ^ 4 + ξ 1 ^ 4) := by
      rw [Real.rpow_two, hn]
      nlinarith [sq_nonneg (ξ 0 ^ 2 + ξ 1 ^ 2 - 1), sq_nonneg (ξ 0 ^ 2 - ξ 1 ^ 2)]
    have h0 := hD4 0 ξ
    have h1 := hD4 1 ξ
    have := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖𝓕 G ξ‖)
    simp only [hR]
    linarith
  calc sobolevSq 2 H ≤ ∫⁻ ξ, ENNReal.ofReal (R ξ) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ ξ, R ξ) :=
        (ofReal_integral_eq_lintegral_ofReal hRint
          (Filter.Eventually.of_forall fun ξ => by simp only [hR, Pi.zero_apply]; positivity)).symm
    _ ≤ ENNReal.ofReal ((10 * V + 1) * M ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum : (∫ ξ, R ξ) = 2 * (∫ ξ, ‖𝓕 G ξ‖ ^ 2) +
            4 * ((∫ ξ, ‖𝓕 (D 0) ξ‖ ^ 2) + (∫ ξ, ‖𝓕 (D 1) ξ‖ ^ 2)) := by
          simp only [hR]
          rw [integral_add i1 (i2.const_mul 4), integral_const_mul, integral_const_mul,
            integral_add (hint (D 0)) (hint (D 1))]
        rw [hsum]
        nlinarith [hDb 0, hDb 1, hG2, sq_nonneg M]

end PlanarASD.Decay
