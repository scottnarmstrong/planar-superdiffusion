module

public import PlanarASD.Statements.Field.Stream
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Elementary facts on the norms of `Ḣ^s` and `H^s`

Proof of `SobolevTools` (§4.2): scaling (proof of Lemma 4.4), comparison, interpolation (proof of
Proposition 6.2), and bounds of the norms of `H^1` and `H^2` by integrals of derivatives (proofs of
Lemma 6.7 and Lemma 10.6). -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace LineDeriv SchwartzMap

namespace PlanarASD

namespace SobolevTools

/-- The change of variables `ξ ↦ r ξ`. -/
private theorem lintegral_smul {r : ℝ} (hr : 0 < r) (f : Plane → ℝ≥0∞) :
    ENNReal.ofReal (r ^ 2) * ∫⁻ x, f (r • x) = ∫⁻ x, f x := by
  have e : ∫⁻ x : Plane, f (r • x) = ∫⁻ x, f x ∂(volume.map fun x : Plane => r • x) :=
    (lintegral_map_equiv f
      (Homeomorph.smulOfNeZero r hr.ne' : Plane ≃ₜ Plane).toMeasurableEquiv).symm
  rw [e, Measure.map_addHaar_smul _ hr.ne', lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have : Module.finrank ℝ Plane = 2 := by simp
  rw [this, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

/-- The Fourier transform of a function that is moved and rescaled. -/
private theorem fourier_rescale (F : Plane → ℝ) (γ : ℝ) {r : ℝ} (hr : 0 < r) (z ξ : Plane) :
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

private theorem scaling (F : Plane → ℝ) (γ : ℝ) {r : ℝ} (z : Plane) (hr : 0 < r) :
    homSobolevSq (1 + γ) (fun x => r ^ γ * F (r⁻¹ • (x - z))) = homSobolevSq (1 + γ) F := by
  unfold homSobolevSq
  rw [← lintegral_smul hr fun ξ => ‖ξ‖ₑ ^ (2 * (1 + γ)) * ‖𝓕 (fun x => (F x : ℂ)) ξ‖ₑ ^ 2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [fourier_rescale F γ hr, enorm_smul, Real.enorm_of_nonneg hr.le,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top enorm_ne_top, mul_pow,
    ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_pow (by positivity)]
  have : (r ^ γ * r ^ 2) ^ 2 = r ^ 2 * r ^ (2 * (1 + γ)) := by
    rw [mul_add, Real.rpow_add hr, mul_one, two_mul γ, Real.rpow_add hr, Real.rpow_two]; ring
  rw [this, ENNReal.ofReal_mul (by positivity)]
  ring

private theorem comparison (F : Plane → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    homSobolevSq s F ≤ sobolevSq s F ∧ sobolevSq s F ≤ sobolevSq t F := by
  constructor <;> refine lintegral_mono fun ξ => mul_le_mul_left ?_ _
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      Real.rpow_mul (norm_nonneg _), Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by linarith) hs)
  · exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) hst)

private theorem interpolation {F : Plane → ℝ} (hF : Continuous (𝓕 fun x => (F x : ℂ)))
    (s t : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    sobolevSq ((1 - θ) * s + θ * t) F ≤ sobolevSq s F ^ (1 - θ) * sobolevSq t F ^ θ := by
  have hm : ∀ s : ℝ, Measurable fun ξ : Plane =>
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 (fun x => (F x : ℂ)) ξ‖ₑ ^ 2 := fun s =>
    (((measurable_norm.pow_const 2).const_add 1).pow_const s).ennreal_ofReal.mul
      (hF.measurable.enorm.pow_const 2)
  refine le_trans (le_of_eq ?_) (ENNReal.lintegral_mul_norm_pow_le (hm s).aemeasurable
    (hm t).aemeasurable (sub_nonneg.2 h1) h0 (by ring))
  refine lintegral_congr fun ξ => ?_
  have hp : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have h1' := sub_nonneg.2 h1
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1', ENNReal.mul_rpow_of_nonneg _ _ h0, mul_mul_mul_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ h1' h0, sub_add_cancel, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) h1',
    ENNReal.ofReal_rpow_of_nonneg (by positivity) h0, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp, mul_comm s, mul_comm t]

/-- Plancherel for a Schwartz function. -/
private theorem plancherel (f : 𝓢(Plane, ℂ)) : ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have e : ∀ g : 𝓢(Plane, ℂ), ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := fun g => by
    have hi : Integrable (fun x => ‖g x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).1 (g.memLp 2 volume)
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [e, e, SchwartzMap.integral_norm_sq_fourier]

/-- The coordinate direction. -/
private noncomputable abbrev dir (i : Fin 2) : Plane := EuclideanSpace.single i 1

private theorem norm_fourier_dir (f : 𝓢(Plane, ℂ)) (i : Fin 2) (ξ : Plane) :
    ‖𝓕 (∂_{dir i} f) ξ‖ₑ ^ 2 = ENNReal.ofReal ((2 * Real.pi) ^ 2 * ξ i ^ 2) * ‖𝓕 f ξ‖ₑ ^ 2 := by
  have h : (inner ℝ · (dir i) : Plane → ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip (dir i)).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply h, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp [abs_of_pos Real.pi_pos, mul_pow, EuclideanSpace.inner_single_right, mul_assoc]

private theorem sq_fourier_le (f : 𝓢(Plane, ℂ)) (ξ : Plane) :
    ENNReal.ofReal (‖ξ‖ ^ 2) * ‖𝓕 f ξ‖ₑ ^ 2 ≤ ∑ i, ‖𝓕 (∂_{dir i} f) ξ‖ₑ ^ 2 := by
  simp_rw [norm_fourier_dir]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
  exact le_mul_of_one_le_left (by positivity) (by nlinarith [Real.two_le_pi])

private theorem measurable_fourier (f : 𝓢(Plane, ℂ)) : Measurable fun ξ => ‖𝓕 f ξ‖ₑ ^ 2 :=
  (𝓕 f).continuous.measurable.enorm.pow_const 2

/-- The integral of `|ξ|² |𝓕 f|²` is at most the integral of the squares of the derivatives. -/
private theorem lintegral_sq_fourier_le (f : 𝓢(Plane, ℂ)) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖𝓕 f ξ‖ₑ ^ 2 ≤ ∑ i, ∫⁻ x, ‖∂_{dir i} f x‖ₑ ^ 2 := by
  refine (lintegral_mono (sq_fourier_le f)).trans_eq ?_
  rw [lintegral_finsetSum _ fun i _ => measurable_fourier _]
  exact Finset.sum_congr rfl fun i _ => plancherel _

private theorem lintegral_four_fourier_le (f : 𝓢(Plane, ℂ)) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2) * (ENNReal.ofReal (‖ξ‖ ^ 2) * ‖𝓕 f ξ‖ₑ ^ 2) ≤
      ∑ i, ∑ k, ∫⁻ x, ‖∂_{dir k} (∂_{dir i} f) x‖ₑ ^ 2 := by
  refine (lintegral_mono fun ξ => (mul_le_mul_right (sq_fourier_le f ξ) _).trans_eq
    (Finset.mul_sum _ _ _)).trans ?_
  have hm : ∀ i ∈ Finset.univ, Measurable fun ξ : Plane =>
      ENNReal.ofReal (‖ξ‖ ^ 2) * ‖𝓕 (∂_{dir i} f) ξ‖ₑ ^ 2 := fun i _ =>
    (measurable_norm.pow_const 2).ennreal_ofReal.mul (measurable_fourier _)
  rw [lintegral_finsetSum _ hm]
  exact Finset.sum_le_sum fun i _ => lintegral_sq_fourier_le _

private theorem weight_le {a : ℝ} (ha : 0 ≤ a) : ENNReal.ofReal ((1 + a) ^ 2) ≤
    2 + 2 * (ENNReal.ofReal a * ENNReal.ofReal a) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - 1)])

section Derivatives

variable {F : Plane → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) F) (h2 : HasCompactSupport F)

/-- The complex Schwartz function of a real test function. -/
private noncomputable def toS : 𝓢(Plane, ℂ) :=
  (h2.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp h1)

private theorem toS_apply (x : Plane) : toS h1 h2 x = (F x : ℂ) := rfl

include h1 in
private theorem deriv_apply (i : Fin 2) (x : Plane) :
    ∂_{dir i} (toS h1 h2) x = ((fderiv ℝ F x (dir i) : ℝ) : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have : HasFDerivAt (toS h1 h2) (Complex.ofRealCLM.comp (fderiv ℝ F x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((h1.differentiable (by simp)) x).hasFDerivAt
  rw [this.fderiv]; rfl

private theorem deriv_deriv_apply (i k : Fin 2) (x : Plane) :
    ∂_{dir k} (∂_{dir i} (toS h1 h2)) x =
      ((fderiv ℝ (fderiv ℝ F) x (dir k) (dir i) : ℝ) : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have e : ((∂_{dir i} (toS h1 h2) : 𝓢(Plane, ℂ)) : Plane → ℂ) =
      fun y => Complex.ofRealCLM (fderiv ℝ F y (dir i)) := funext (deriv_apply h1 h2 i)
  have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    (((h1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) x).hasFDerivAt
  have := Complex.ofRealCLM.hasFDerivAt.comp x (hd.clm_apply (hasFDerivAt_const (dir i) x))
  rw [e]
  refine (DFunLike.congr_fun (HasFDerivAt.fderiv this) (dir k)).trans ?_
  simp

include h1 h2 in
private theorem sobolev_one : sobolevSq (1 : ℕ) F ≤
    8 * ∫⁻ x, (‖F x‖ₑ ^ 2 + ‖iteratedFDeriv ℝ 1 F x‖ₑ ^ 2) := by
  have hF : Measurable fun x => ‖F x‖ₑ ^ 2 := h1.continuous.measurable.enorm.pow_const 2
  have hb : ∀ i, ∫⁻ x, ‖∂_{dir i} (toS h1 h2) x‖ₑ ^ 2 ≤ ∫⁻ x, ‖iteratedFDeriv ℝ 1 F x‖ₑ ^ 2 :=
    fun i => lintegral_mono fun x => by
      rw [deriv_apply, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
      gcongr
      have := (iteratedFDeriv ℝ 1 F x).le_opNorm fun _ => dir i
      simpa using this
  have e : sobolevSq (1 : ℕ) F = ∫⁻ ξ, (‖𝓕 (toS h1 h2) ξ‖ₑ ^ 2 +
      ENNReal.ofReal (‖ξ‖ ^ 2) * ‖𝓕 (toS h1 h2) ξ‖ₑ ^ 2) := by
    refine lintegral_congr fun ξ => ?_
    rw [Real.rpow_natCast, pow_one, ENNReal.ofReal_add (by positivity) (by positivity), add_mul,
      ENNReal.ofReal_one, one_mul]
    rfl
  rw [e, lintegral_add_left (measurable_fourier _), plancherel, lintegral_add_left hF, mul_add]
  refine add_le_add ?_ ((lintegral_sq_fourier_le _).trans
    ((Finset.sum_le_sum fun i _ => hb i).trans ?_))
  · simp_rw [toS_apply, ← ofReal_norm, Complex.norm_real]
    exact le_mul_of_one_le_left (zero_le) (by norm_num)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (by norm_num) _

include h1 h2 in
private theorem sobolev_two : sobolevSq (2 : ℕ) F ≤
    8 * ∫⁻ x, (‖F x‖ₑ ^ 2 + ‖iteratedFDeriv ℝ 2 F x‖ₑ ^ 2) := by
  have hF : Measurable fun x => ‖F x‖ₑ ^ 2 := h1.continuous.measurable.enorm.pow_const 2
  have hb : ∀ i k, ∫⁻ x, ‖∂_{dir k} (∂_{dir i} (toS h1 h2)) x‖ₑ ^ 2 ≤
      ∫⁻ x, ‖iteratedFDeriv ℝ 2 F x‖ₑ ^ 2 :=
    fun i k => lintegral_mono fun x => by
      rw [deriv_deriv_apply, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
      gcongr
      have := (iteratedFDeriv ℝ 2 F x).le_opNorm ![dir k, dir i]
      rw [iteratedFDeriv_two_apply] at this
      simpa [Fin.prod_univ_two] using this
  have e : sobolevSq (2 : ℕ) F ≤ ∫⁻ ξ, (2 * ‖𝓕 (toS h1 h2) ξ‖ₑ ^ 2 + 2 *
      (ENNReal.ofReal (‖ξ‖ ^ 2) * (ENNReal.ofReal (‖ξ‖ ^ 2) * ‖𝓕 (toS h1 h2) ξ‖ₑ ^ 2))) := by
    refine lintegral_mono fun ξ => ?_
    have : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((2 : ℕ) : ℝ)) ≤
        2 + 2 * (ENNReal.ofReal (‖ξ‖ ^ 2) * ENNReal.ofReal (‖ξ‖ ^ 2)) := by
      rw [Real.rpow_natCast]
      exact weight_le (by positivity)
    refine (mul_le_mul_left this _).trans_eq ?_
    rw [add_mul, mul_assoc, mul_assoc]
    rfl
  refine e.trans ?_
  rw [lintegral_add_left ((measurable_fourier _).const_mul 2),
    lintegral_const_mul _ (measurable_fourier _), lintegral_const_mul' _ _ (by norm_num),
    plancherel, lintegral_add_left hF, mul_add]
  refine add_le_add ?_ ((mul_le_mul_right ((lintegral_four_fourier_le _).trans
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hb i k)) _).trans ?_)
  · simp_rw [toS_apply, ← ofReal_norm, Complex.norm_real]
    exact mul_le_mul_left (by norm_num) _
  · simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_left (by norm_num) _

end Derivatives

end SobolevTools

open SobolevTools in
/-- `SobolevTools`, §4.2: the elementary facts on the norms of `Ḣ^s` and `H^s`. -/
theorem SobolevTools.proof : SobolevTools.Stmt := by
  refine ⟨8, fun F h1 h2 => ⟨fun γ r z hr => scaling F γ z hr,
    fun s t hs hst => comparison F hs hst,
    fun s t θ h0 h3 => interpolation (𝓕 (toS h1 h2)).continuous s t h0 h3, fun j hj => ?_⟩⟩
  rcases hj with rfl | hj
  · exact sobolev_one h1 h2
  · rw [mem_singleton_iff.1 hj]
    exact sobolev_two h1 h2

end PlanarASD
