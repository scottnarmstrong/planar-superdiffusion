module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Averages of translates

Tool for `LocalShift`: the function `H'` of the proof of Lemma 4.4, a mean of translates of
`H` by the vectors `r u v` with the weight `φ v dv μ(du)`, and its derivatives. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD.Shift

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The integral of the translates `G (x - r u v)` with the weight `φ v`. -/
@[expose] noncomputable def translateMean (μ : Measure ℝ) (φ : E₂ → ℝ) (r : ℝ) (G : E₂ → V)
    (x : E₂) : V :=
  ∫ q : ℝ × E₂, φ q.2 • G (x - (r * q.1) • q.2) ∂μ.prod volume

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {φ : E₂ → ℝ} {r : ℝ}

theorem integrable_translate (hφ : Integrable φ) (hφc : Continuous φ) {G : E₂ → V}
    (hG : Continuous G) (hGc : HasCompactSupport G) (x : E₂) :
    Integrable (fun q : ℝ × E₂ => φ q.2 • G (x - (r * q.1) • q.2)) (μ.prod volume) := by
  obtain ⟨B, hB⟩ := hG.bounded_above_of_compact_support hGc
  have hc : Continuous fun q : ℝ × E₂ => φ q.2 • G (x - (r * q.1) • q.2) :=
    (hφc.comp continuous_snd).smul (hG.comp (by fun_prop))
  refine Integrable.mono' ((hφ.norm.comp_snd μ).mul_const B) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private theorem hasFDerivAt_translateMean (hφ : Integrable φ) (hφc : Continuous φ) {G : E₂ → V}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) (x : E₂) :
    HasFDerivAt (translateMean μ φ r G) (translateMean μ φ r (fderiv ℝ G) x) x := by
  have hd : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  obtain ⟨B, hB⟩ := hd.bounded_above_of_compact_support (hGc.fderiv ℝ)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x (q : ℝ × E₂) => φ q.2 • G (x - (r * q.1) • q.2))
    (F' := fun x (q : ℝ × E₂) => φ q.2 • fderiv ℝ G (x - (r * q.1) • q.2))
    (bound := fun q => ‖φ q.2‖ * B) (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun y =>
      (integrable_translate hφ hφc hG.continuous hGc y).aestronglyMeasurable)
    (integrable_translate hφ hφc hG.continuous hGc x)
    (integrable_translate hφ hφc hd (hGc.fderiv ℝ) x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q y _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
    ((hφ.norm.comp_snd μ).mul_const B) (Filter.Eventually.of_forall fun q y _ => ?_)
  have h := ((hG.differentiable one_ne_zero) (y - (r * q.1) • q.2)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).sub_const ((r * q.1) • q.2))
  rw [ContinuousLinearMap.comp_id] at h
  exact h.const_smul _

omit [IsFiniteMeasure μ] in
private theorem translateMean_isometry {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (G : E₂ → V) (x : E₂) :
    translateMean μ φ r (fun y => e (G y)) x = e (translateMean μ φ r G x) := by
  unfold translateMean
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_))
    (e.toContinuousLinearEquiv.integral_comp_comm _)
  exact (map_smul e (φ q.2) _).symm

private theorem iteratedFDeriv_translateMean (hφ : Integrable φ) (hφc : Continuous φ)
    {G : E₂ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) (j : ℕ) :
    iteratedFDeriv ℝ j (translateMean μ φ r G) =
      translateMean μ φ r (iteratedFDeriv ℝ j G) := by
  induction j with
  | zero =>
      funext x
      rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
      exact (translateMean_isometry (continuousMultilinearCurryFin0 ℝ E₂ ℝ).symm G x).symm
  | succ j ih =>
      have hs : ContDiff ℝ 1 (iteratedFDeriv ℝ j G) :=
        hG.iteratedFDeriv_right (i := j) (m := 1) (by exact_mod_cast le_top)
      have hsc : HasCompactSupport (iteratedFDeriv ℝ j G) := hGc.iteratedFDeriv j
      funext x
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      simp only [Function.comp_apply]
      rw [(hasFDerivAt_translateMean hφ hφc hs hsc x).fderiv]
      rw [iteratedFDeriv_succ_eq_comp_left]
      exact (translateMean_isometry
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E₂) ℝ).symm
        (fderiv ℝ (iteratedFDeriv ℝ j G)) x).symm

/-- A mean of translates of a smooth function with compact support is smooth. -/
theorem contDiff_translateMean (hφ : Integrable φ) (hφc : Continuous φ)
    {G : E₂ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) :
    ContDiff ℝ (⊤ : ℕ∞) (translateMean μ φ r G) := by
  refine contDiff_of_differentiable_iteratedFDeriv fun j _ => ?_
  rw [iteratedFDeriv_translateMean hφ hφc hG hGc]
  have hs : ContDiff ℝ 1 (iteratedFDeriv ℝ j G) :=
    hG.iteratedFDeriv_right (i := j) (m := 1) (by exact_mod_cast le_top)
  exact fun x => (hasFDerivAt_translateMean hφ hφc hs (hGc.iteratedFDeriv j) x).differentiableAt

/-- The derivatives of the normalized mean are close to the derivatives of the function. -/
theorem norm_iteratedFDeriv_translateMean_sub_le (hφ : Integrable φ) (hφc : Continuous φ)
    {A₀ : ℝ} (hA : ∀ x, A₀ ≤ ‖x‖ → φ x = 0) (hr : 0 ≤ r)
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) {Z : ℝ} (hZ : Z = μ.real univ * ∫ v, φ v) (hZ0 : Z ≠ 0)
    {G : E₂ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) (j : ℕ) {L : ℝ≥0}
    (hL : LipschitzWith L (iteratedFDeriv ℝ j G)) (x : E₂) :
    ‖iteratedFDeriv ℝ j (fun z => Z⁻¹ * translateMean μ φ r G z - G z) x‖ ≤
      |Z⁻¹| * (μ.real univ * ∫ v, ‖φ v‖) * L * (A₀ * r) := by
  have hT : ContDiff ℝ (⊤ : ℕ∞) (translateMean μ φ r G) := contDiff_translateMean hφ hφc hG hGc
  have hj : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun z => Z⁻¹ * translateMean μ φ r G z :=
    contDiff_const.mul hT
  have h1 : iteratedFDeriv ℝ j (fun z => Z⁻¹ * translateMean μ φ r G z - G z) x =
      Z⁻¹ • translateMean μ φ r (iteratedFDeriv ℝ j G) x - iteratedFDeriv ℝ j G x := by
    rw [show (fun z => Z⁻¹ * translateMean μ φ r G z - G z) =
      (fun z => Z⁻¹ * translateMean μ φ r G z) - G from rfl,
      iteratedFDeriv_sub_apply (hsm.of_le hj).contDiffAt (hG.of_le hj).contDiffAt]
    congr 1
    rw [show (fun z => Z⁻¹ * translateMean μ φ r G z) = Z⁻¹ • translateMean μ φ r G from rfl,
      iteratedFDeriv_const_smul_apply (hT.of_le hj).contDiffAt,
      iteratedFDeriv_translateMean hφ hφc hG hGc]
  set D := iteratedFDeriv ℝ j G with hD
  have hDc : Continuous D := hL.continuous
  have hDs : HasCompactSupport D := hGc.iteratedFDeriv j
  have h2 : D x = Z⁻¹ • ∫ q : ℝ × E₂, φ q.2 • D x ∂μ.prod volume := by
    rw [integral_smul_const, integral_fun_snd, smul_eq_mul, ← hZ, smul_smul,
      inv_mul_cancel₀ hZ0, one_smul]
  have h3 : Integrable (fun q : ℝ × E₂ => φ q.2 • D x) (μ.prod volume) :=
    (hφ.comp_snd μ).smul_const _
  have h4 : Z⁻¹ • translateMean μ φ r D x - D x =
      Z⁻¹ • ∫ q : ℝ × E₂, φ q.2 • (D (x - (r * q.1) • q.2) - D x) ∂μ.prod volume := by
    conv_lhs => arg 2; rw [h2]
    rw [translateMean, ← smul_sub, ← integral_sub (integrable_translate hφ hφc hDc hDs x) h3]
    simp only [smul_sub]
  have h5 : ‖∫ q : ℝ × E₂, φ q.2 • (D (x - (r * q.1) • q.2) - D x) ∂μ.prod volume‖ ≤
      ∫ q : ℝ × E₂, ‖φ q.2‖ * (L * (A₀ * r)) ∂μ.prod volume := by
    refine norm_integral_le_of_norm_le ((hφ.norm.comp_snd μ).mul_const _) ?_
    have hae : ∀ᵐ q : ℝ × E₂ ∂μ.prod volume, q.1 ∈ Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae hμ
    filter_upwards [hae] with q hq
    rw [norm_smul]
    by_cases hv : φ q.2 = 0
    · simp [hv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hvA : ‖q.2‖ ≤ A₀ := (not_le.1 fun h => hv (hA _ h)).le
    refine (hL.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg hr hq.1),
      mul_comm A₀]
    exact mul_le_mul (mul_le_of_le_one_right hr hq.2) hvA (norm_nonneg _) hr
  rw [h1, h4, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_fun_snd (fun v => ‖φ v‖), smul_eq_mul]
  ring

end PlanarASD.Shift
