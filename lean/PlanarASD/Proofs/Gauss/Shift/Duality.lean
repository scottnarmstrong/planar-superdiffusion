module

public import PlanarASD.Defs.SobolevNorm
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Shifts by duality

Tools for `SmoothShift` (Lemma 4.4 (i)): the representative of a bounded functional on the span
of a family in a Hilbert space, and the Fourier side of the bound. -/

public section

open MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace PlanarASD.Shift

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- If `T` is bounded by the norm on the linear combinations of the family `e`, then there is `h`
with `⟪e x, h⟫ = T x`. -/
theorem exists_inner_eq {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : X → H) (T : X → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (s : Finset X) (a : X → ℝ),
      (∑ x ∈ s, a x * T x) ^ 2 ≤ M * ‖∑ x ∈ s, a x • e x‖ ^ 2) :
    ∃ h : H, ‖h‖ ^ 2 ≤ M ∧ ∀ x, ⟪e x, h⟫ = T x := by
  set A : (X →₀ ℝ) →ₗ[ℝ] H := Finsupp.linearCombination ℝ e with hA
  set L : (X →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ T with hL
  have hbound : ∀ c, ‖L c‖ ≤ Real.sqrt M * ‖A c‖ := by
    intro c
    have h1 : L c = ∑ x ∈ c.support, c x * T x := by
      rw [hL, Finsupp.linearCombination_apply]
      rfl
    have h2 : A c = ∑ x ∈ c.support, c x • e x := by
      rw [hA, Finsupp.linearCombination_apply]
      rfl
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hM, h1, h2]
    exact hb _ _
  have hker : LinearMap.ker A ≤ LinearMap.ker L := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have := hbound c
    rw [hc, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  set f : LinearMap.range A →ₗ[ℝ] ℝ :=
    (Submodule.liftQ (LinearMap.ker A) L hker).comp A.quotKerEquivRange.symm.toLinearMap with hf
  have hfA : ∀ c, f ⟨A c, LinearMap.mem_range_self A c⟩ = L c := by
    intro c
    have : A.quotKerEquivRange.symm ⟨A c, LinearMap.mem_range_self A c⟩ =
        Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (A.quotKerEquivRange_apply_mk c).symm
    simp [hf, this]
  have hfb : ∀ v : LinearMap.range A, ‖f v‖ ≤ Real.sqrt M * ‖v‖ := by
    rintro ⟨v, c, rfl⟩
    rw [hfA]
    exact hbound c
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (𝕜 := ℝ) (LinearMap.range A)
    (f.mkContinuous (Real.sqrt M) hfb)
  set h : H := (InnerProductSpace.toDual ℝ H).symm g with hh
  refine ⟨h, ?_, fun x => ?_⟩
  · have h1 : ‖h‖ ≤ Real.sqrt M := by
      rw [hh, LinearIsometryEquiv.norm_map, hgn]
      exact f.mkContinuous_norm_le (Real.sqrt_nonneg M) hfb
    calc ‖h‖ ^ 2 ≤ Real.sqrt M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = M := Real.sq_sqrt hM
  · have h1 : A (Finsupp.single x 1) = e x := by
      rw [hA, Finsupp.linearCombination_single, one_smul]
    have h2 : L (Finsupp.single x 1) = T x := by
      rw [hL, Finsupp.linearCombination_single, one_smul]
    have h3 := hg ⟨A (Finsupp.single x 1), LinearMap.mem_range_self A _⟩
    rw [LinearMap.mkContinuous_apply, hfA, h2] at h3
    rw [real_inner_comm, hh, InnerProductSpace.toDual_symm_apply, ← h1]
    exact h3

/-- The norm of `H^s` of a smooth function with compact support is finite for `s ≤ 2`. -/
theorem sobolevSq_ne_top {s : ℝ} (hs : s ≤ 2) {F : E₂ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) : sobolevSq s F ≠ ∞ := by
  have hgs : ContDiff ℝ (⊤ : ℕ∞) fun x => (F x : ℂ) := Complex.ofRealCLM.contDiff.comp hF
  have hgc : HasCompactSupport fun x => (F x : ℂ) := hc.comp_left Complex.ofReal_zero
  set g : SchwartzMap E₂ ℂ := 𝓕 (hgc.toSchwartzMap hgs) with hg
  have hgF : (g : E₂ → ℂ) = 𝓕 fun x => (F x : ℂ) := rfl
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B := by
    obtain ⟨C, -, hC⟩ := g.decay 0 0
    exact ⟨C, fun ξ => by simpa using hC ξ⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hi : Integrable (fun ξ : E₂ => B * (‖ξ‖ ^ 0 * ‖g ξ‖ + 2 * (‖ξ‖ ^ 2 * ‖g ξ‖) +
      ‖ξ‖ ^ 4 * ‖g ξ‖)) :=
    (((g.integrable_pow_mul volume 0).add ((g.integrable_pow_mul volume 2).const_mul 2)).add
      (g.integrable_pow_mul volume 4)).const_mul B
  refine ne_top_of_le_ne_top hi.lintegral_lt_top.ne (lintegral_mono fun ξ => ?_)
  rw [← hgF, ← ofReal_norm (g ξ), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 + ‖ξ‖ ^ 2) ^ s ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by
    rw [← Real.rpow_two (1 + ‖ξ‖ ^ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg ‖ξ‖)) hs
  calc (1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 * (B * ‖g ξ‖) := by
        refine mul_le_mul h1 ?_ (sq_nonneg _) (sq_nonneg _)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)
    _ = _ := by ring

/-- Fourier inversion for a smooth function with compact support. -/
private theorem eq_integral_fourier {F : E₂ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) (x : E₂) :
    (F x : ℂ) = ∫ ξ, (𝐞 ⟪ξ, x⟫ : ℂ) * 𝓕 (fun x => (F x : ℂ)) ξ := by
  have hgs : ContDiff ℝ (⊤ : ℕ∞) fun x => (F x : ℂ) := Complex.ofRealCLM.contDiff.comp hF
  have hgc : HasCompactSupport fun x => (F x : ℂ) := hc.comp_left Complex.ofReal_zero
  have hi : Integrable fun x => (F x : ℂ) := hgs.continuous.integrable_of_hasCompactSupport hgc
  have hFi : Integrable (𝓕 fun x => (F x : ℂ)) :=
    (𝓕 (hgc.toSchwartzMap hgs) : SchwartzMap E₂ ℂ).integrable
  have h1 := congrFun (hgs.continuous.fourierInv_fourier_eq hi hFi) x
  rw [← h1, Real.fourierInv_eq]
  rfl

/-- The Fourier side of the bound: the combination of the values of `F` is at most the product of
the two weighted norms. `t = 1` for the increments, `t = 0` for the values. -/
theorem sq_sum_le_fourier {F : E₂ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (x : ι → E₂) (t : ℝ) (K : E₂ → ℝ) (hKm : Measurable K)
    (hK : ∀ ξ, ξ ≠ 0 → 0 < K ξ) (p : ℝ) :
    ENNReal.ofReal ((∑ i ∈ s, a i * (F (x i) - t * F 0)) ^ 2) ≤
      (∫⁻ ξ, ‖𝓕 (fun x => (F x : ℂ)) ξ‖ₑ ^ 2 * ENNReal.ofReal (K ξ ^ p)) *
        ∫⁻ ξ, ‖∑ i ∈ s, (a i : ℂ) * ((𝐞 (-⟪x i, ξ⟫) : ℂ) - t)‖ₑ ^ 2 *
          ENNReal.ofReal (K ξ ^ (-p)) := by
  set f : E₂ → ℂ := 𝓕 fun x => (F x : ℂ) with hf
  set S : E₂ → ℂ := fun ξ => ∑ i ∈ s, (a i : ℂ) * ((𝐞 (-⟪x i, ξ⟫) : ℂ) - t) with hS
  have hgs : ContDiff ℝ (⊤ : ℕ∞) fun x => (F x : ℂ) := Complex.ofRealCLM.contDiff.comp hF
  have hgc : HasCompactSupport fun x => (F x : ℂ) := hc.comp_left Complex.ofReal_zero
  have hfi : Integrable f := (𝓕 (hgc.toSchwartzMap hgs) : SchwartzMap E₂ ℂ).integrable
  have hfc : Continuous f := (𝓕 (hgc.toSchwartzMap hgs) : SchwartzMap E₂ ℂ).continuous
  have hSc : Continuous S := by
    rw [hS]
    fun_prop
  have hconj : ∀ ξ, starRingEnd ℂ (S ξ) =
      ∑ i ∈ s, (a i : ℂ) * ((𝐞 ⟪ξ, x i⟫ : ℂ) - t) := by
    intro ξ
    rw [hS, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg, real_inner_comm]
  have hint : ∀ y : E₂, Integrable fun ξ => (𝐞 ⟪ξ, y⟫ : ℂ) * f ξ := by
    intro y
    refine hfi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun ξ => (Circle.norm_coe _).le)
  have h0 : (F 0 : ℂ) = ∫ ξ, f ξ := by
    rw [eq_integral_fourier hF hc 0]
    simp [hf]
  have hT : ((∑ i ∈ s, a i * (F (x i) - t * F 0) : ℝ) : ℂ) = ∫ ξ, f ξ * starRingEnd ℂ (S ξ) := by
    have h1 : ∀ i, (a i : ℂ) * ((F (x i) : ℂ) - t * (F 0 : ℂ)) =
        ∫ ξ, f ξ * ((a i : ℂ) * ((𝐞 ⟪ξ, x i⟫ : ℂ) - t)) := by
      intro i
      have h2 : ∫ ξ, f ξ * ((a i : ℂ) * ((𝐞 ⟪ξ, x i⟫ : ℂ) - t)) =
          (a i : ℂ) * ((∫ ξ, (𝐞 ⟪ξ, x i⟫ : ℂ) * f ξ) - t * ∫ ξ, f ξ) := by
        rw [← integral_const_mul (t : ℂ), ← integral_sub (hint _) (hfi.const_mul _),
          ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only; ring)
      rw [h2, ← h0, eq_integral_fourier hF hc (x i)]
    have h3 : ∀ i ∈ s, Integrable fun ξ => f ξ * ((a i : ℂ) * ((𝐞 ⟪ξ, x i⟫ : ℂ) - t)) := by
      intro i _
      refine (((hint (x i)).sub (hfi.const_mul (t : ℂ))).const_mul (a i : ℂ)).congr
        (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [Pi.sub_apply]
      ring
    push_cast
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← integral_finsetSum _ h3]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [hconj, Finset.mul_sum])
  have hae : ∀ᵐ ξ : E₂, ξ ≠ 0 := by
    rw [ae_iff]
    simp
  set u : E₂ → ℝ≥0∞ := fun ξ => ‖f ξ‖ₑ * ENNReal.ofReal (K ξ ^ (p / 2)) with hu
  set v : E₂ → ℝ≥0∞ := fun ξ => ‖S ξ‖ₑ * ENNReal.ofReal (K ξ ^ (-p / 2)) with hv
  have hum : Measurable u := hfc.measurable.enorm.mul (hKm.pow_const _).ennreal_ofReal
  have hvm : Measurable v := hSc.measurable.enorm.mul (hKm.pow_const _).ennreal_ofReal
  have huv : ∫⁻ ξ, ‖f ξ‖ₑ * ‖S ξ‖ₑ = ∫⁻ ξ, (u * v) ξ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    have hk := hK ξ hξ
    have h1 : ENNReal.ofReal (K ξ ^ (p / 2)) * ENNReal.ofReal (K ξ ^ (-p / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hk.le _), ← Real.rpow_add hk,
        show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    simp only [Pi.mul_apply, hu, hv]
    rw [mul_mul_mul_comm, h1, mul_one]
  have hsq : ∀ (z : ℝ≥0∞) (ξ : E₂) (q : ℝ), ξ ≠ 0 →
      (z * ENNReal.ofReal (K ξ ^ (q / 2))) ^ (2 : ℝ) = z ^ 2 * ENNReal.ofReal (K ξ ^ q) := by
    intro z ξ q hξ
    have hk := hK ξ hξ
    rw [ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hk.le _),
      ← Real.rpow_mul_natCast hk.le]
    norm_num
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hum.aemeasurable hvm.aemeasurable
  have h1 : ∫⁻ ξ, u ξ ^ (2 : ℝ) = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 * ENNReal.ofReal (K ξ ^ p) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    exact hsq _ ξ p hξ
  have h2 : ∫⁻ ξ, v ξ ^ (2 : ℝ) = ∫⁻ ξ, ‖S ξ‖ₑ ^ 2 * ENNReal.ofReal (K ξ ^ (-p)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    exact hsq _ ξ (-p) hξ
  have hmain : ‖∑ i ∈ s, a i * (F (x i) - t * F 0)‖ₑ ≤ ∫⁻ ξ, ‖f ξ‖ₑ * ‖S ξ‖ₑ := by
    rw [← ofReal_norm, ← Complex.norm_real, hT, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun ξ => ?_)
    rw [enorm_mul, RCLike.enorm_conj]
  have hsqr : ∀ z : ℝ≥0∞, (z ^ (1 / 2 : ℝ)) ^ 2 = z := fun z => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc ENNReal.ofReal ((∑ i ∈ s, a i * (F (x i) - t * F 0)) ^ 2)
      = ‖∑ i ∈ s, a i * (F (x i) - t * F 0)‖ₑ ^ 2 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    _ ≤ ((∫⁻ ξ, u ξ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ ξ, v ξ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        exact (hmain.trans_eq huv).trans cs
    _ = _ := by rw [mul_pow, hsqr, hsqr, h1, h2]

end PlanarASD.Shift
