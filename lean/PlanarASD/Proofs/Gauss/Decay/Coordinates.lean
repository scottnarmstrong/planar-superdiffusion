module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Background.Gauss.Shift
import PlanarASD.Proofs.Gauss.Decay.Kernels
import PlanarASD.Proofs.Gauss.Decay.Overlap
import PlanarASD.Proofs.Gauss.Decay.Split
import PlanarASD.Proofs.Gauss.Shift.Smooth

/-! # Independent coordinates

Proofs of `IndependentCoordinatesTilde.Stmt` and `IndependentCoordinates.Stmt` (Lemma 4.4(iii)),
from `KernelIncrement` and `FieldLaw`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD

namespace Decay

/-- A finite combination of smooth functions with compact support. -/
private theorem contDiff_hasCompactSupport_sum {n : ℕ} (F : Fin n → C(Plane, ℝ))
    (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) (hFc : ∀ j, HasCompactSupport (F j)) (t : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑ j, t j * F j x) ∧
      HasCompactSupport (fun x => ∑ j, t j * F j x) := by
  refine ⟨ContDiff.sum fun j _ => contDiff_const.mul (hF j), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun j => (hFc j))
    fun x hx => ?_
  by_contra h
  refine hx (Finset.sum_eq_zero fun j _ => ?_)
  rw [image_eq_zero_of_notMem_tsupport fun hm => h (mem_iUnion.mpr ⟨j, hm⟩), mul_zero]

/-- A bound of the norm in `ℋ` from a bound of the price of a shift. -/
private theorem norm_sq_le_of_price {E : Type*} [NormedAddCommGroup E] {h : E} {C : ℝ≥0}
    {X : ℝ≥0∞} {Y : ℝ} (hY : 0 ≤ Y) (h1 : ‖h‖ₑ ^ 2 ≤ C * X) (h2 : X ≤ ENNReal.ofReal Y) :
    ‖h‖ ^ 2 ≤ C * Y := by
  have h3 := h1.trans (mul_le_mul_right h2 _)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg h), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hY)).mp h3

end Decay

open Decay

/-- Lemma 4.4 (iii) for `ψ̃`. -/
theorem IndependentCoordinatesTilde.proof_of (hKI : KernelIncrement.Stmt) (hFL : FieldLaw.Stmt) :
    IndependentCoordinatesTilde.Stmt := by
  have hSS : SmoothShift.Stmt := SmoothShift.proof_of hKI
  intro φ μ _ hφ hμ b hb
  obtain ⟨CKI, hCKI⟩ := hKI φ μ hφ hμ b hb
  obtain ⟨CSS, hCSS⟩ := hSS φ μ hφ hμ b hb
  obtain ⟨K, hK, hsum⟩ := exists_sobolev_sum_le b hb
  set M : ℝ := CSS * K + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨(√M)⁻¹, by positivity, fun γ hγ n N F hN hF hFc hF1 hov => ?_⟩
  have hγ0 : 0 < γ := hb.trans_le hγ.1
  -- the kernel vectors
  have hst : ∀ x, MemLp (streamKernel γ φ x) 2 (noiseMeasure μ) := fun x => (hCKI γ hγ x x).2.1
  have hsl : MemLp (partKernel (shells (Iic 0)) (shellKernel γ φ) 0) 2 (noiseMeasure μ) :=
    (memLp_shellsLe (μ := μ) hφ.contDiff.continuous (C := CKI) hb hγ.1 0
      (fun k => ⟨((hCKI γ hγ 0 0).1 k).1, ((hCKI γ hγ 0 0).1 k).2.1⟩) 0).1
  have htk : ∀ x, tildeKernel γ φ x =
      streamKernel γ φ x + partKernel (shells (Iic 0)) (shellKernel γ φ) 0 := by
    intro x
    funext p
    simp only [tildeKernel, streamKernel, partKernel, Pi.add_apply]
    by_cases hp : 0 < p.1
    · have : p ∉ shells (Iic 0) := fun h => not_le.mpr hp h
      rw [ite_eq_left hp, Set.indicator_of_notMem this, add_zero]
    · have : p ∈ shells (Iic 0) := not_lt.mp hp
      rw [ite_eq_right hp, Set.indicator_of_mem this, sub_zero, sub_add_cancel]
  have htm : ∀ x, MemLp (tildeKernel γ φ x) 2 (noiseMeasure μ) := fun x => by
    rw [htk]
    exact (hst x).add hsl
  set g : Plane → NoiseSpace μ := fun x => (htm x).toLp _ with hgd
  have hg : ∀ x, g x =ᵐ[noiseMeasure μ] tildeKernel γ φ x := fun x => (htm x).coeFn_toLp
  have hhol : ∀ x y, ‖g x - g y‖ ^ 2 ≤ CKI * ‖x - y‖ ^ (2 * γ) := by
    intro x y
    refine le_trans (le_of_eq ?_) (hCKI γ hγ x y).2.2
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g x) (g y), hg x, hg y] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, htk, htk, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub,
      pow_two]
  refine exists_split hFL g (tildeKernel γ φ) hg hγ0 hhol n N hN F hM0 fun t => ?_
  obtain ⟨hHs, hHc⟩ := contDiff_hasCompactSupport_sum F hF hFc t
  obtain ⟨h, hhn, -, hhH⟩ := (hCSS γ hγ _ hHs hHc).2
  have hY : 0 ≤ K * N * ∑ j, t j ^ 2 :=
    mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  refine ⟨h, ?_, fun x => ?_⟩
  · refine (norm_sq_le_of_price hY hhn ((hsum γ hγ n N (fun j => F j) hF hFc hov t).2 hF1)).trans ?_
    have h1 : (CSS : ℝ) * K ≤ M := by linarith
    have h2 : (0 : ℝ) ≤ N * ∑ j, t j ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith
  · rw [inner_eq_integral]
    refine Eq.trans (integral_congr_ae ?_) (hhH x)
    filter_upwards [hg x] with p hp
    rw [hp]

/-- Lemma 4.4 (iii) for `ψ`. -/
theorem IndependentCoordinates.proof_of (hKI : KernelIncrement.Stmt) (hFL : FieldLaw.Stmt) :
    IndependentCoordinates.Stmt := by
  have hSS : SmoothShift.Stmt := SmoothShift.proof_of hKI
  intro φ μ _ hφ hμ b hb
  obtain ⟨CKI, hCKI⟩ := hKI φ μ hφ hμ b hb
  obtain ⟨CSS, hCSS⟩ := hSS φ μ hφ hμ b hb
  obtain ⟨K, hK, hsum⟩ := exists_sobolev_sum_le b hb
  set M : ℝ := CSS * K + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨(√M)⁻¹, by positivity, fun γ hγ n N F hN hF hFc hF1 hov => ?_⟩
  have hγ0 : 0 < γ := hb.trans_le hγ.1
  have hst : ∀ x, MemLp (streamKernel γ φ x) 2 (noiseMeasure μ) := fun x => (hCKI γ hγ x x).2.1
  set g : Plane → NoiseSpace μ := fun x => (hst x).toLp _ with hgd
  have hg : ∀ x, g x =ᵐ[noiseMeasure μ] streamKernel γ φ x := fun x => (hst x).coeFn_toLp
  have hhol : ∀ x y, ‖g x - g y‖ ^ 2 ≤ CKI * ‖x - y‖ ^ (2 * γ) := by
    intro x y
    refine le_trans (le_of_eq ?_) (hCKI γ hγ x y).2.2
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g x) (g y), hg x, hg y] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, pow_two]
  obtain ⟨ν, hν, hνG, hlaw⟩ := exists_split hFL g (streamKernel γ φ) hg hγ0 hhol n N hN
    (fun j => F j - .const _ (F j 0)) hM0 fun t => by
      obtain ⟨hHs, hHc⟩ := contDiff_hasCompactSupport_sum F hF hFc t
      obtain ⟨h, hhn, hhH⟩ := (hCSS γ hγ _ hHs hHc).1
      have hY : 0 ≤ K * N * ∑ j, t j ^ 2 :=
        mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun j _ => sq_nonneg _)
      refine ⟨h, ?_, fun x => ?_⟩
      · refine (norm_sq_le_of_price hY hhn
          ((hsum γ hγ n N (fun j => F j) hF hFc hov t).1 hF1)).trans ?_
        have h1 : (CSS : ℝ) * K ≤ M := by linarith
        have h2 : (0 : ℝ) ≤ N * ∑ j, t j ^ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
        have := mul_le_mul_of_nonneg_right h1 h2
        linarith
      · have e : ∑ j, t j * (F j - .const _ (F j 0) : C(Plane, ℝ)) x =
            (∑ j, t j * F j x) - ∑ j, t j * F j 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
        rw [e, inner_eq_integral]
        refine Eq.trans (integral_congr_ae ?_) (hhH x)
        filter_upwards [hg x] with p hp
        rw [hp]
  refine ⟨ν, hν, hνG, fun Ω _ P _ ψ hψ => ?_⟩
  obtain ⟨W, hW, hf⟩ := hψ
  exact hlaw Ω P W ψ hW hf

end PlanarASD
