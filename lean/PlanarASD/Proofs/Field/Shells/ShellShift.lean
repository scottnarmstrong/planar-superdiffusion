module

public import PlanarASD.Statements.Field.Shells
import Mathlib.Analysis.Calculus.MeanValue
import PlanarASD.Proofs.Field.Shells.ShellIntegral

/-! # The change of one shell by a shift

Proof of `ShellShift` (proof of Lemma 4.4, Lemma 4.8). The function that a shift of the shell
`3 ^ n` adds is an integral over this shell; its smoothness and the size of its derivatives are in
`ShellIntegral`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

namespace Shells

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- An integral over the noise of one shell. -/
private theorem integral_shell (n : ℤ) {f : NoisePoint → ℝ}
    (hf : ∀ᵐ p ∂noiseMeasure μ, p.1 ≠ n → f p = 0) :
    ∫ p, f p ∂noiseMeasure μ = ∫ q, f (n, q) ∂μ.prod (volume : Measure Plane) := by
  have hS : MeasurableSet (shells {n}) := measurable_fst (measurableSet_singleton n)
  have e : f =ᵐ[noiseMeasure μ] (shells {n}).indicator f := by
    filter_upwards [hf] with p hp
    by_cases h : p ∈ shells {n}
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hp h]
  rw [integral_congr_ae e, integral_indicator hS, restrict_shell,
    measurableEmbedding_prodMk_left n |>.integral_map]

private theorem memLp_section (h : NoiseSpace μ) (n : ℤ) :
    MemLp (fun q => h (n, q)) 2 (μ.prod (volume : Measure Plane)) ∧
      (eLpNorm (fun q => h (n, q)) 2 (μ.prod (volume : Measure Plane))).toReal ≤ ‖h‖ := by
  have hm := Lp.memLp h
  have h1 : MemLp h 2 ((μ.prod (volume : Measure Plane)).map (Prod.mk n)) := by
    rw [← restrict_shell]; exact hm.restrict _
  have e : eLpNorm (fun q => h (n, q)) 2 (μ.prod (volume : Measure Plane)) ≤
      eLpNorm h 2 (noiseMeasure μ) := by
    calc _ = eLpNorm h 2 ((μ.prod (volume : Measure Plane)).map (Prod.mk n)) :=
          (eLpNorm_map_measure h1.aestronglyMeasurable measurable_prodMk_left.aemeasurable).symm
      _ ≤ _ := by rw [← restrict_shell]; exact eLpNorm_mono_measure _ Measure.restrict_le_self
  exact ⟨e.trans_lt hm, ENNReal.toReal_mono hm.ne e⟩

/-- The two bounds of an increment, from the size of a function and of its derivative. -/
private theorem increment_bound {F : Plane → ℝ} (hF : Differentiable ℝ F) {K l R γ : ℝ}
    (hK : 0 ≤ K) (hl : 0 < l) (hR : 0 < R) (h0 : ∀ x, ‖F x‖ ≤ K * l ^ γ)
    (h1 : ∀ x, ‖fderiv ℝ F x‖ ≤ K * l ^ (γ - 1)) {x y : Plane} (hxy : ‖x - y‖ ≤ 2 * R) :
    |F x - F y| ≤ 2 * K * R ^ γ * min ((l / R) ^ γ) ((R / l) ^ (1 - γ)) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have e : R ^ γ * (l / R) ^ γ = l ^ γ := by
      rw [← Real.mul_rpow hR.le (by positivity), mul_div_cancel₀ _ hR.ne']
    rw [mul_assoc, e]
    have := norm_sub_le (F x) (F y)
    rw [Real.norm_eq_abs] at this
    linarith [h0 x, h0 y]
  · have e : R ^ γ * (R / l) ^ (1 - γ) = R * l ^ (γ - 1) := by
      rw [Real.div_rpow hR.le hl.le, ← mul_div_assoc, ← Real.rpow_add hR, add_sub_cancel,
        Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hl.le, neg_sub]
    rw [mul_assoc, e]
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hF z)
      (fun z _ => h1 z) (mem_univ y) (mem_univ x)
    rw [Real.norm_eq_abs] at this
    calc _ ≤ K * l ^ (γ - 1) * ‖x - y‖ := this
      _ ≤ K * l ^ (γ - 1) * (2 * R) := by gcongr
      _ = _ := by ring

end Shells

open Shells in
/-- `ShellShift`, proof of Lemma 4.4, Lemma 4.8: a shift of one shell of the noise adds a smooth
function to the field, with the bounds of the derivatives and of the increments. -/
theorem ShellShift.proof : ShellShift.Stmt := by
  intro φ μ _ hφ hμ b hb m
  have h1 := hφ.contDiff
  have h2 := hφ.hasCompactSupport
  choose C hC hbd using fun j : ℕ => exists_iteratedFDeriv_bound hμ j ℝ φ h1 h2 1
  let K : ℝ := ∑ j ∈ Finset.range (m + 2), C j
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => hC j
  have hCK : ∀ j ≤ m + 1, C j ≤ K := fun j hj =>
    Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.2 (by omega))
  refine ⟨2 * K, fun γ hγ n h hn => ?_⟩
  have hγ1 : |γ| ≤ 1 := abs_le.2 ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  obtain ⟨hg, hgn⟩ := memLp_section h n
  set g : ℝ × Plane → ℝ := fun q => h (n, q) with hgdef
  let F : Plane → ℝ := shellInt μ γ φ n g
  have hF : ∀ k : ℕ, ContDiff ℝ k F := fun k => contDiff_shellInt hμ hg n k ℝ φ h1 h2 γ
  have hd : ∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ K * (3 : ℝ) ^ ((γ - j) * n) * ‖h‖ :=
    fun j hj x => (hbd j γ hγ1 n g hg x).trans (by gcongr; exact hCK j hj)
  have hint : ∀ x, Integrable (fun q => shellKernel γ φ x (n, q) * h (n, q))
      (μ.prod (volume : Measure Plane)) := fun x =>
    (integrable_shellInt hμ hg h1.continuous h2 γ n x).congr (.of_forall fun q => mul_comm _ _)
  have hFx : ∀ x, ∫ q, shellKernel γ φ x (n, q) * h (n, q) ∂μ.prod (volume : Measure Plane) =
      F x := fun x => integral_congr_ae (.of_forall fun q => mul_comm _ _)
  have hz : ∀ k : NoisePoint → ℝ, ∀ᵐ p ∂noiseMeasure μ, p.1 ≠ n → k p * h p = 0 := fun k => by
    filter_upwards [hn] with p hp hpn
    rw [hp hpn, mul_zero]
  refine ⟨F, contDiff_infty.2 hF, fun x => ?_, fun x => ?_, fun x => ?_, fun j hj x => ?_, ?_⟩
  · rw [integral_shell n (hz _), hFx]
  · rw [integral_shell n (hz _), ← hFx x, ← hFx 0, ← integral_sub (hint x) (hint 0)]
    simp only [streamKernel, sub_mul]
  · rw [integral_shell n (hz _)]
    simp only [tildeKernel]
    split_ifs with h0
    · rw [← hFx x, ← hFx 0, ← integral_sub (hint x) (hint 0)]
      simp only [sub_mul]
    · simp only [sub_zero, hFx]
  · refine (hd j (by omega) x).trans ?_
    gcongr
    linarith
  · intro R hR x y hxy
    have hl : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
    have hp : ∀ a : ℝ, ((3 : ℝ) ^ n) ^ a = (3 : ℝ) ^ (a * n) := fun a => by
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), mul_comm]
    have := increment_bound (K := K * ‖h‖) (γ := γ) ((hF 1).differentiable (by simp))
      (by positivity) hl hR
      (fun z => by
        have := hd 0 (by omega) z
        rw [norm_iteratedFDeriv_zero] at this
        rw [hp]; convert this using 1; push_cast; ring_nf)
      (fun z => by
        have := hd 1 (by omega) z
        rw [norm_iteratedFDeriv_one] at this
        rw [hp]; convert this using 1; push_cast; ring) hxy
    rwa [← mul_assoc 2 K] at this

end PlanarASD
