module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # A smooth step and a smooth approximation of the positive part

Tool for the truncations and for the cut-off functions of this folder. -/

public section

open Filter Topology Set

namespace PlanarASD.Resolvent

open Real (smoothTransition)

theorem hasDerivAt_step (s : ℝ) : HasDerivAt smoothTransition (deriv smoothTransition s) s :=
  ((smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt

theorem deriv_step_of_nonpos {s : ℝ} (hs : s ≤ 0) : deriv smoothTransition s = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => ?_)
  rw [smoothTransition.zero_of_nonpos hs]
  exact smoothTransition.nonneg t

theorem deriv_step_of_one_le {s : ℝ} (hs : 1 ≤ s) : deriv smoothTransition s = 0 := by
  refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => ?_)
  rw [smoothTransition.one_of_one_le hs]
  exact smoothTransition.le_one t

/-- The derivative of the smooth step is bounded. -/
theorem exists_deriv_step_le : ∃ B : ℝ, 0 < B ∧ ∀ s, |deriv smoothTransition s| ≤ B := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨max B 1, by positivity, fun s => ?_⟩
  rcases le_total s 0 with h | h
  · rw [deriv_step_of_nonpos h]; simp
  rcases le_total 1 s with h' | h'
  · rw [deriv_step_of_one_le h']; simp
  · exact (hB s ⟨h, h'⟩).trans (le_max_left _ _)

/-- Smooth approximations of `t ↦ max (t - c) 0`. -/
@[expose] noncomputable def softPos (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (t - c) * smoothTransition (n * (t - c))

theorem contDiff_softPos (c : ℝ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (softPos c n) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => t - c := contDiff_id.sub contDiff_const
  exact h.mul (smoothTransition.contDiff.comp (contDiff_const.mul h))

theorem softPos_nonneg (c : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ softPos c n t := by
  rcases le_total t c with h | h
  · rw [softPos, smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)), mul_zero]
  · exact mul_nonneg (by linarith) (smoothTransition.nonneg _)

theorem softPos_eq_zero_of_le {c t : ℝ} (n : ℕ) (h : t ≤ c) : softPos c n t = 0 := by
  rw [softPos, smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)), mul_zero]

theorem softPos_zero {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : softPos c n 0 = 0 :=
  softPos_eq_zero_of_le n hc

theorem deriv_softPos (c : ℝ) (n : ℕ) (t : ℝ) : deriv (softPos c n) t =
    smoothTransition (n * (t - c)) + n * (t - c) * deriv smoothTransition (n * (t - c)) := by
  have h1 : HasDerivAt (fun t : ℝ => t - c) 1 t := (hasDerivAt_id t).sub_const c
  have h2 : HasDerivAt (fun t : ℝ => n * (t - c)) (n * 1) t := h1.const_mul _
  have h3 := h1.mul ((hasDerivAt_step (n * (t - c))).comp t h2)
  refine h3.deriv.trans ?_
  simp only [Function.comp_apply]
  ring

theorem exists_deriv_softPos_le : ∃ K : ℝ, 0 < K ∧ ∀ c n t, |deriv (softPos c n) t| ≤ K := by
  obtain ⟨B, hB, h⟩ := exists_deriv_step_le
  refine ⟨1 + B, by positivity, fun c n t => ?_⟩
  rw [deriv_softPos]
  set s := n * (t - c)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (smoothTransition.nonneg _)]; exact smoothTransition.le_one _
  · rcases le_total s 0 with h0 | h0
    · rw [deriv_step_of_nonpos h0]; simpa using hB.le
    rcases le_total 1 s with h1 | h1
    · rw [deriv_step_of_one_le h1]; simpa using hB.le
    · rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (h s)

private theorem eventually_one_le {c t : ℝ} (h : c < t) : ∀ᶠ n : ℕ in atTop, 1 ≤ n * (t - c) :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 h)).eventually_ge_atTop 1

theorem tendsto_softPos (c t : ℝ) :
    Tendsto (fun n => softPos c n t) atTop (𝓝 (max (t - c) 0)) := by
  rcases le_or_gt t c with h | h
  · rw [max_eq_right (by linarith)]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [softPos, smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)), mul_zero]
  · rw [max_eq_left (by linarith)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_one_le h] with n hn
    rw [softPos, smoothTransition.one_of_one_le hn, mul_one]

theorem tendsto_deriv_softPos (c t : ℝ) :
    Tendsto (fun n => deriv (softPos c n) t) atTop (𝓝 (if c < t then 1 else 0)) := by
  simp only [deriv_softPos]
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_one_le h] with n hn
    rw [smoothTransition.one_of_one_le hn, deriv_step_of_one_le hn, mul_zero, add_zero]
  · refine tendsto_const_nhds.congr fun n => ?_
    have : n * (t - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)
    rw [smoothTransition.zero_of_nonpos this, deriv_step_of_nonpos this, mul_zero, add_zero]

end PlanarASD.Resolvent
