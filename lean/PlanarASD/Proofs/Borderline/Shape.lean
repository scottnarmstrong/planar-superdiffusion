module

public import PlanarASD.Defs.CellsRing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The function `χ` and the squares `B_1, …, B_N` of §11.3 exist. -/

public section

open Set

namespace PlanarASD

private theorem isOpen_openSquare (z : Plane) (l : ℝ) : IsOpen (openSquare z l) := by
  simp only [openSquare, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop)

private theorem mem_openSquare_self (z : Plane) {l : ℝ} (hl : 0 < l) : z ∈ openSquare z l := by
  intro i; simpa using hl

/-- A point of the closed square of side `l` has at most the distance `l` from the centre. -/
private theorem norm_sub_le_of_mem_closedSquare {z x : Plane} {l : ℝ} (h : x ∈ closedSquare z l) :
    ‖x - z‖ ≤ l := by
  have h0 := h 0
  have h1 := h 1
  have hl : 0 ≤ l := by linarith [abs_nonneg (x 0 - z 0)]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨hl, ?_⟩
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0 - z 0), abs_nonneg (x 1 - z 1)]

/-- There are a function `χ` and squares `B_i` as in §11.3. -/
theorem exists_ringShape :
    ∃ (χ : C(Plane, ℝ)) (N : ℕ) (b : Fin N → Plane), IsRingShape χ b := by
  let g : Plane → ℝ := fun x =>
    Real.smoothTransition (4 * (‖x‖ ^ 2 - 9 / 4)) * Real.smoothTransition (4 * (25 / 4 - ‖x‖ ^ 2))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))))
  have hz : ∀ y : Plane, ¬ (3 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 2) → g y = 0 := by
    intro y hy
    rcases lt_or_ge ‖y‖ (3 / 2) with h | h
    · exact mul_eq_zero_of_left
        (Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y])) _
    · have h' : 5 / 2 < ‖y‖ := by
        by_contra h2
        exact hy ⟨h, not_lt.1 h2⟩
      exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by nlinarith))
  let A : Set Plane := {y | 3 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 2}
  have hAc : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hA : IsCompact A := (isCompact_closedBall (0 : Plane) (5 / 2)).of_isClosed_subset hAc
    fun y hy => mem_closedBall_zero_iff.2 hy.2
  obtain ⟨t, htA, ht⟩ := hA.elim_nhds_subcover (fun x => openSquare x (1 / 3))
    fun x _ => (isOpen_openSquare x _).mem_nhds (mem_openSquare_self x (by norm_num))
  refine ⟨⟨g, hg.continuous⟩, t.card, fun i => (t.equivFin.symm i : Plane), hg, ?_, ?_, ?_, hz, ?_,
    ?_⟩
  · intro x y h; simp only [ContinuousMap.coe_mk, g, h]
  · intro y
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩
  · intro y hy
    rw [abs_le] at hy
    simp only [ContinuousMap.coe_mk, g]
    rw [Real.smoothTransition.one_of_one_le (by nlinarith),
      Real.smoothTransition.one_of_one_le (by nlinarith), one_mul]
  · intro i y hy
    have h1 := htA _ (t.equivFin.symm i).2
    have h2 := norm_sub_le_of_mem_closedSquare hy
    have h3 := norm_sub_norm_le y (t.equivFin.symm i : Plane)
    have h4 := norm_sub_norm_le (t.equivFin.symm i : Plane) y
    rw [norm_sub_rev] at h4
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · refine (closure_minimal (fun y hy => ?_) hAc : tsupport g ⊆ A).trans (ht.trans ?_)
    · by_contra h
      exact hy (hz y h)
    · intro y hy
      simp only [mem_iUnion, exists_prop] at hy ⊢
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨t.equivFin ⟨x, hx⟩, by simpa using hxy⟩

end PlanarASD
