module

public import PlanarASD.Proofs.Process.Square.Unique
public import PlanarASD.Statements.Background.Process.SquareSemigroup
import PlanarASD.Proofs.PDE.Resolvent.Existence
import PlanarASD.Proofs.PDE.Resolvent.Sobolev

/-! # The setting of an open square

Tool for §12.1: a continuous stream is bounded in the square, and the Lax-Milgram and Poincaré
lemmas give the `Setting`. Also the passage between `IsDirichletSolution` and `Solves`. -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarASD.SquareSemi

variable {ν M l : ℝ} {ψ : Plane → ℝ} {z : Plane}

/-- A continuous stream is bounded in a square. -/
theorem exists_stream (hψ : Continuous ψ) (z : Plane) (l : ℝ) :
    ∃ M, Stream (openSquare z l) ψ M := by
  obtain ⟨C, hC⟩ := (Spaces.isBounded_openSquare z l).isCompact_closure.exists_bound_of_continuousOn
    hψ.continuousOn
  refine ⟨max C 0, le_max_right _ _, hψ.aestronglyMeasurable, ?_⟩
  filter_upwards [ae_restrict_mem (Spaces.isOpen_openSquare z l).measurableSet] with x hx
  exact (hC x (subset_closure hx)).trans (le_max_left _ _)

theorem setting_square (hν : 0 < ν) (hs : Stream (openSquare z l) ψ M) :
    Setting (openSquare z l) ν ψ M := by
  have hfin := Spaces.volume_openSquare_ne_top z l
  refine ⟨hν, Spaces.isOpen_openSquare z l, hs, ?_, fun lam hlam f => ?_⟩
  · refine ⟨√(Resolvent.sobolevConst ^ 2 * (volume (openSquare z l)).toReal), Real.sqrt_nonneg _,
      fun x hx => ?_⟩
    have hK : 0 ≤ Resolvent.sobolevConst ^ 2 * (volume (openSquare z l)).toReal :=
      mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    have h1 := Resolvent.poincare_integral (mem_V.1 hx) hfin
    have e1 : ‖x.1‖ ^ 2 = ∫ a in openSquare z l, x.1 a ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_HU (ae_eq_refl _) (ae_eq_refl _)]
      simp only [sq]
    have e2 : ‖x.2‖ ^ 2 = ∫ a in openSquare z l, ‖x.2 a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_KU (ae_eq_refl _) (ae_eq_refl _)]
      simp only [real_inner_self_eq_norm_sq]
    rw [← e1, ← e2] at h1
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 ?_
    rwa [mul_pow, Real.sq_sqrt hK]
  · have hψ : MemLp ψ ∞ (volume.restrict (openSquare z l)) :=
      memLp_top_of_bound hs.meas M (by simpa only [Real.norm_eq_abs] using hs.bound)
    obtain ⟨u, p, hu, h⟩ := Resolvent.exists_solution hfin hν hlam.le hψ (Lp.memLp f)
    refine ⟨_, mk_mem_V hu, fun y hy => ?_⟩
    have hy' := h _ _ (mem_V.1 hy)
    rw [inner_HU hu.memLp.coeFn_toLp (ae_eq_refl _),
      ← integral_flux hs hu.gradMemLp.coeFn_toLp.symm.symm (ae_eq_refl _),
      inner_HU (ae_eq_refl _) (ae_eq_refl _)]
    exact hy'

variable {U : Set Plane}

/-- A solution in the sense of `IsDirichletSolution` is the resolvent. -/
theorem res_of_solution (h : Setting U ν ψ M) (lam : PositiveShift) {f w : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hw : IsDirichletSolution ν ψ U lam f w) :
    w =ᵐ[volume.restrict U] res h lam (hf.toLp f) := by
  obtain ⟨p, hp, hw⟩ := hw
  have hs : Solves h lam (hf.toLp f) (hp.memLp.toLp w, hp.gradMemLp.toLp p) := by
    refine ⟨mk_mem_V hp, fun y hy => eqn_of_test h.stream (fun φ hφ => ?_) hy⟩
    rw [inner_HU hp.memLp.coeFn_toLp (coeFn_testFun hφ),
      ← integral_flux h.stream hp.gradMemLp.coeFn_toLp (coeFn_testGrad hφ),
      inner_HU hf.coeFn_toLp (coeFn_testFun hφ)]
    exact hw φ hφ
  rw [← eq_res h hs]
  exact hp.memLp.coeFn_toLp.symm

/-- The resolvent in the sense of `IsDirichletSolution`. -/
theorem solution_res (h : Setting U ν ψ M) (lam : PositiveShift) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    IsDirichletSolution ν ψ U lam f (res h lam (hf.toLp f)) := by
  refine ⟨grad h lam (hf.toLp f), mem_V.1 (res_mem h lam _), fun φ hφ => ?_⟩
  have e := res_eqn h lam (hf.toLp f) (test_mem_V hφ)
  rw [inner_HU (ae_eq_refl _) (coeFn_testFun hφ),
    ← integral_flux h.stream (ae_eq_refl _) (coeFn_testGrad hφ),
    inner_HU hf.coeFn_toLp (coeFn_testFun hφ)] at e
  exact e

end PlanarASD.SquareSemi
