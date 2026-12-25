module

public import PlanarASD.Defs.Particle
public import Mathlib.Order.Filter.Ultrafilter.Basic
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Resolvent.Space
import PlanarASD.Proofs.PDE.Resolvent.Sobolev
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-! # Weak limits in `H¹₀(U)`

Tool for the proof of Proposition 12.4: a sequence in `H¹₀(U)` that converges in `L²` and has
bounded gradients has its limit in `H¹₀(U)`, and the gradients converge weakly along an
ultrafilter. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.Whole

open Resolvent

/-- Weak compactness in a Hilbert space, along an ultrafilter. -/
private theorem exists_weak_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : ℕ → E} {R : ℝ} (hR : ∀ n, ‖x n‖ ≤ R) :
    ∃ y : E, ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (x n)) (hyperfilter ℕ) (𝓝 (L y)) := by
  let Φ : ℕ → WeakDual ℝ E := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (x n))
  have hc := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 R
  have hΦ : ∀ n, Φ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R := by
    intro n
    have h1 : ‖InnerProductSpace.toDual ℝ E (x n)‖ ≤ R := by
      rw [LinearIsometryEquiv.norm_map]
      exact hR n
    exact mem_closedBall_zero_iff.2 h1
  obtain ⟨y', -, hy'⟩ := hc.ultrafilter_le_nhds ((hyperfilter ℕ).map Φ)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hΦ)))
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual y'), fun L => ?_⟩
  have h1 : Tendsto (fun n => Φ n ((InnerProductSpace.toDual ℝ E).symm L)) (hyperfilter ℕ)
      (𝓝 (y' ((InnerProductSpace.toDual ℝ E).symm L))) :=
    ((WeakDual.eval_continuous _).tendsto y').comp hy'
  have e1 : ∀ v : E, L v = ⟪v, (InnerProductSpace.toDual ℝ E).symm L⟫ := fun v => by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp only [e1]
  rw [InnerProductSpace.toDual_symm_apply]
  exact h1

/-- The limit of a sequence that is bounded in `H¹₀(U)` and converges in `L²(U)`. -/
theorem isH10_of_bounded {U : Set Plane} {u : ℕ → Plane → ℝ} {p : ℕ → Plane → Plane}
    {v : Plane → ℝ} (h : ∀ n, IsH10 U (u n) (p n)) (hv : MemLp v 2 (volume.restrict U))
    (hlim : Tendsto (fun n => eLpNorm (fun x => u n x - v x) 2 (volume.restrict U)) atTop (𝓝 0))
    {C : ℝ} (hC : ∀ n, ∫ x in U, ‖p n x‖ ^ 2 ≤ C) :
    ∃ q, IsH10 U v q ∧ ∀ g : Plane → Plane, MemLp g 2 (volume.restrict U) →
      Tendsto (fun n => ∫ x in U, ⟪p n x, g x⟫) (hyperfilter ℕ) (𝓝 (∫ x in U, ⟪q x, g x⟫)) := by
  have hL : Tendsto (fun n => (h n).memLp.toLp (u n)) atTop (𝓝 (hv.toLp v)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u (fun n => (h n).memLp) v hv).2 hlim
  obtain ⟨A, hA⟩ := hL.norm.bddAbove_range
  have hA' : ∀ n, ‖(h n).memLp.toLp (u n)‖ ≤ A := fun n => hA ⟨n, rfl⟩
  have hbd : ∀ n, ‖H10Space.mk (h n)‖ ≤ √(A ^ 2 + C) := by
    intro n
    refine Real.le_sqrt_of_sq_le ?_
    rw [H10Space.norm_sq, H10Space.fst_mk, H10Space.snd_mk]
    refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hA' n) 2) ?_
    rw [Lp.norm_toLp, toReal_eLpNorm_sq (h n).gradMemLp]
    exact hC n
  obtain ⟨y, hy⟩ := exists_weak_limit hbd
  have hfst : H10Space.fst U y = hv.toLp v := by
    refine ext_inner_right ℝ fun w => ?_
    have t1 := hy ((innerSL ℝ w).comp (H10Space.fst U))
    have t2 : Tendsto (fun n => ⟪w, (h n).memLp.toLp (u n)⟫) (hyperfilter ℕ)
        (𝓝 ⟪w, hv.toLp v⟫) :=
      (((innerSL ℝ w).continuous.tendsto _).comp hL).mono_left Nat.hyperfilter_le_atTop
    have := tendsto_nhds_unique t1 t2
    rw [real_inner_comm, real_inner_comm w]
    exact this
  refine ⟨H10Space.snd U y, isH10_congr (H10Space.isH10 y) ?_ (EventuallyEq.refl _ _),
    fun g hg => ?_⟩
  · rw [hfst]
    exact hv.coeFn_toLp
  · have t1 := hy ((innerSL ℝ (hg.toLp g)).comp (H10Space.snd U))
    have e : ∀ r : Lp Plane 2 (volume.restrict U), ⟪hg.toLp g, r⟫ = ∫ x in U, ⟪r x, g x⟫ := by
      intro r
      rw [real_inner_comm, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
    have e2 : ∀ n, ((innerSL ℝ (hg.toLp g)).comp (H10Space.snd U)) (H10Space.mk (h n)) =
        ∫ x in U, ⟪p n x, g x⟫ := by
      intro n
      change ⟪hg.toLp g, H10Space.snd U (H10Space.mk (h n))⟫ = _
      rw [e, H10Space.snd_mk]
      refine integral_congr_ae ?_
      filter_upwards [(h n).gradMemLp.coeFn_toLp] with x hx
      rw [hx]
    simp only [e2] at t1
    rw [← e]
    exact t1

/-- The flux against a field, with the matrix moved to the other side. -/
theorem inner_flux_adjoint (ν : ℝ) (ψ : Plane → ℝ) (p g : Plane → Plane) (x : Plane) :
    ⟪flux ν ψ p x, g x⟫ = ⟪p x, flux ν (fun y => -ψ y) g x⟫ := by
  rw [inner_flux, real_inner_comm (flux _ _ _ _), inner_flux, inner_rot_left (g x),
    real_inner_comm (p x)]
  ring

/-- Weak convergence of the fluxes. -/
theorem tendsto_flux {U : Set Plane} {ν : ℝ} {ψ : Plane → ℝ} (hψ : MemLp ψ ∞ (volume.restrict U))
    {p : ℕ → Plane → Plane} {q g : Plane → Plane} (hg : MemLp g 2 (volume.restrict U))
    (h : ∀ g : Plane → Plane, MemLp g 2 (volume.restrict U) →
      Tendsto (fun n => ∫ x in U, ⟪p n x, g x⟫) (hyperfilter ℕ) (𝓝 (∫ x in U, ⟪q x, g x⟫))) :
    Tendsto (fun n => ∫ x in U, ⟪flux ν ψ (p n) x, g x⟫) (hyperfilter ℕ)
      (𝓝 (∫ x in U, ⟪flux ν ψ q x, g x⟫)) := by
  simp only [inner_flux_adjoint]
  exact h _ (memLp_flux hψ.neg hg)

end PlanarASD.Whole
