module

public import PlanarASD.Proofs.PDE.Resolvent.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # The Hilbert space `H¹₀(U)`

`H10Space U` is the closed subspace of `L²(U) × L²(U; ℝ²)` of the pairs `(u, ∇u)` with `u ∈ H¹₀(U)`.
It is complete, so Mathlib's Lax-Milgram theorem applies.
The interface is `mem_H10Space`, `H10Space.mk`, `H10Space.isH10`, `H10Space.fst`, `H10Space.snd` and
the completeness. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.Resolvent

variable {U : Set Plane}

/-- The Hilbert space of the pairs `(u, ∇u)` with `u ∈ H¹₀(U)`. -/
@[expose] noncomputable def H10Space (U : Set Plane) :
    Submodule ℝ (WithLp 2 (Lp ℝ 2 (volume.restrict U) × Lp Plane 2 (volume.restrict U))) where
  carrier := {x | IsH10 U x.fst x.snd}
  add_mem' {x y} hx hy := isH10_congr (isH10_add hx hy)
    (Lp.coeFn_add x.fst y.fst).symm (Lp.coeFn_add x.snd y.snd).symm
  zero_mem' := isH10_congr isH10_zero (Lp.coeFn_zero _ _ _).symm (Lp.coeFn_zero _ _ _).symm
  smul_mem' c x hx := isH10_congr (isH10_const_mul hx c)
    (Lp.coeFn_smul c x.fst).symm (Lp.coeFn_smul c x.snd).symm

theorem isClosed_H10Space : IsClosed (H10Space U : Set (WithLp 2 (Lp ℝ 2 (volume.restrict U) ×
    Lp Plane 2 (volume.restrict U)))) := by
  refine IsSeqClosed.isClosed fun x y hx hy => ?_
  have h1 : Tendsto (fun n => (x n).fst) atTop (𝓝 y.fst) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).tendsto y |>.comp hy).fst_nhds
  have h2 : Tendsto (fun n => (x n).snd) atTop (𝓝 y.snd) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).tendsto y |>.comp hy).snd_nhds
  exact isH10_of_tendsto (Lp.memLp _) (Lp.memLp _) hx
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h2)

instance : CompleteSpace (H10Space U) := isClosed_H10Space.completeSpace_coe

namespace H10Space

/-- The element `(u, p)` of the Hilbert space. -/
@[expose] noncomputable def mk {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    H10Space U :=
  ⟨WithLp.toLp 2 (h.memLp.toLp u, h.gradMemLp.toLp p), isH10_congr h h.memLp.coeFn_toLp.symm
    h.gradMemLp.coeFn_toLp.symm⟩

/-- The projection to the function. -/
@[expose] noncomputable def fst (U : Set Plane) : H10Space U →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
  (WithLp.fstL 2 ℝ _ _).comp (H10Space U).subtypeL

/-- The projection to the gradient. -/
@[expose] noncomputable def snd (U : Set Plane) :
    H10Space U →L[ℝ] Lp Plane 2 (volume.restrict U) :=
  (WithLp.sndL 2 ℝ _ _).comp (H10Space U).subtypeL

theorem isH10 (x : H10Space U) : IsH10 U (fst U x) (snd U x) := x.2

theorem fst_mk {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    fst U (mk h) = h.memLp.toLp u := rfl

theorem snd_mk {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    snd U (mk h) = h.gradMemLp.toLp p := rfl

theorem norm_sq (x : H10Space U) : ‖x‖ ^ 2 = ‖fst U x‖ ^ 2 + ‖snd U x‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 x.1

end H10Space

end PlanarASD.Resolvent
