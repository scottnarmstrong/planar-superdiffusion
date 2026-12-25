module

public import PlanarASD.Statements.Background.Process.TransitionKernels
public import PlanarASD.Proofs.Process.Whole.SquareKernel
import PlanarASD.Proofs.Process.Whole.Exhaustion
import PlanarASD.Proofs.Process.Whole.Moments

/-! # The transition kernels in the plane

Proof of `TransitionKernelsExist.Stmt` (§12.1,
proof of Lemma 12.3), from the facts on the evolution in squares and the decay at the centre. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PlanarASD

open Whole

/-- The limit over large squares, from the statements on squares. -/
theorem Whole.transitionKernels_of_facts (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt) :
    TransitionKernelsExist.Stmt := by
  intro ν ψ hν hψ
  have hψc : Continuous ψ := by
    obtain ⟨M, β, -, -, h⟩ := hψ
    exact h.1
  obtain ⟨K, T, h⟩ := exists_exhaustion H hν hψc
  refine ⟨fun t : ℝ≥0 => T t, h.isSquareLimit H hν hψc,
    fun t => ⟨fun x => ⟨h.mass_one H hE hν hψ t.2 x⟩⟩, h.zero,
    fun s t => h.add H hν hψc s.2 t.2, fun t f => ?_, fun x N => h.fourth H hE hν hψ x N⟩
  rcases eq_or_ne t 0 with rfl | ht
  · refine f.continuous.congr fun x => ?_
    simp only [NNReal.coe_zero, h.zero, Kernel.id_apply]
    exact (integral_dirac f x).symm
  · have hb : BM f := ⟨f.continuous.measurable, ‖f‖, f.norm_coe_le_norm⟩
    refine continuousOn_univ.1 ?_
    exact continuousOn_slice (u := fun t x => ∫ y, f y ∂(T t x)) (h.feller H hE hν hψ hb)
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))

end PlanarASD
