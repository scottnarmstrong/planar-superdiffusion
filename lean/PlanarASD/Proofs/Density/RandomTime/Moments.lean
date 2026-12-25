module

public import PlanarASD.Statements.Density.LargeSquares
public import PlanarASD.Statements.Density.RandomTime
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Density.AssemblyExit
import PlanarASD.Proofs.Density.StreamTools
import PlanarASD.Proofs.Inverse.AssemblyLaw

/-! # The hypothesis of Proposition 12.6 for a bounded coefficient

Proof of `BoundedMoments.Stmt`, §12.3, and `ExitOne.Stmt`,
from Proposition 12.6. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- The coefficient `c(ν)` depends on the law of the stream only. -/
private theorem meanInv_eq {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ} {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {ψ : Ω → C(Plane, ℝ)} {ψ' : Ω' → C(Plane, ℝ)} (h : IsStream φ μ γ P ψ)
    (h' : IsStream φ μ γ P' ψ') (hl : P.map ψ = P'.map ψ') {ν : ℝ} (hν : 0 < ν) :
    meanInv P (fun ω => ψ ω) ν = meanInv P' (fun ω => ψ' ω) ν := by
  have hm : Measurable fun f : C(Plane, ℝ) => (coarseInv (openSquare 0 1) ν f).trace :=
    ((InverseContinuous.proof 0 1 ν one_pos hν).matrix_trace).measurable
  have h1 := integral_map h.measurable.aemeasurable (hm.aestronglyMeasurable (μ := P.map ψ))
  have h2 := integral_map h'.measurable.aemeasurable (hm.aestronglyMeasurable (μ := P'.map ψ'))
  rw [hl] at h1
  unfold meanInv
  rw [← h1, ← h2]

theorem BoundedMoments.proof : BoundedMoments.Stmt := by
  intro φ μ _ hφ hμ γ hγ hb
  obtain ⟨⟨Ω₀, _, P₀, ψ₀, _, h₀⟩, hlaw⟩ := StreamExists.proof φ μ hφ hμ γ hγ
  obtain ⟨M, hM⟩ := hb Ω₀ P₀ ψ₀ h₀
  have hMom := Moments.proof φ μ hφ hμ γ hγ
  choose! C hC hCm using hMom
  refine ⟨fun q => C q * max M 0 + 1, fun Ω _ P _ ψ hψ ν hν q hq z l hl hl1 => ?_⟩
  have hl0 : 0 < l := by
    obtain ⟨n, rfl⟩ := hl
    positivity
  have hlγ : 0 < l ^ (-γ) := Real.rpow_pos_of_pos hl0 _
  have hCq := hC q hq
  rcases le_or_gt (ν * l ^ (-γ)) 1 with h | h
  · refine ((hCm q hq Ω P ψ hψ).2 ν hν.1 z l hl hl1).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : meanInv P (fun ω => ψ ω) (ν * l ^ (-γ)) ≤ max M 0 := by
      rw [meanInv_eq hψ h₀ (hlaw _ _ _ _ _ _ hψ h₀) (mul_pos hν.1 hlγ)]
      exact (hM _ ⟨mul_pos hν.1 hlγ, h⟩).trans (le_max_left _ _)
    calc C q * l ^ (-γ) * meanInv P (fun ω => ψ ω) (ν * l ^ (-γ))
        ≤ C q * l ^ (-γ) * max M 0 := by gcongr
      _ ≤ _ := by nlinarith
  · have h1 : ν⁻¹ ≤ l ^ (-γ) := by
      rw [inv_le_iff_one_le_mul₀ hν.1, mul_comm]
      exact h.le
    have hbd : ∀ ω, ‖coarseNorm (openSquare z l) ν (ψ ω)‖ ≤ l ^ (-γ) := fun ω => by
      have h2 := CoarseNormBounds.proof z l ν hl0 hν.1 (ψ ω) (ψ ω).continuous.continuousOn
      rw [Real.norm_of_nonneg h2.1.le]
      exact h2.2.1.trans h1
    have hm : AEStronglyMeasurable (fun ω => coarseNorm (openSquare z l) ν (ψ ω)) P :=
      ((InverseAsm.continuous_coarseNorm InverseContinuous.proof z hl0 hν.1).measurable.comp
        hψ.measurable).aestronglyMeasurable
    refine (eLpNorm_le_of_ae_bound hm (Filter.Eventually.of_forall hbd)).trans ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ C q * max M 0 := by positivity
    nlinarith

end PlanarASD
