module

public import PlanarASD.Statements.Section3.Barrier
public import PlanarASD.Proofs.Closing.Close3
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.ContinuousMap.Compact

/-! `RingPositive.Stmt`, §3.1: the ring event has positive probability, by the support theorem
(Lemma 4.3(ii)); the bound does not depend on the stream, because the law of the stream does not. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

namespace Trial

/-- A smooth function with compact support which vanishes at the origin and on the inner circle of
the ring and equals `4` on the outer one. -/
private theorem exists_ring_profile : ∃ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    HasCompactSupport F ∧ F 0 = 0 ∧ (∀ x, ‖x‖ = 3 / 4 → F x = 0) ∧
    ∀ x, ‖x‖ = 5 / 4 → F x = 4 := by
  let b₁ : ContDiffBump (0 : Plane) := ⟨5 / 4, 2, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (0 : Plane) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  have h1 : ∀ x : Plane, ‖x‖ ≤ 5 / 4 → b₁ x = 1 := fun x hx =>
    b₁.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
  have h2 : ∀ x : Plane, ‖x‖ ≤ 3 / 4 → b₂ x = 1 := fun x hx =>
    b₂.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
  refine ⟨fun x => 4 * (b₁ x - b₂ x), ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact contDiff_const.mul (b₁.contDiff.sub b₂.contDiff)
  · exact (b₁.hasCompactSupport.sub b₂.hasCompactSupport).mul_left
  · simp only [h1 0 (by rw [norm_zero]; norm_num), h2 0 (by rw [norm_zero]; norm_num), sub_self,
      mul_zero]
  · simp only [h1 x (by rw [hx]; norm_num), h2 x hx.le, sub_self, mul_zero]
  · have h3 : b₂ x = 0 := b₂.zero_of_le_dist (by
      show (1 : ℝ) ≤ dist x 0
      rw [dist_zero_right, hx]; norm_num)
    simp only [h1 x hx.le, h3]
    norm_num

end Trial

open Trial

/-- The ring event has positive probability, §3.1. -/
theorem RingPositive.proof : RingPositive.Stmt := by
  intro φ μ _ hφ hμ γ hγ
  obtain ⟨F, hF, hFc, hF0, hF1, hF2⟩ := exists_ring_profile
  set E : Set C(Plane, ℝ) := {f | ∀ x ∈ Metric.closedBall (0 : Plane) 2,
    |f x - F x + F 0| < 1 / 2} with hE
  have hEsub : E ⊆ ringEvent := by
    intro f hf x y hx hy
    have h1 := abs_lt.mp (hf x (mem_closedBall_zero_iff.mpr (by rw [hx]; norm_num)))
    have h2 := abs_lt.mp (hf y (mem_closedBall_zero_iff.mpr (by rw [hy]; norm_num)))
    rw [hF0, hF2 x hx] at h1
    rw [hF0, hF1 y hy] at h2
    linarith [h1.1, h2.2]
  have hEo : IsOpen E := by
    set K := Metric.closedBall (0 : Plane) 2 with hK
    have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    set Fr : C(K, ℝ) := ⟨fun x => F x, hF.continuous.comp continuous_subtype_val⟩ with hFr
    have e : E = (fun f : C(Plane, ℝ) => f.restrict K) ⁻¹' Metric.ball Fr (1 / 2) := by
      ext f
      rw [mem_preimage, Metric.mem_ball, ContinuousMap.dist_lt_iff (by norm_num)]
      simp only [hE, mem_ofPred_eq, hF0, add_zero, Subtype.forall, ContinuousMap.restrict_apply,
        Real.dist_eq, hFr, ContinuousMap.coe_mk, hK]
    rw [e]
    exact Metric.isOpen_ball.preimage (ContinuousMap.continuous_restrict K)
  obtain ⟨⟨Ω₀, _, P₀, ψ₀, _, hψ₀⟩, hlaw⟩ := StreamExists.proof φ μ hφ hμ γ hγ
  have hpos : 0 < P₀ {ω | ψ₀ ω ∈ E} :=
    StreamSupport.proof φ μ hφ hμ γ hγ Ω₀ P₀ ψ₀ hψ₀ F hF hFc 2 (1 / 2) (by norm_num)
  refine ⟨(P₀ {ω | ψ₀ ω ∈ E}).toReal, ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _),
    fun Ω _ P _ ψ hψ => ?_⟩
  have hm : ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (ψ' : Ω' → C(Plane, ℝ)),
      IsStream φ μ γ P' ψ' → Measurable ψ' := by
    intro Ω' _ P' ψ' h
    obtain ⟨W, -, hW⟩ := h
    exact hW.measurable
  have e : P {ω | ψ ω ∈ E} = P₀ {ω | ψ₀ ω ∈ E} := by
    have h1 := Measure.map_apply (μ := P) (hm Ω P ψ hψ) hEo.measurableSet
    have h2 := Measure.map_apply (μ := P₀) (hm Ω₀ P₀ ψ₀ hψ₀) hEo.measurableSet
    rw [hlaw Ω Ω₀ P P₀ ψ ψ₀ hψ hψ₀] at h1
    exact h1.symm.trans h2
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ← e]
  exact measure_mono fun ω hω => hEsub hω

end PlanarASD
