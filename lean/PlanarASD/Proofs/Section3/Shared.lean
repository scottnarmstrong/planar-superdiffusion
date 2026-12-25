module

public import PlanarASD.Defs.Cost
public import PlanarASD.Defs.Field
public import PlanarASD.Statements.Crossings.Quasi
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Small lemmas that several sections use with the statements of Section 3 and Proposition 6.1:
`ψ(0) = 0`, the two forms of the crossing event, streams on a product space (proof of Corollary 1.1,
§10.5), the integrability of the cost density (proofs of Lemmas 13.4 and 13.6), and smaller `b₀` in
Proposition 6.1 (ii). -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal Gradient

namespace PlanarASD

/-- `ψ(0) = 0` almost surely: the kernel of `ψ(0)` is zero (§1.1). -/
theorem IsStream.ae_zero {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : Ω → C(Plane, ℝ)} (h : IsStream φ μ γ P ψ) : ∀ᵐ ω ∂P, ψ ω 0 = 0 := by
  obtain ⟨W, hW, hψ⟩ := h
  obtain ⟨g, hg, hev⟩ := hψ.eval 0
  have hg0 : g = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine hg.trans (Eventually.of_forall fun p => ?_)
    simp [streamKernel]
  subst hg0
  have h2 : ∫ ω, W 0 ω * W 0 ω ∂P = 0 := by rw [hW.integral_mul]; simp
  have hL : MemLp (W 0) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval 0).memLp (by simp)
  have hi : Integrable (fun ω => W 0 ω * W 0 ω) P := by simpa [sq] using hL.integrable_sq
  rw [integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) hi] at h2
  filter_upwards [hev, h2] with ω h1 h3
  rw [h1]
  simpa using h3

/-- The event `crossing n` of Theorem A is, up to a null set, the event `𝒜_0(1,3^n;0)` of Section 6,
and so it has the probability `p_n`. -/
theorem IsStream.crossing_eq {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (h : IsStream φ μ γ P ψ) {n : ℕ} (hn : 1 ≤ n) :
    P {ω | ψ ω ∈ crossing n} = ENNReal.ofReal (crossProb P ψ n 0) := by
  rw [crossProb, ite_eq_right (by omega), ofReal_measureReal]
  refine measure_congr ?_
  filter_upwards [h.ae_zero] with ω hω
  refine propext ?_
  simp [crossing, crossingAt, hω]

/-- A stream is a stream on every larger space `Ω × X`. -/
theorem IsStream.prod {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ} {Ω X : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (h : IsStream φ μ γ P ψ) (ρ : Measure X) [IsProbabilityMeasure ρ] :
    IsStream φ μ γ (P.prod ρ) fun p => ψ p.1 := by
  obtain ⟨W, hW, hψ⟩ := h
  have hf : MeasurePreserving (Prod.fst : Ω × X → Ω) (P.prod ρ) P := measurePreserving_fst
  refine ⟨fun g p => W g p.1, ⟨fun g => (hW.measurable g).comp measurable_fst, ⟨fun I => ⟨?_, ?_⟩⟩,
    fun g => ?_, fun g g' => ?_⟩, ⟨hψ.measurable.comp measurable_fst, fun x => ?_⟩⟩
  · exact Measurable.aemeasurable (measurable_pi_iff.2 fun g =>
      (hW.measurable g).comp measurable_fst)
  · have h1 := (hW.isGaussianProcess.hasGaussianLaw I).isGaussian_map
    have hm : Measurable fun ω => I.restrict fun g => W g ω :=
      measurable_pi_iff.2 fun g => hW.measurable g
    have e : (P.prod ρ).map (fun p : Ω × X => I.restrict fun g => W g p.1) =
        P.map fun ω => I.restrict fun g => W g ω := by
      have h2 := Measure.map_map (μ := P.prod ρ) hm measurable_fst
      rw [hf.map_eq] at h2
      exact h2.symm
    rw [e]
    exact h1
  · rw [integral_fun_fst (fun ω => W g ω), hW.integral_eq_zero, smul_zero]
  · rw [integral_fun_fst (fun ω => W g ω * W g' ω), hW.integral_mul]
    simp
  · obtain ⟨g, hg, he⟩ := hψ.eval x
    exact ⟨g, hg, hf.quasiMeasurePreserving.ae he⟩

end PlanarASD
