module

public import PlanarASD.Statements.Main
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Field.Shells
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import PlanarASD.Proofs.Section3.Shared

/-! The deduction of Theorem A, §3.2, from Propositions 6.1 and 7.1 and the existence of
streams. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace PlanarASD

/-- The power law of Proposition 6.1 gives the exponent of Theorem A. -/
theorem QuasiPower.exists_exponent (h : QuasiPower.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) : ∃ α : ℝ, 0 < α ∧ IsCrossingExponent φ μ γ α := by
  obtain ⟨C, hC, h⟩ := h φ μ hφ hμ γ γ hγ.1 hγ.2
  obtain ⟨α, hα, h⟩ := h γ ⟨le_rfl, le_rfl⟩
  refine ⟨α, hα, C, hC, fun Ω _ P _ ψ hψ n hn => ?_⟩
  rw [hψ.crossing_eq hn]
  exact ⟨ENNReal.ofReal_le_ofReal (h Ω P ψ hψ n hn).1, ENNReal.ofReal_le_ofReal (h Ω P ψ hψ n hn).2⟩

/-- A continuous function on `(0,1)` that is negative on `(0,1/2]` and positive on `[2/3,1)` has a
first zero, §3.2. -/
theorem exists_first_zero {F : ℝ → ℝ} (hF : ContinuousOn F (Ioo 0 1))
    (h1 : ∀ x ∈ Ioo (0 : ℝ) 1, x ≤ 1 / 2 → F x < 0)
    (h2 : ∀ x ∈ Ioo (0 : ℝ) 1, 2 / 3 ≤ x → 0 < F x) :
    ∃ c ∈ Ioo (1 / 2 : ℝ) (2 / 3), F c = 0 ∧ ∀ x ∈ Ioo 0 c, F x < 0 := by
  have hsub : Icc (1 / 2 : ℝ) (2 / 3) ⊆ Ioo 0 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc := hF.mono hsub
  have hlo : F (1 / 2) < 0 := h1 _ (by constructor <;> norm_num) le_rfl
  have hhi : 0 < F (2 / 3) := h2 _ (by constructor <;> norm_num) le_rfl
  have hK : IsCompact (Icc (1 / 2 : ℝ) (2 / 3) ∩ F ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨x₀, hx₀, hFx₀⟩ := intermediate_value_Icc (by norm_num) hc ⟨hlo.le, hhi.le⟩
  obtain ⟨c, ⟨hcI, hcF⟩, hmin⟩ := hK.exists_isLeast ⟨x₀, hx₀, hFx₀⟩
  have hcF : F c = 0 := hcF
  have hc1 : 1 / 2 < c := lt_of_le_of_ne hcI.1 (by rintro rfl; linarith)
  have hc2 : c < 2 / 3 := lt_of_le_of_ne hcI.2 (by rintro rfl; linarith)
  refine ⟨c, ⟨hc1, hc2⟩, hcF, fun x hx => ?_⟩
  rcases le_or_gt x (1 / 2) with hx2 | hx2
  · exact h1 x ⟨hx.1, by linarith [hx.2]⟩ hx2
  by_contra hneg
  push Not at hneg
  have hs : Icc (1 / 2 : ℝ) x ⊆ Icc (1 / 2) (2 / 3) := Icc_subset_Icc le_rfl (by linarith [hx.2])
  obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc hx2.le (hc.mono hs) ⟨hlo.le, hneg⟩
  have := hmin ⟨hs hy, hFy⟩
  linarith [hy.2, hx.2]

/-- **Theorem A**, §3.2. -/
theorem TheoremA.proof_of
    (hS : StreamExists.Stmt)
    (hP : QuasiPower.Stmt) (hC : QuasiCont.Stmt) (hD : DimensionGtOne.Stmt) : TheoremA.Stmt := by
  intro φ μ _ hφ hμ
  refine ⟨fun γ hγ => (hS φ μ hφ hμ γ hγ).1, ?_⟩
  choose! α hα0 hα using fun (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) =>
    QuasiPower.exists_exponent hP hφ hμ hγ
  have hcont : ContinuousOn α (Ioo 0 1) := hC φ μ hφ hμ α hα
  have hlt : ∀ γ ∈ Ioo (0 : ℝ) 1, α γ < 1 - γ := fun γ hγ => hD φ μ hφ hμ γ hγ _ (hα γ hγ)
  have h1 : ∀ γ ∈ Ioo (0 : ℝ) 1, γ ≤ 1 / 2 → excess γ (α γ) < 0 := fun γ hγ h => by
    have := hlt γ hγ
    unfold excess; linarith
  have h2 : ∀ γ ∈ Ioo (0 : ℝ) 1, 2 / 3 ≤ γ → 0 < excess γ (α γ) := fun γ hγ h => by
    have := hα0 γ hγ
    unfold excess; linarith
  refine ⟨α, hcont, fun γ hγ => ⟨hα0 γ hγ, hlt γ hγ, hα γ hγ, h1 γ hγ, h2 γ hγ⟩, ?_⟩
  refine exists_first_zero (F := fun γ => excess γ (α γ)) ?_ h1 h2
  unfold excess
  exact ((continuousOn_const.mul continuousOn_id).add hcont).sub continuousOn_const

end PlanarASD
