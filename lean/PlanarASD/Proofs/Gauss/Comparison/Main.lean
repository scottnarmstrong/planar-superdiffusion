module

public import PlanarASD.Statements.Background.Gauss.Noise
import PlanarASD.Proofs.Gauss.Comparison.Approximation
import PlanarASD.Proofs.Gauss.Comparison.Cylinder
import PlanarASD.Proofs.Gauss.Isonormal.Basic

/-! # Comparison with a product law

Proof of `Comparison.Stmt` (Lemma 6.6). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace PlanarASD

/-- Lemma 6.6. -/
theorem Comparison.proof : Comparison.Stmt := by
  intro k C₀ ξ hξ
  obtain ⟨c, C, hc, -, main⟩ := Comparison.exists_cylinder_comparison k C₀ ξ hξ
  refine ⟨c, C, hc, ?_⟩
  intro H _ _ _ _ Ω _ P _ W hW G g A hcl hG hbot _ hA hAc hHS E hE hE0 hdens T hT D p q
  have hpath := hW.path_measurable
  have hle : ∀ a, pathSigma (G a 0) ≤ MeasurableSpace.pi := fun a =>
    iSup₂_le fun g _ => (measurable_pi_apply g).comap_le
  let E' : Fin k → Set Ω := fun a => {ω | (fun h => W h ω) ∈ E a}
  have hE' : ∀ a, MeasurableSet (E' a) := fun a => hpath (hle a _ (hE a))
  -- all events are given by the values `W h`, `h ∈ G a 0`
  let R : (Fin k → H → ℝ) → (Σ a, G a 0) → ℝ := fun w d => w d.1 d.2
  have hR : (⨆ a, (pathSigma (G a 0)).comap fun w : Fin k → H → ℝ => w a) ≤
      MeasurableSpace.comap R MeasurableSpace.pi := by
    refine iSup_le fun a => ?_
    simp only [pathSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun g hg => ?_
    have : (fun w : H → ℝ => w g) ∘ (fun w : Fin k → H → ℝ => w a) =
        (fun v : (Σ a, G a 0) → ℝ => v ⟨a, g, hg⟩) ∘ R := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  have hBm : MeasurableSet[⨆ a, (pathSigma (G a 0)).comap fun w : Fin k → H → ℝ => w a]
      ({w | ∀ a, w a ∈ E a} ∩ T) := by
    refine MeasurableSet.inter ?_ hT
    rw [show {w : Fin k → H → ℝ | ∀ a, w a ∈ E a} = ⋂ a, (fun w => w a) ⁻¹' E a by
      ext w; simp]
    refine MeasurableSet.iInter fun a => ?_
    exact le_iSup (fun a => (pathSigma (G a 0)).comap fun w : Fin k → H → ℝ => w a) a _
      ⟨E a, hE a, rfl⟩
  obtain ⟨B, hB, hBeq⟩ := hR _ hBm
  let π := Measure.pi fun _ : Fin k => P
  let r₁ : Ω → (Σ a, G a 0) → ℝ := fun ω d => W d.2 ω
  let r₂ : (Fin k → Ω) → (Σ a, G a 0) → ℝ := fun ω d => W d.2 (ω d.1)
  have hr₁ : Measurable r₁ := measurable_pi_iff.2 fun d => hW.measurable _
  have hr₂ : Measurable r₂ :=
    measurable_pi_iff.2 fun d => (hW.measurable _).comp (measurable_pi_apply _)
  have hEm : MeasurableSet (Set.univ.pi E') := MeasurableSet.univ_pi hE'
  have mem : ∀ w, R w ∈ B ↔ (∀ a, w a ∈ E a) ∧ w ∈ T := fun w =>
    Set.ext_iff.1 hBeq w
  have hsub : r₂ ⁻¹' B ⊆ Set.univ.pi E' := fun ω hω a _ =>
    ((mem fun a h => W h (ω a)).1 hω).1 a
  have hval : ∀ F : Set (Fin k → Ω), ∀ U, MeasurableSet U →
      (π.restrict F).map r₂ U = π (r₂ ⁻¹' U ∩ F) := fun F U hU => by
    rw [Measure.map_apply hr₂ hU, Measure.restrict_apply (hr₂ hU)]
  have hD : D ≠ ∞ := ENNReal.prod_ne_top fun a _ => measure_ne_top _ _
  have key := Comparison.bounds_of_cylinders (P.map r₁) ((π.restrict (Set.univ.pi E')).map r₂)
    ((π.restrict (Set.univ.pi E')ᶜ).map r₂) (M := ENNReal.ofReal C * D) (M' := ENNReal.ofReal C)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) ENNReal.ofReal_ne_top
    (fun U hU => by
      have hUm := MeasurableSet.of_mem_measurableCylinders hU
      rw [hval _ _ hUm, hval _ _ hUm, Measure.map_apply hr₁ hUm]
      exact main H Ω P W hW G g A hcl hG hbot hA hAc hHS E' hE' hE0 hdens U hU)
    hB (by
      rw [hval _ _ hB, Set.disjoint_iff_inter_eq_empty.1
        (Set.disjoint_compl_right_iff_subset.2 hsub), measure_empty])
  rw [hval _ _ hB, Set.inter_eq_left.2 hsub, Measure.map_apply hr₁ hB] at key
  have hp : P (r₁ ⁻¹' B) = p := congrArg P (Set.ext fun ω => mem fun _ h => W h ω)
  have hq : π (r₂ ⁻¹' B) = q := congrArg π (Set.ext fun ω => mem fun a h => W h (ω a))
  rw [hp, hq] at key
  refine ⟨key.1.trans (le_of_eq ?_), key.2.trans (le_of_eq ?_)⟩ <;> ring

end PlanarASD
