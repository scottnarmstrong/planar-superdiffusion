module

public import PlanarASD.Statements.Background.Gauss.Noise
public import PlanarASD.Statements.Field.Products
public import PlanarASD.Statements.Field.Stream
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Field.AssemblyEvents
import PlanarASD.Proofs.Gauss.Isonormal.Basic

/-! # The comparison lemma for regions of the field

Proof of `FieldComparison.Stmt` (Lemma 6.6 with §6.4) from `Comparison` for noise paths. The
spaces are `𝒢_z(K)`. The hypothesis on the densities follows from the hypothesis on the events `E'`,
since the noise of a layer is independent of the noise of the next space. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

/-- Events of orthogonal spaces are independent. -/
theorem IsIsonormal.measure_inter_of_orthogonal {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω} {W : H → Ω → ℝ}
    (hW : IsIsonormal W P) {G G' : Submodule ℝ H} (hG : ∀ g ∈ G, ∀ h ∈ G', ⟪g, h⟫ = 0)
    {S S' : Set (H → ℝ)} (hS : MeasurableSet[pathSigma G] S)
    (hS' : MeasurableSet[pathSigma G'] S') :
    P {ω | (fun h => W h ω) ∈ S ∩ S'} =
      P {ω | (fun h => W h ω) ∈ S} * P {ω | (fun h => W h ω) ∈ S'} := by
  have hle : ∀ G : Submodule ℝ H,
      pathSigma G ≤ MeasurableSpace.comap (fun (w : H → ℝ) (g : G) => w g) MeasurableSpace.pi := by
    intro G
    refine iSup₂_le fun g hg => ?_
    rw [show (fun w : H → ℝ => w g) =
      (fun v : G → ℝ => v ⟨g, hg⟩) ∘ fun (w : H → ℝ) (g : G) => w g from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨g, hg⟩ : G)).comap_le
  obtain ⟨A, hA, rfl⟩ := hle G _ hS
  obtain ⟨A', hA', rfl⟩ := hle G' _ hS'
  exact (hW.indepFun_of_orthogonal (S := (G : Set H)) (T := (G' : Set H))
    hG).measure_inter_preimage_eq_mul A A' hA hA'

theorem incSpace_empty (μ : Measure ℝ) (γ : ℝ) (φ : Plane → ℝ) (z : Plane) :
    incSpace μ γ φ z ∅ = ⊥ := by
  simp [incSpace]

/-- Lemma 6.6 for the field, §6.4. -/
theorem FieldComparison.proof_of (hC : Comparison.Stmt) (hI : IncrementEvents.Stmt) :
    FieldComparison.Stmt := by
  intro k C₀ ξ hξ
  obtain ⟨c, C, hc, hmain⟩ := hC k C₀ ξ hξ
  refine ⟨c, max C 1, hc, by positivity, ?_⟩
  intro φ μ _ γ Ω _ P _ ψ hψ z K g A hK hK0 hg hA hAc hcov E hE hEdep hEpos hdens T hT hTdep
  obtain ⟨W, hW, hψ⟩ := hψ
  have := noiseSpace_secondCountable μ
  have ev := fun a (i : ℕ) => (hI φ μ γ Ω P W ψ hW (.inl hψ) (z a) (K a i)).1
  choose E' hE' hEE' using fun a => ev a 0 (E a) (hE a) (hEdep a)
  have hPE : ∀ a, P {ω | (fun h => W h ω) ∈ E' a} = P {ω | ψ ω ∈ E a} :=
    fun a => measure_setOf_congr (hEE' a)
  -- the event `T`
  choose D hDc hDK hD using fun a => TopologicalSpace.exists_countable_dense_subset (K a 0)
  choose y hy hyW using fun a => exists_increment_coordinates hW hψ (z a) (hDc a) (hDK a)
  obtain ⟨T', hT', hTT'⟩ := exists_pathFunction (z := z) (K := fun a => K a 0) (F := (· ∈ T))
    hT.mem (fun f f' h => propext (hTdep f f' h)) hDc hD
    (fun a => incSpace μ γ φ (z a) (K a 0)) y hy
  let m : MeasurableSpace (Fin k → NoiseSpace μ → ℝ) :=
    ⨆ a, (pathSigma (incSpace μ γ φ (z a) (K a 0))).comap fun w => w a
  have h := hmain (NoiseSpace μ) Ω P W hW (fun a i => incSpace μ γ φ (z a) (K a i)) g A
    (fun a i => Submodule.isClosed_topologicalClosure _)
    (fun a i j hij => incSpace_mono (hK a hij))
    (fun a => (hK0 a).imp fun i hi => by rw [hi, incSpace_empty]) hg hA hAc
    (fun a a' ha i j m n e e' he he' h1 h2 => hcov a a' ha i j m n e e' he he'
      (fun l => (h1 l).1) fun l => (h2 l).1)
    E' hE' (fun a => by rw [hPE]; exact hEpos a) ?_ {w | T' w} (measurableSet_setOfPred.2 hT')
  · have hp : P {ω | (∀ a, (fun h => W h ω) ∈ E' a) ∧ (fun (_ : Fin k) h => W h ω) ∈ {w | T' w}} =
        P {ω | (∀ a, ψ ω ∈ E a) ∧ (fun _ => ψ ω) ∈ T} := by
      refine measure_setOf_congr ?_
      filter_upwards [ae_all_iff.2 hEE', ae_all_iff.2 hyW] with ω h1 h2
      exact and_congr (forall_congr' h1)
        (iff_of_eq (hTT' (fun _ h => W h ω) (fun _ => ψ ω) fun a x => h2 a x))
    have hq : (Measure.pi fun _ : Fin k => P) {ω | (∀ a, (fun h => W h (ω a)) ∈ E' a) ∧
          (fun a h => W h (ω a)) ∈ {w | T' w}} =
        (Measure.pi fun _ : Fin k => P)
          {ω | (∀ a, ψ (ω a) ∈ E a) ∧ (fun a => ψ (ω a)) ∈ T} := by
      refine measure_setOf_congr ?_
      have q := fun a => Measure.quasiMeasurePreserving_eval (fun _ : Fin k => P) a
      filter_upwards [ae_all_iff.2 fun a => (q a).ae (hEE' a),
        ae_all_iff.2 fun a => (q a).ae (hyW a)] with ω h1 h2
      exact and_congr (forall_congr' h1)
        (iff_of_eq (hTT' (fun a h => W h (ω a)) (fun a => ψ (ω a)) fun a x => h2 a x))
    simp only [hPE] at h
    rw [hp, hq] at h
    have hCC : ENNReal.ofReal C ≤ ENNReal.ofReal (max C 1) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩
  · intro a i S hS
    rcases (K a i).eq_empty_or_nonempty with h0 | h0
    · -- the layer is zero
      rw [hW.measure_inter_of_orthogonal (G' := incSpace μ γ φ (z a) (K a 0)) ?_ hS (hE' a)]
      · have : 1 ≤ ENNReal.ofReal (Real.exp (A * (1 + i))) :=
          ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
        calc _ = 1 * P {ω | (fun h => W h ω) ∈ S} * P {ω | (fun h => W h ω) ∈ E' a} := by
              rw [one_mul]
          _ ≤ _ := by gcongr
      · rintro g ⟨hg, -⟩ h -
        have hg0 : g ∈ (⊥ : Submodule ℝ (NoiseSpace μ)) := by
          rwa [h0, incSpace_empty] at hg
        rw [(Submodule.mem_bot ℝ).1 hg0, inner_zero_left]
    · obtain ⟨F, hF, hFdep, hEF, hFP⟩ := hdens a i h0
      obtain ⟨F', hF', hFF'⟩ := ev a (i + 1) F hF hFdep
      have h1 : P {ω | (fun h => W h ω) ∈ S ∩ E' a} ≤ P {ω | (fun h => W h ω) ∈ S ∩ F'} := by
        refine measure_mono_ae ?_
        filter_upwards [hEE' a, hFF'] with ω e1 e2 hω
        exact ⟨hω.1, e2.2 (hEF (e1.1 hω.2))⟩
      refine h1.trans ?_
      rw [hW.measure_inter_of_orthogonal (G' := incSpace μ γ φ (z a) (K a (i + 1))) ?_ hS hF',
        measure_setOf_congr hFF', hPE]
      swap
      · rintro g ⟨-, hg⟩ h hh
        exact Submodule.inner_left_of_mem_orthogonal hh hg
      calc _ ≤ P {ω | (fun h => W h ω) ∈ S} *
            (ENNReal.ofReal (Real.exp (A * (1 + i))) * P {ω | ψ ω ∈ E a}) := by gcongr
        _ = _ := by ring

end PlanarASD
