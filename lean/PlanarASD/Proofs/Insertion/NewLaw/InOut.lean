module

public import PlanarASD.Statements.Insertion.Disk
public import PlanarASD.Statements.Insertion.Sites
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PlanarASD.Proofs.Closing.Close10
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Field.AssemblyFields
import PlanarASD.Proofs.Insertion.AssemblyRare
import PlanarASD.Proofs.Insertion.AssemblyRareTools
import PlanarASD.Proofs.Insertion.NewLaw.Events
import PlanarASD.Proofs.Insertion.NewLaw.Geometry
import PlanarASD.Proofs.Insertion.NewLaw.Law
import PlanarASD.Proofs.Insertion.NewLaw.OneSite
import PlanarASD.Proofs.Insertion.NewLaw.Paths
import PlanarASD.Proofs.Insertion.Shores.Scales

/-! # From ready sites to accessible squares

Proof of `InOut.Stmt`, (10.14), proof of Lemma 10.8. The conditional probability of `𝒪_i` for the
new stream, given the old noise, is the inner integral of Fubini's theorem. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

open NewLaw

/-- Markov's inequality for the conditional probability; the set `I` need not be measurable. -/
private theorem mul_le_of_fubini {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {O : Set (Ω × Ω)} (hO : MeasurableSet O) {c : ℝ≥0∞} {I : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ I → c ≤ P {ω' | (ω, ω') ∈ O}) : c * P I ≤ (P.prod P) O := by
  rw [Measure.prod_apply hO]
  refine le_trans ?_ (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hO) c)
  refine mul_le_mul_right (measure_mono_ae ?_) c
  filter_upwards [h] with ω hω hI
  exact hω hI

/-- Independent fields with a bounded probability of success, proof of Lemma 10.8. -/
private theorem pow_le_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y : Fin k → Ω → C(Plane, ℝ)} (hY : iIndepFun Y P) {H : Fin k → Set C(Plane, ℝ)}
    (hH : ∀ j, MeasurableSet (H j)) {c : ℝ≥0∞} (h : ∀ j, c ≤ P {ω | Y j ω ∈ H j}) :
    c ^ k ≤ P {ω | ∀ j, Y j ω ∈ H j} := by
  have h1 := hY.measure_inter_preimage_eq_mul Finset.univ (sets := H) fun j _ => hH j
  have e : {ω | ∀ j, Y j ω ∈ H j} = ⋂ j ∈ Finset.univ, Y j ⁻¹' H j := by
    ext ω
    simp
  rw [e, h1]
  calc c ^ k = ∏ _j : Fin k, c := by simp
    _ ≤ _ := Finset.prod_le_prod fun j _ => h j

/-- Step `u.in.out`, (10.14), proof of Lemma 10.8. -/
theorem InOut.proof_of (hOne : OneDisk.Stmt) : InOut.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα c₁ hc₁ d hd
  obtain ⟨c₂, κ₂, r₁, M₃, hc₂, hκ₂, hr₁, hdisk⟩ := hOne φ μ hφ hμ γ hγ α hα c₁ hc₁ d hd
  refine ⟨c₂, hc₂, fun D hD ω hω => ?_⟩
  have hα1 : α < 1 - γ := DimensionGtOne.proof φ μ hφ hμ γ hγ α hα
  have hα0 : 0 ≤ α := by
    obtain ⟨⟨Ω, _, P, ψ, _, hψ⟩, -⟩ := StreamExists.proof φ μ hφ hμ γ hγ
    exact hα.nonneg hψ
  obtain ⟨a₁, ha₁, hnew⟩ := NewPaths.proof φ μ hφ hμ γ hγ α c₁ hα0 hα1 hc₁.1 d hd D hD ω hω κ₂ M₃
    hκ₂
  obtain ⟨a₀, ha₀, hsc⟩ := ScalesOrder.proof γ hγ ω hω c₁ (2 + 27 / r₁) hc₁.1 (by positivity)
  refine ⟨min a₁ a₀, lt_min ha₁ ha₀.1, ?_⟩
  intro Ω _ P _ W ψ Y hM a hat haa Λ b k i L w m hsites hsep
  have ha : 0 < a := by obtain ⟨e, rfl⟩ := hat; positivity
  have hL0 : 0 < L := by
    obtain ⟨e, he⟩ := (siteScale_spec (ω := ω) ha).1
    change 0 < siteScale ω a
    rw [he]
    positivity
  obtain ⟨-, hL1, hR⟩ := hsc a ⟨ha, haa.trans (min_le_right _ _)⟩
  have hRj : ∀ j, 0 < (i j).2.2 ∧ 2 * (i j).2.2 ≤ L ∧ 27 * a / (i j).2.2 ≤ r₁ := by
    intro j
    obtain ⟨h1, h2, -⟩ := hR _ (hsites j).2.2
    have hK : 0 < 27 / r₁ := by positivity
    have hR0 : 0 < (i j).2.2 := lt_of_lt_of_le (by positivity) h1
    change _ ≤ L at h2
    refine ⟨hR0, by nlinarith, ?_⟩
    rw [div_le_iff₀ hR0]
    have h3 : 27 / r₁ * a ≤ (i j).2.2 := by nlinarith
    calc 27 * a = r₁ * (27 / r₁ * a) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hr₁.le
  have hR1 : ∀ j, (i j).2.2 ≤ 1 := fun j => by
    have h1 := (hRj j).2.1
    have h2 : L < 1 := hL1
    linarith [(hRj j).1]
  let S : Fin k → Set NoisePoint := fun j => replacedNoise d.lam d.ρ₀ (i j).2.1 (i j).2.2
  let U : Fin k → Ω → C(Plane, ℝ) := fun j => Y (i j).2.1 (i j).2.2
  have hU : ∀ j, IsFieldOf (partKernel (S j) (shellKernel γ φ)) W P (U j) := fun j =>
    hM.part _ _
  have hSd : Pairwise fun j l => Disjoint (S j) (S l) := fun j l hjl =>
    replacedNoise_disjoint hd.rho.1 (hRj j).1 (hRj l).1 ((hsep hjl).mono
      (closedBall_subset_square (hsites j).2.1.1 (by linarith [(hRj j).2.1]))
      (closedBall_subset_square (hsites l).2.1.1 (by linarith [(hRj l).2.1])))
  have hSs : ∀ j, MeasurableSet (S j) ∧ S j ⊆ shells (Iic 0) := fun j =>
    ⟨measurableSet_replacedNoise _ _ _ _, replacedNoise_subset (by
      nlinarith [hd.lam_le, hR1 j, (hRj j).1])⟩
  have hind : iIndepFun U P := IndependentParts.proof μ Ω P W hM.isonormal (Fin k) S
    (fun _ => shellKernel γ φ) U hSd hU
  have hzero : ∀ᵐ ω' ∂P, ∀ j x, (2 - d.ρ₀ / 8) * (i j).2.2 ≤ dist x (i j).2.1 → U j ω' x = 0 :=
    ae_all_iff.2 fun j => part_eq_zero hφ hμ hγ hd hM.isonormal (hRj j).1 (hR1 j) (hU j)
  -- the new stream
  let N : Ω × Ω → C(Plane, ℝ) := fun x => ψ x.1 + ∑ j, (U j x.2 - U j x.1)
  have hN : Measurable N := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    simp only [N, ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.sub_apply]
    have h1 := ContinuousMap.measurable_iff_eval.1 hM.stream.measurable x
    have h2 := fun j => ContinuousMap.measurable_iff_eval.1 (hU j).measurable x
    exact (h1.comp measurable_fst).add (Finset.measurable_fun_sum _ fun j _ =>
      ((h2 j).comp measurable_snd).sub ((h2 j).comp measurable_fst))
  set O : Set C(Plane, ℝ) := {f | ShowsSites D w a L m b i f} with hOdef
  have hO : MeasurableSet O := measurableSet_showsSites D w a L m b i
  have hlaw : (P.prod P) (N ⁻¹' O) = P {ω' | ShowsSites D w a L m b i (ψ ω')} := by
    have h := NewLaw.proof φ μ γ Ω P W ψ hM.isonormal hM.stream k S U hSs hSd hU
    rw [← Measure.map_apply hN hO, h, Measure.map_apply hM.stream.measurable hO]
    rfl
  rw [← hlaw]
  refine mul_le_of_fubini (hN hO) ?_
  filter_upwards [hzero] with ω₁ hω₁ hI
  obtain ⟨hfew, hready⟩ := hI
  choose q q' hq using fun j => (hready j).access
  let g : Fin k → C(Plane, ℝ) := fun j =>
    zoom γ (i j).2.1 (i j).2.2 (ψ ω₁ - .const _ b) - zoom γ (i j).2.1 (i j).2.2 (U j ω₁)
  let H : Fin k → Set C(Plane, ℝ) := fun j => {Y' | HasInsertion κ₂ M₃ c₁ γ α (27 * a / (i j).2.2)
    (q j) (q' j) (g j + zoom γ (i j).2.1 (i j).2.2 Y')}
  have hH : ∀ j, MeasurableSet (H j) := fun j =>
    (continuous_const.add (continuous_zoom γ (i j).2.1 (i j).2.2)).measurable
      (measurableSet_hasInsertion κ₂ M₃ c₁ γ α (27 * a / (i j).2.2) (q j) (q' j))
  have hprob : ∀ j, ENNReal.ofReal c₂ ≤ P {ω' | U j ω' ∈ H j} := by
    intro j
    obtain ⟨h1, h2, h3, h4, h5⟩ := local_hyps hγ hd (hRj j).1 (hready j) (hq j)
    have hRt : IsTriadic (i j).2.2 := (hsites j).2.2.1
    refine hdisk Ω P W ψ Y hM (i j).2.1 (i j).2.2 hRt (hR1 j) (q j) (hq j).mem.1 (q' j)
      (hq j).mem.2 h1 (g j) h2 h3 h4 h5 _ ?_ (hRj j).2.2
    obtain ⟨n, hn⟩ := hRt
    obtain ⟨e, he⟩ := hat
    refine ⟨3 + e - n, ?_⟩
    rw [hn, he, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num)]
    norm_num
  refine (pow_le_measure hind hH hprob).trans (measure_mono_ae ?_)
  filter_upwards [hzero] with ω₂ hω₂ hins
  exact hnew a hat (haa.trans (min_le_left _ _)) Λ b k i q q' (ψ ω₁) (fun j => U j ω₁)
    (fun j => U j ω₂) hsites hsep (fun j => ⟨hready j, hq j⟩)
    (fun j x hx => ⟨hω₁ j x hx, hω₂ j x hx⟩) hins hfew

end PlanarASD
