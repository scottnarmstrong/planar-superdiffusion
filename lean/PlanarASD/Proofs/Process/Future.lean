module

public import PlanarASD.Proofs.Process.PathSpace
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import MarkovProcess.Path.MeasureIdentification
import MarkovProcess.FiniteTime.MeasureFiniteRestrictionIdentification
import MarkovProcess.Path.Polish

/-!
# From the one-step Markov property to the Markov property on the whole future

Let `P` be a Markov kernel into paths, `μ` a finite measure on paths and `Y` a measurable
path-valued variable. If under `μ` the process `Y` satisfies the Markov identity for one future
time (`OneStep`), then the law of `Y` under `μ` is `P` started from the law of `Y 0`. This is used
with `Y` the path after a fixed time and with `Y` the path after a stopping time.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

namespace PlanarASD.Process

/-- Under `μ`, the path `Y` moves from time `v` to time `w` with the transition probabilities of
`P`, given everything that `Y` did up to time `v`. -/
@[expose] def OneStep (P : Kernel Plane Path) (μ : Measure Path) (Y : Path → Path) : Prop :=
  ∀ v w : ℝ≥0, v ≤ w → ∀ A : Set Path, MeasurableSet[pathFiltration v] A →
    ∀ E : Set Plane, MeasurableSet E →
      μ (Y ⁻¹' A ∩ {ω | Y ω w ∈ E}) = ∫⁻ ω in Y ⁻¹' A, P (Y ω v) {η | η (w - v) ∈ E} ∂μ

variable {P : Kernel Plane Path} [IsMarkovKernel P] {μ : Measure Path} [IsFiniteMeasure μ]
  {Y : Path → Path}

/-- One step, integrated against an arbitrary function of finitely many past values and of the
new value. -/
private theorem lintegral_step (hY : Measurable Y) (h : OneStep P μ Y) (I : Finset ℝ≥0)
    (v w : ℝ≥0) (hv : v ∈ I) (hI : ∀ t ∈ I, t ≤ v) (hvw : v ≤ w)
    {G : (I → Plane) × Plane → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (fun t : I => Y ω t, Y ω w) ∂μ =
      ∫⁻ ω, ∫⁻ η, G (fun t : I => Y ω t, η (w - v)) ∂(P (Y ω v)) ∂μ := by
  set R : Path → (I → Plane) := fun ω t => ω t with hR
  have hRm : Measurable R :=
    Measurable.of_eval fun t => (ContinuousMap.measurable_eval (t : ℝ≥0))
  set e : Path → Plane := fun η => η (w - v) with he
  have hem : Measurable e := ContinuousMap.measurable_eval _
  set κ : Kernel (I → Plane) Plane :=
    (P.map e).comap (fun z => z ⟨v, hv⟩) (measurable_pi_apply _) with hκ
  have : IsMarkovKernel (P.map e) := Kernel.IsMarkovKernel.map P hem
  have : IsMarkovKernel κ := by rw [hκ]; infer_instance
  have hRY : Measurable (fun ω => R (Y ω)) := hRm.comp hY
  have hwm : Measurable (fun ω => Y ω w) := (ContinuousMap.measurable_eval w).comp hY
  have hlaw : μ.map (fun ω => (R (Y ω), Y ω w)) = (μ.map fun ω => R (Y ω)) ⊗ₘ κ := by
    refine Measure.ext_prod fun {D E} hD hE => ?_
    rw [Measure.map_apply (hRY.prodMk hwm) (hD.prod hE), Measure.compProd_apply_prod hD hE,
      setLIntegral_map hD (κ.measurable_coe hE) hRY]
    have hA : MeasurableSet[pathFiltration v] (R ⁻¹' D) :=
      measurable_evalFinset_pathFiltration I hI hD
    refine (h v w hvw _ hA E hE).trans (lintegral_congr fun ω => ?_)
    rw [hκ, Kernel.comap_apply, Kernel.map_apply' _ hem _ hE]
    rfl
  calc ∫⁻ ω, G (R (Y ω), Y ω w) ∂μ
      = ∫⁻ p, G p ∂(μ.map fun ω => (R (Y ω), Y ω w)) :=
        (lintegral_map hG (hRY.prodMk hwm)).symm
    _ = ∫⁻ z, ∫⁻ y, G (z, y) ∂(κ z) ∂(μ.map fun ω => R (Y ω)) := by
        rw [hlaw, Measure.lintegral_compProd hG]
    _ = ∫⁻ ω, ∫⁻ y, G (R (Y ω), y) ∂(κ (R (Y ω))) ∂μ :=
        lintegral_map hG.lintegral_kernel_prod_right' hRY
    _ = ∫⁻ ω, ∫⁻ η, G (R (Y ω), e η) ∂(P (Y ω v)) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [hκ, Kernel.comap_apply, Kernel.map_apply _ hem,
          lintegral_map (show Measurable fun y => G (R (Y ω), y) from
            hG.comp measurable_prodMk_left) hem]

omit [IsFiniteMeasure μ] in
/-- The case in which all the times are `0`. -/
private theorem lintegral_zero_times (hY : Measurable Y) (h : OneStep P μ Y) (I : Finset ℝ≥0)
    (h0 : ∀ t ∈ I, t = 0) (F : (I → Plane) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (fun t => Y ω t) ∂μ =
      ∫⁻ ω, ∫⁻ η, F (fun t => η t) ∂(P (Y ω 0)) ∂μ := by
  have he : Measurable (fun η : Path => η 0) := ContinuousMap.measurable_eval 0
  have h0m : Measurable (fun ω => Y ω 0) := he.comp hY
  have : IsMarkovKernel (P.map fun η : Path => η 0) := Kernel.IsMarkovKernel.map P he
  set F' : Plane → ℝ≥0∞ := fun a => F (fun _ => a) with hF'
  have hF'm : Measurable F' := hF.comp (Measurable.of_eval fun _ => measurable_id)
  have hconst : ∀ η : Path, F (fun t => η t) = F' (η 0) := by
    intro η
    refine congrArg F (funext fun t => ?_)
    rw [h0 t t.2]
  have hlaw : μ.map (fun ω => Y ω 0) =
      (P.map fun η : Path => η 0) ∘ₘ μ.map (fun ω => Y ω 0) := by
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply h0m hE, Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hE) h0m]
    have h1 := h 0 0 le_rfl univ MeasurableSet.univ E hE
    simp only [preimage_univ, univ_inter, Measure.restrict_univ, tsub_self] at h1
    refine h1.trans (lintegral_congr fun ω => ?_)
    rw [Kernel.map_apply' _ he _ hE]
    rfl
  simp only [hconst]
  calc ∫⁻ ω, F' (Y ω 0) ∂μ = ∫⁻ a, F' a ∂(μ.map fun ω => Y ω 0) :=
        (lintegral_map hF'm h0m).symm
    _ = ∫⁻ a, F' a ∂((P.map fun η : Path => η 0) ∘ₘ μ.map (fun ω => Y ω 0)) :=
        congrArg (fun m : Measure Plane => ∫⁻ a, F' a ∂m) hlaw
    _ = ∫⁻ b, ∫⁻ a, F' a ∂((P.map fun η : Path => η 0) b) ∂(μ.map fun ω => Y ω 0) :=
        Measure.lintegral_bind (Kernel.aemeasurable _) hF'm.aemeasurable
    _ = ∫⁻ ω, ∫⁻ a, F' a ∂((P.map fun η : Path => η 0) (Y ω 0)) ∂μ :=
        lintegral_map hF'm.lintegral_kernel h0m
    _ = ∫⁻ ω, ∫⁻ η, F' (η 0) ∂(P (Y ω 0)) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [Kernel.map_apply _ he, lintegral_map hF'm he]

/-- The finite dimensional distributions of `Y` under `μ`, at time `0` and the times of `J`. -/
private theorem lintegral_finset (hY : Measurable Y) (h : OneStep P μ Y)
    (h' : ∀ y, OneStep P (P y) id) (J : Finset ℝ≥0) :
    ∀ F : (↥(insert 0 J) → Plane) → ℝ≥0∞, Measurable F →
      ∫⁻ ω, F (fun t => Y ω t) ∂μ =
        ∫⁻ ω, ∫⁻ η, F (fun t => η t) ∂(P (Y ω 0)) ∂μ := by
  classical
  induction J using Finset.induction_on_max with
  | empty =>
    refine fun F hF => lintegral_zero_times hY h _ (fun t ht => ?_) F hF
    simpa using ht
  | insert w J hlt ih =>
    intro F hF
    rcases eq_or_ne w 0 with hw | hw
    · refine lintegral_zero_times hY h _ (fun t ht => ?_) F hF
      have hJ : J = ∅ := Finset.eq_empty_of_forall_notMem fun u hu =>
        not_lt_bot (a := u) (by simpa [hw] using hlt u hu)
      simpa [hw, hJ] using ht
    set I : Finset ℝ≥0 := insert 0 J with hIdef
    have hne : I.Nonempty := Finset.insert_nonempty _ _
    set v : ℝ≥0 := I.max' hne with hvdef
    have hv : v ∈ I := I.max'_mem hne
    have hIv : ∀ t ∈ I, t ≤ v := fun t ht => I.le_max' t ht
    have hvw : v ≤ w := by
      rcases Finset.mem_insert.1 hv with h0 | h0
      · exact h0 ▸ zero_le
      · exact (hlt v h0).le
    have hmem : ∀ t : ↥(insert 0 (insert w J)), (t : ℝ≥0) ∉ I → (t : ℝ≥0) = w := by
      intro t ht
      have h1 : (t : ℝ≥0) ∈ insert w I := by
        rw [hIdef, Finset.insert_comm]
        exact t.2
      exact (Finset.mem_insert.1 h1).resolve_right ht
    set G : (I → Plane) × Plane → ℝ≥0∞ := fun p =>
      F (fun t => if ht : (t : ℝ≥0) ∈ I then p.1 ⟨t, ht⟩ else p.2) with hGdef
    have hG : Measurable G := by
      refine hF.comp (Measurable.of_eval fun t => ?_)
      by_cases ht : (t : ℝ≥0) ∈ I
      · simp only [dite_eq_left ht]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [dite_eq_right ht]
        exact measurable_snd
    have hFG : ∀ η : Path, F (fun t => η t) = G (fun t : I => η t, η w) := by
      intro η
      refine congrArg F (funext fun t => ?_)
      by_cases ht : (t : ℝ≥0) ∈ I
      · simp only [dite_eq_left ht]
      · simp only [dite_eq_right ht]
        rw [hmem t ht]
    set H : (I → Plane) → ℝ≥0∞ := fun z =>
      ∫⁻ y, G (z, y) ∂((P.map fun η : Path => η (w - v)) (z ⟨v, hv⟩)) with hHdef
    have he : Measurable (fun η : Path => η (w - v)) := ContinuousMap.measurable_eval _
    have : IsMarkovKernel (P.map fun η : Path => η (w - v)) := Kernel.IsMarkovKernel.map P he
    have hH : Measurable H :=
      (hG.lintegral_kernel_prod_right' (κ := (P.map fun η : Path => η (w - v)).comap
        (fun z : I → Plane => z ⟨v, hv⟩) (measurable_pi_apply _)))
    have key : ∀ (ν : Measure Path) [IsFiniteMeasure ν] (Z : Path → Path), Measurable Z →
        OneStep P ν Z → ∫⁻ ω, F (fun t => Z ω t) ∂ν = ∫⁻ ω, H (fun t : I => Z ω t) ∂ν := by
      intro ν _ Z hZ hstep
      simp only [hFG]
      rw [lintegral_step hZ hstep I v w hv hIv hvw hG]
      refine lintegral_congr fun ω => ?_
      simp only [hHdef]
      rw [Kernel.map_apply _ he, lintegral_map (show Measurable fun y => G (fun t : I => Z ω t, y)
        from hG.comp measurable_prodMk_left) he]
    rw [key μ Y hY h, ih H hH]
    refine lintegral_congr fun ω => ?_
    exact (key (P (Y ω 0)) id measurable_id (h' _)).symm

/-- **The Markov property on the whole future.** If `P` has the one-step Markov property under
each `P y`, and `Y` has it under `μ`, then the law of `Y` under `μ` is `P` started from the law of
`Y 0`. -/
theorem map_eq_comp_of_oneStep (hY : Measurable Y) (h : OneStep P μ Y)
    (h' : ∀ y, OneStep P (P y) id) : μ.map Y = P ∘ₘ μ.map (fun ω => Y ω 0) := by
  classical
  have h0m : Measurable (fun ω => Y ω 0) := (ContinuousMap.measurable_eval 0).comp hY
  have : IsFiniteMeasure (P ∘ₘ μ.map (fun ω => Y ω 0)) := inferInstance
  refine MarkovProcess.Measure.map_denseRestriction_injective ?_
  refine MarkovProcess.Measure.eq_of_map_finiteRestriction_eq _ _ fun D => ?_
  set J : Finset ℝ≥0 := D.map MarkovProcess.DenseTime.castOrderEmbedding.toEmbedding with hJ
  set R : Path → (↥(insert 0 J) → Plane) := fun ω t => ω t with hR
  have hRm : Measurable R :=
    Measurable.of_eval fun t => (ContinuousMap.measurable_eval (t : ℝ≥0))
  have hlaw : (μ.map Y).map R = (P ∘ₘ μ.map (fun ω => Y ω 0)).map R := by
    refine Measure.ext fun E hE => ?_
    have hEm : Measurable (E.indicator (1 : (↥(insert 0 J) → Plane) → ℝ≥0∞)) :=
      measurable_one.indicator hE
    rw [Measure.map_apply hRm hE, Measure.map_apply hRm hE, Measure.map_apply hY (hRm hE),
      Measure.bind_apply (hRm hE) (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ (hRm hE)) h0m,
      ← lintegral_indicator_one (hY (hRm hE))]
    refine (lintegral_finset hY h h' J _ hEm).trans (lintegral_congr fun ω => ?_)
    exact lintegral_indicator_one (μ := P (Y ω 0)) (hRm hE)
  have hmem : ∀ q : D, MarkovProcess.DenseTime.castOrderEmbedding q.1 ∈ insert 0 J := fun q =>
    Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ q.2)
  set S : (↥(insert 0 J) → Plane) → (D → Plane) := fun z q => z ⟨_, hmem q⟩ with hS
  have hSm : Measurable S := Measurable.of_eval fun q => measurable_pi_apply _
  have hcomp : ∀ ν : Measure Path,
      (ν.map MarkovProcess.ContinuousPath.denseRestriction).map D.restrict =
        (ν.map R).map S := by
    intro ν
    have hd : Measurable
        (MarkovProcess.ContinuousPath.denseRestriction (alpha := Plane)) :=
      Measurable.of_eval fun q => ContinuousMap.measurable_eval _
    rw [Measure.map_map (Finset.measurable_restrict D) hd, Measure.map_map hSm hRm]
    rfl
  rw [hcomp, hcomp, hlaw]

end PlanarASD.Process
