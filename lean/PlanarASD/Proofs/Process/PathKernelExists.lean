module

public import PlanarASD.Statements.Background.Process.PathKernel
public import MarkovProcess.FiniteTime.Kernel
import PlanarASD.Proofs.Process.PathKernel
import PlanarASD.Proofs.Process.Future
import MarkovProcess.FiniteTime.KernelConcatenation

/-!
# A continuous Markov process from kernels with local fourth moments: the Markov property

Proof of `PathKernelExists.Stmt` (proof of Proposition 12.4). The paths come from
`exists_continuous_process`; the Markov property on the whole future follows from the finite
dimensional laws.
-/

public section

open MeasureTheory Set ProbabilityTheory MarkovProcess MarkovProcess.SubMarkovKernelSemigroup
  MarkovProcess.SubMarkovKernelSemigroup.IsConservative
open scoped NNReal ENNReal

namespace PlanarASD

namespace Process

variable {K : SubMarkovKernelSemigroup Plane} {P : Kernel Plane Path} [IsMarkovKernel P]

omit [IsMarkovKernel P] in
/-- The one-time laws. -/
private theorem map_eval_of_fdd
    (hfdd : ∀ (n : ℕ) (u : FiniteOrderedTimes n) (x : Plane),
      (P x).map (fun ω i => ω (u i)) = finiteTimeKernel K u x) (x : Plane) (t : ℝ≥0) :
    (P x).map (fun ω => ω t) = K t x := by
  set u : FiniteOrderedTimes 1 := OrderEmbedding.ofStrictMono (fun _ => t)
    (fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _))
  have hu : Measurable fun (ω : Path) i => ω (u i) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have h0 : Measurable fun z : Fin 1 → Plane => z 0 := measurable_pi_apply 0
  have h := congrArg (Measure.map fun z : Fin 1 → Plane => z 0) (hfdd 1 u x)
  have h1 := congrArg (fun κ : Kernel Plane Plane => κ x) (finiteTimeKernel_one_map_eval K u)
  rw [Kernel.map_apply _ h0] at h1
  rw [Measure.map_map h0 hu, h1] at h
  exact h

omit [IsMarkovKernel P] in
/-- The law of the past and of one later time. -/
private theorem map_past_future (hK : K.IsConservative)
    (hfdd : ∀ (n : ℕ) (u : FiniteOrderedTimes n) (x : Plane),
      (P x).map (fun ω i => ω (u i)) = finiteTimeKernel K u x) {m : ℕ}
    (u : FiniteOrderedTimes (m + 1)) (w : ℝ≥0) (hw : u (Fin.last m) < w) (x : Plane) :
    (P x).map (fun ω => (fun i => ω (u i), ω w)) =
      finiteTimeKernel K u x ⊗ₘ
        (K (w - u (Fin.last m))).comap (fun z : Fin (m + 1) → Plane => z (Fin.last m))
          (measurable_pi_apply _) := by
  have hlt : ∀ i : Fin (m + 1), u i < w := fun i =>
    (u.monotone (Fin.le_last i)).trans_lt hw
  have hsm : StrictMono (Fin.snoc (α := fun _ => ℝ≥0) (fun i => u i) w) := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hlt i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd (hij.trans (Fin.castSucc_lt_last j)) (lt_irrefl _)
      | cast i =>
        simpa only [Fin.snoc_castSucc] using u.strictMono (Fin.castSucc_lt_castSucc_iff.1 hij)
  set v : FiniteOrderedTimes (1 + (m + 1)) :=
    (cutIndexOrderIso m 1).symm.toOrderEmbedding.trans (OrderEmbedding.ofStrictMono _ hsm) with hv
  have hpast : ∀ i : Fin (m + 1), v (cutIndexOrderIso m 1 (Fin.castAdd 1 i)) = u i := by
    intro i
    change Fin.snoc (α := fun _ => ℝ≥0) (fun i => u i) w
      ((cutIndexOrderIso m 1).symm (cutIndexOrderIso m 1 (Fin.castAdd 1 i))) = u i
    rw [OrderIso.symm_apply_apply]
    exact Fin.snoc_castSucc (α := fun _ => ℝ≥0) w (fun i => u i) i
  have hfut : v (cutIndexOrderIso m 1 (Fin.natAdd (m + 1) 0)) = w := by
    change Fin.snoc (α := fun _ => ℝ≥0) (fun i => u i) w
      ((cutIndexOrderIso m 1).symm (cutIndexOrderIso m 1 (Fin.natAdd (m + 1) 0))) = w
    rw [OrderIso.symm_apply_apply]
    exact Fin.snoc_last (α := fun _ => ℝ≥0) w (fun i => u i)
  have hinit : FiniteOrderedTimes.initialSegment v = u :=
    DFunLike.ext _ _ fun i => hpast i
  have hfin : FiniteOrderedTimes.relativeFinalSegment v 0 = w - u (Fin.last m) := by
    rw [FiniteOrderedTimes.relativeFinalSegment_apply, hfut, hpast]
  have : IsMarkovKernel (finiteTimeKernel K u) := hK.isMarkovKernel_finiteTimeKernel K u
  set r := FiniteOrderedTimes.relativeFinalSegment v
  have : IsMarkovKernel (finiteTimeKernel K r) := hK.isMarkovKernel_finiteTimeKernel K r
  have : IsMarkovKernel (K (w - u (Fin.last m))) := hK.isMarkovKernel _
  have hsplit := congrArg (fun κ : Kernel Plane ((Fin (m + 1) → Plane) × (Fin 1 → Plane)) => κ x)
    (finiteTimeKernel_map_splitFinitePath K hK m 1 v)
  rw [hinit, Kernel.map_apply _ measurable_splitFinitePath, ← hfdd _ v x] at hsplit
  have hvm : Measurable fun (ω : Path) i => ω (v i) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  rw [Measure.map_map measurable_splitFinitePath hvm] at hsplit
  have h0 : Measurable fun z : Fin 1 → Plane => z 0 := measurable_pi_apply 0
  have hpr : Measurable (Prod.map (id : (Fin (m + 1) → Plane) → _) fun z : Fin 1 → Plane => z 0) :=
    measurable_id.prodMap h0
  have hfun : (fun ω : Path => (fun i => ω (u i), ω w)) =
      Prod.map id (fun z : Fin 1 → Plane => z 0) ∘
        splitFinitePath (m := m) (n := 1) ∘ fun (ω : Path) i => ω (v i) := by
    funext ω
    refine Prod.ext (funext fun i => ?_) ?_
    · exact congrArg ω (hpast i).symm
    · exact congrArg ω hfut.symm
  rw [hfun, ← Measure.map_map hpr (measurable_splitFinitePath.comp hvm), hsplit]
  refine Measure.ext_prod fun {D E} hD hE => ?_
  have hset : Prod.map (id : (Fin (m + 1) → Plane) → _) (fun z : Fin 1 → Plane => z 0) ⁻¹'
      (D ×ˢ E) = D ×ˢ ((fun z : Fin 1 → Plane => z 0) ⁻¹' E) := rfl
  rw [Measure.map_apply hpr (hD.prod hE), hset, Kernel.compProd_apply_prod hD (h0 hE),
    Measure.compProd_apply_prod hD hE]
  refine setLIntegral_congr_fun hD fun z _ => ?_
  have h1 := congrArg (fun κ : Kernel Plane Plane => κ (z (Fin.last m)))
    (finiteTimeKernel_one_map_eval K r)
  rw [Kernel.map_apply _ h0, hfin] at h1
  rw [Kernel.comap_apply, Kernel.comap_apply, ← h1, Measure.map_apply h0 hE]
  rfl

/-- The one-step Markov property under each `P y`. -/
private theorem oneStep_of_fdd (hK : K.IsConservative)
    (hfdd : ∀ (n : ℕ) (u : FiniteOrderedTimes n) (x : Plane),
      (P x).map (fun ω i => ω (u i)) = finiteTimeKernel K u x) (y : Plane) :
    OneStep P (P y) id := by
  classical
  intro v w hvw A hA E hE
  have hlaw : ∀ (z : Plane) (h : ℝ≥0), P z {η | η h ∈ E} = K h z E := fun z h => by
    rw [← map_eval_of_fdd hfdd z h, Measure.map_apply (ContinuousMap.measurable_eval h) hE]
    rfl
  simp only [preimage_id, id_eq, hlaw]
  have hle : pathFiltration v ≤ (inferInstance : MeasurableSpace Path) := pathFiltration.le v
  have hw : MeasurableSet {ω : Path | ω w ∈ E} := ContinuousMap.measurable_eval w hE
  have hv : Measurable fun ω : Path => ω v := ContinuousMap.measurable_eval v
  rcases hvw.lt_or_eq with hvw | rfl
  swap
  · have h0 : ∀ ω : Path, K (v - v) (ω v) E = {ω : Path | ω v ∈ E}.indicator 1 ω := by
      intro ω
      rw [tsub_self, K.zero, Kernel.id_apply, Measure.dirac_apply' _ hE]
      rfl
    simp only [h0]
    rw [lintegral_indicator_one hw, Measure.restrict_apply hw, inter_comm]
  have : IsMarkovKernel (K (w - v)) := hK.isMarkovKernel _
  have hg : Measurable fun ω : Path => K (w - v) (ω v) E :=
    ((K (w - v)).measurable_coe hE).comp hv
  have hgv : Measurable[pathFiltration v] fun ω : Path => K (w - v) (ω v) E :=
    ((K (w - v)).measurable_coe hE).comp (measurable_eval_pathFiltration le_rfl)
  set m₁ : Measure Path := (P y).restrict {ω | ω w ∈ E} with hm₁
  set m₂ : Measure Path := (P y).withDensity (fun ω => K (w - v) (ω v) E) with hm₂
  have hcyl : ∀ (I : Finset ℝ≥0) (D : Set (I → Plane)), (∀ t ∈ I, t ≤ v) → MeasurableSet D →
      m₁ ((fun (ω : Path) (t : I) => ω t) ⁻¹' D) =
        m₂ ((fun (ω : Path) (t : I) => ω t) ⁻¹' D) := by
    intro I D hI hD
    set I' : Finset ℝ≥0 := insert v I with hI'
    obtain ⟨m, hm⟩ : ∃ m, I'.card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 (Finset.insert_nonempty _ _))
    set u : FiniteOrderedTimes (m + 1) :=
      (Fin.castOrderIso hm.symm).toOrderEmbedding.trans (I'.orderEmbOfFin rfl) with hu
    have humem : ∀ i, u i ∈ I' := fun i => I'.orderEmbOfFin_mem rfl _
    have hsurj : ∀ t ∈ I', ∃ i, u i = t := by
      intro t ht
      have : t ∈ range (I'.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact ht
      obtain ⟨j, hj⟩ := this
      exact ⟨Fin.cast hm j, hj⟩
    have hlast : u (Fin.last m) = v := by
      refine le_antisymm ?_ ?_
      · rcases Finset.mem_insert.1 (humem (Fin.last m)) with h | h
        exacts [h.le, hI _ h]
      · obtain ⟨i, hi⟩ := hsurj v (Finset.mem_insert_self _ _)
        exact hi ▸ u.monotone (Fin.le_last i)
    choose idx hidx using fun t : I => hsurj t (Finset.mem_insert_of_mem t.2)
    set D' : Set (Fin (m + 1) → Plane) := (fun z t => z (idx t)) ⁻¹' D with hD'
    have hD'm : MeasurableSet D' :=
      (Measurable.of_eval fun t => measurable_pi_apply (idx t)) hD
    have hum : Measurable fun (ω : Path) i => ω (u i) :=
      Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
    have hset : (fun (ω : Path) (t : I) => ω t) ⁻¹' D =
        (fun (ω : Path) i => ω (u i)) ⁻¹' D' := by
      ext ω
      simp only [hD', mem_preimage, hidx]
    have hsetm : MeasurableSet ((fun (ω : Path) i => ω (u i)) ⁻¹' D') := hum hD'm
    have h1 := congrArg (fun μ : Measure ((Fin (m + 1) → Plane) × Plane) => μ (D' ×ˢ E))
      (map_past_future hK hfdd u w (hlast ▸ hvw) y)
    have : IsMarkovKernel (K (w - u (Fin.last m))) := hK.isMarkovKernel _
    have : IsMarkovKernel (finiteTimeKernel K u) := hK.isMarkovKernel_finiteTimeKernel K u
    have hwm : Measurable fun ω : Path => ω w := ContinuousMap.measurable_eval w
    rw [Measure.map_apply (hum.prodMk hwm) (hD'm.prod hE),
      Measure.compProd_apply_prod hD'm hE, ← hfdd _ u y,
      setLIntegral_map hD'm (Kernel.measurable_coe _ hE) hum] at h1
    rw [hset, hm₁, hm₂, Measure.restrict_apply hsetm, withDensity_apply _ hsetm]
    refine h1.trans (lintegral_congr fun ω => ?_)
    rw [Kernel.comap_apply, hlast]
    exact congrArg (fun t => K (w - v) (ω t) E) hlast
  have : IsFiniteMeasure m₁ := by rw [hm₁]; infer_instance
  have huniv : m₁ univ = m₂ univ := by
    have h := hcyl ∅ univ (by simp) MeasurableSet.univ
    simpa only [preimage_univ] using h
  have : IsFiniteMeasure m₂ := ⟨huniv ▸ measure_lt_top m₁ univ⟩
  have htrim : m₁.trim hle = m₂.trim hle := by
    refine ext_of_generate_finite (cylinders v) (generateFrom_cylinders v).symm
      (isPiSystem_cylinders v) ?_ ?_
    · rintro _ ⟨I, D, hI, hD, rfl⟩
      have hm := measurable_evalFinset_pathFiltration I hI hD
      rw [trim_measurableSet_eq hle hm, trim_measurableSet_eq hle hm]
      exact hcyl I D hI hD
    · rw [trim_measurableSet_eq hle MeasurableSet.univ,
        trim_measurableSet_eq hle MeasurableSet.univ, huniv]
  have h := congrArg (fun μ : @Measure Path (pathFiltration v) => μ A) htrim
  simp only [trim_measurableSet_eq hle hA] at h
  rwa [hm₁, hm₂, Measure.restrict_apply (hle _ hA), withDensity_apply _ (hle _ hA)] at h

end Process

open Process

/-- A continuous Markov process from transition kernels with local fourth moments. -/
theorem PathKernelExists.proof : PathKernelExists.Stmt := by
  intro T hT h0 hadd hmom
  have := hT
  set K := semigroup h0 hadd hmom with hKdef
  have hK : K.IsConservative := isConservative_semigroup h0 hadd hmom
  obtain ⟨P, hP, hfdd⟩ := exists_continuous_process K hK hmom
  refine ⟨P, hP, fun x t => map_eval_of_fdd hfdd x t, fun x s A B hA hB => ?_⟩
  have hstep := oneStep_of_fdd hK hfdd
  set μ := (P x).restrict A with hμ
  have hY : Measurable (shift s) := measurable_shift s
  have hAm : MeasurableSet A := pathFiltration.le s _ hA
  have hμY : OneStep P μ (shift s) := by
    intro v w hvw C hC E hE
    have hC' : MeasurableSet[pathFiltration (s + v)] (shift s ⁻¹' C) :=
      measurable_shift_pathFiltration s v hC
    have hAC : MeasurableSet[pathFiltration (s + v)] (shift s ⁻¹' C ∩ A) :=
      MeasurableSet.inter hC' (pathFiltration.mono le_self_add _ hA)
    have h := hstep x (s + v) (s + w) (add_le_add_right hvw s) _ hAC E hE
    simp only [preimage_id, id_eq, add_tsub_add_eq_tsub_left] at h
    have hE' : MeasurableSet {ω : Path | shift s ω w ∈ E} :=
      (ContinuousMap.measurable_eval w).comp hY hE
    rw [hμ, Measure.restrict_apply ((hY (pathFiltration.le v _ hC)).inter hE'),
      Measure.restrict_restrict (hY (pathFiltration.le v _ hC)), inter_right_comm]
    exact h
  have h := congrArg (fun m : Measure Path => m B)
    (map_eq_comp_of_oneStep (P := P) (μ := μ) hY hμY hstep)
  have h0m : Measurable fun ω : Path => shift s ω 0 := (ContinuousMap.measurable_eval 0).comp hY
  rw [Measure.map_apply hY hB, Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (P.measurable_coe hB) h0m, hμ, Measure.restrict_apply (hY hB),
    inter_comm] at h
  refine h.trans (lintegral_congr fun ω => ?_)
  change P (ω (s + 0)) B = P (ω s) B
  rw [add_zero]

end PlanarASD
