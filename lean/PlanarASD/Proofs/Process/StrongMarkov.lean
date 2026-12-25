module

public import PlanarASD.Statements.Background.Process.PathKernel
public import PlanarASD.Proofs.Process.Future
import MarkovProcess.Path.RandomShiftMeasurability
import MarkovProcess.Path.StoppingTimeDyadicCeiling
import MarkovProcess.Restart.CountableStoppingRestartMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The strong Markov property of a Feller family of path laws

Proof of `StrongMarkovOfFeller.Stmt` (proof of Proposition 12.4). The restart identity at a stopping
time with countably many values is taken from MarkovProcess. Continuity of `x ↦ 𝐄^x[f(X_t)]` for
bounded continuous `f` gives it for one future time at every finite stopping time,
`map_eq_comp_of_oneStep` gives the whole future, and truncation gives stopping times that
may be infinite.
-/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology MarkovProcess
open scoped NNReal ENNReal BoundedContinuousFunction

namespace PlanarASD

namespace Process

variable {P : Kernel Plane Path} [IsMarkovKernel P]

omit [IsMarkovKernel P] in
/-- The one-step Markov property from the Markov property at fixed times. -/
theorem oneStep_of_markov
    (hmarkov : ∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
      MeasurableSet B → P x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, P (ω s) B ∂(P x))
    (y : Plane) : OneStep P (P y) id := by
  intro v w hvw A hA E hE
  have h := hmarkov y v A ((fun η : Path => η (w - v)) ⁻¹' E) hA
    (ContinuousMap.measurable_eval _ hE)
  have hs : shift v ⁻¹' ((fun η : Path => η (w - v)) ⁻¹' E) = {ω : Path | ω w ∈ E} := by
    ext ω
    change ω (v + (w - v)) ∈ E ↔ ω w ∈ E
    rw [add_tsub_cancel_of_le hvw]
  rw [hs] at h
  exact h

/-- Integration against a kernel composed with a measure. -/
private theorem integral_comp_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (μ : Measure α) {f : β → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ b, f b ∂(κ ∘ₘ μ) = ∫ a, ∫ b, f b ∂(κ a) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf, Kernel.const_apply]

/-- The restart identity at a finite stopping time, for one future time. -/
private theorem map_eval_stoppingTime
    (hmarkov : ∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
      MeasurableSet B → P x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, P (ω s) B ∂(P x))
    (hfeller : ∀ (t : ℝ≥0) (f : Plane →ᵇ ℝ), Continuous fun x => ∫ ω, f (ω t) ∂(P x))
    (x : Plane) (σ : Path → ℝ≥0)
    (hσ : IsStoppingTime pathFiltration fun ω => (σ ω : WithTop ℝ≥0))
    (C : Set Path) (hC : MeasurableSet[hσ.measurableSpace] C) (h : ℝ≥0) :
    ((P x).restrict C).map (fun ω => ω (σ ω + h)) =
      (P.map fun η : Path => η h) ∘ₘ ((P x).restrict C).map (fun ω => ω (σ ω)) := by
  have hfil : pathFiltration =
      (ContinuousPath.canonicalFiltration (alpha := Plane) : Filtration ℝ≥0 _) := by
    refine Filtration.ext (funext fun t => ?_)
    exact pathFiltration_eq_canonical t
  set ρ : ℕ → Path → ℝ≥0 := fun n ω => dyadicCeiling n (σ ω) with hρ
  have hρst : ∀ n, IsStoppingTime pathFiltration fun ω => (ρ n ω : WithTop ℝ≥0) :=
    fun n => isStoppingTime_dyadicCeiling hσ n
  have hCρ : ∀ n, MeasurableSet[(hρst n).measurableSpace] C := fun n =>
    IsStoppingTime.measurableSpace_mono hσ (hρst n)
      (fun ω => WithTop.coe_le_coe.2 (le_dyadicCeiling n (σ ω))) C hC
  set μ : Measure Path := (P x).restrict C with hμ
  have hσm : Measurable σ := by
    refine measurable_of_Iic fun c => ?_
    have h1 := pathFiltration.le c _ (hσ c)
    simpa only [WithTop.coe_le_coe, preimage, mem_Iic] using h1
  have hρm : ∀ n, Measurable (ρ n) := by
    intro n
    refine measurable_of_Iic fun c => ?_
    have h1 := pathFiltration.le c _ (hρst n c)
    simpa only [WithTop.coe_le_coe, preimage, mem_Iic] using h1
  have hev : ∀ τ : Path → ℝ≥0, Measurable τ → Measurable fun ω : Path => ω (τ ω) := by
    intro τ hτ
    have h1 : Continuous fun q : Path × ℝ≥0 => q.1 q.2 := by fun_prop
    exact h1.measurable.comp (measurable_id.prodMk hτ)
  have hem : Measurable fun η : Path => η h := ContinuousMap.measurable_eval h
  have : IsMarkovKernel (P.map fun η : Path => η h) := Kernel.IsMarkovKernel.map P hem
  have hm1 : Measurable fun ω : Path => ω (σ ω + h) := hev _ (hσm.add_const h)
  have hm0 : Measurable fun ω : Path => ω (σ ω) := hev _ hσm
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  set g : Plane → ℝ := fun y => ∫ η, f (η h) ∂(P y) with hg
  have hgc : Continuous g := hfeller h f
  have hgb : ∀ y, ‖g y‖ ≤ ‖f‖ := by
    intro y
    refine (norm_integral_le_of_norm_le_const (C := ‖f‖)
      (Eventually.of_forall fun η => f.norm_coe_le_norm _)).trans ?_
    simp
  have hright : ∫ y, f y ∂((P.map fun η : Path => η h) ∘ₘ μ.map fun ω => ω (σ ω)) =
      ∫ ω, g (ω (σ ω)) ∂μ := by
    have hint : Integrable f ((P.map fun η : Path => η h) ∘ₘ μ.map fun ω => ω (σ ω)) :=
      f.integrable _
    rw [integral_comp_measure _ _ hint, integral_map hm0.aemeasurable]
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change ∫ y, f y ∂((P.map fun η : Path => η h) (ω (σ ω))) = g (ω (σ ω))
      rw [Kernel.map_apply _ hem, integral_map hem.aemeasurable
        f.continuous.aestronglyMeasurable]
    · exact f.continuous.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  rw [integral_map hm1.aemeasurable f.continuous.aestronglyMeasurable, hright]
  -- the identity at the dyadic times
  have hstep : ∀ n, ∫ ω, f (ω (ρ n ω + h)) ∂μ = ∫ ω, g (ω (ρ n ω)) ∂μ := by
    intro n
    have hst : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Plane))
        (fun ω => (ρ n ω : WithTop ℝ≥0)) := hfil ▸ hρst n
    have hCn : MeasurableSet[hst.measurableSpace] C := by
      have hsup : (⨆ t, pathFiltration t) =
          ⨆ t, ContinuousPath.canonicalFiltration (alpha := Plane) t :=
        iSup_congr pathFiltration_eq_canonical
      refine ⟨hsup ▸ (hCρ n).1, fun i => ?_⟩
      have h1 := (hCρ n).2 i
      rwa [pathFiltration_eq_canonical] at h1
    have hrestart :=
      ContinuousPath.restrict_map_shift_stoppingTime_eq_pathKernel_comp_of_restart_on_range
        P x (ρ n) hst
        (countable_range_dyadicCeiling_comp n σ)
      (fun S _ A hA => by
        refine Measure.ext fun B hB => ?_
        rw [← pathFiltration_eq_canonical] at hA
        have hsm : Measurable (ContinuousPath.shift (alpha := Plane) S) := measurable_shift S
        rw [Measure.map_apply hsm hB, Measure.restrict_apply (hsm hB),
          Measure.bind_apply hB (Kernel.aemeasurable _), inter_comm]
        exact hmarkov x S A B hA hB) C hCn
    have hYm : Measurable fun ω : Path => ContinuousPath.shift (ρ n ω) ω :=
      ContinuousPath.measurable_shift_stoppingTime _ hst
    have hF : Continuous fun η : Path => f (η h) := f.continuous.comp (continuous_eval_const h)
    have hRm : Measurable fun ω : Path => ω (ρ n ω) := hev _ (hρm n)
    set κ : Kernel Path Path := Kernel.comap P (fun ω => ω (ρ n ω)) hRm with hκ
    have : IsMarkovKernel κ := by rw [hκ]; infer_instance
    have hint : Integrable (fun η : Path => f (η h)) (κ ∘ₘ μ) :=
      Integrable.of_bound hF.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun η => f.norm_coe_le_norm _)
    have h2 := congrArg (fun m : Measure Path => ∫ η, f (η h) ∂m)
      (show μ.map (fun ω => ContinuousPath.shift (ρ n ω) ω) = κ ∘ₘ μ from hrestart)
    rw [integral_map hYm.aemeasurable hF.aestronglyMeasurable, integral_comp_measure _ _ hint] at h2
    exact h2
  have hlim : ∀ ω : Path, Tendsto (fun n => ρ n ω) atTop (𝓝 (σ ω)) :=
    fun ω => tendsto_dyadicCeiling (σ ω)
  have h1 : Tendsto (fun n => ∫ ω, f (ω (ρ n ω + h)) ∂μ) atTop
      (𝓝 (∫ ω, f (ω (σ ω + h)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp
        (hev _ ((hρm n).add_const h))).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => f.norm_coe_le_norm _)
      (Eventually.of_forall fun ω => ?_)
    exact (f.continuous.comp ω.continuous).continuousAt.tendsto.comp
      ((hlim ω).add_const h)
  have h2 : Tendsto (fun n => ∫ ω, g (ω (ρ n ω)) ∂μ) atTop (𝓝 (∫ ω, g (ω (σ ω)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (hgc.measurable.comp (hev _ (hρm n))).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => hgb _)
      (Eventually.of_forall fun ω => ?_)
    exact (hgc.comp ω.continuous).continuousAt.tendsto.comp (hlim ω)
  exact tendsto_nhds_unique (by simpa only [hstep] using h1) h2

/-- The strong Markov property at a finite stopping time. -/
private theorem restart_stoppingTime
    (hmarkov : ∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
      MeasurableSet B → P x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, P (ω s) B ∂(P x))
    (hfeller : ∀ (t : ℝ≥0) (f : Plane →ᵇ ℝ), Continuous fun x => ∫ ω, f (ω t) ∂(P x))
    (x : Plane) (σ : Path → ℝ≥0)
    (hσ : IsStoppingTime pathFiltration fun ω => (σ ω : WithTop ℝ≥0))
    (A : Set Path) (hA : MeasurableSet[hσ.measurableSpace] A) (B : Set Path)
    (hB : MeasurableSet B) :
    P x (A ∩ {ω | shift (σ ω) ω ∈ B}) = ∫⁻ ω in A, P (ω (σ ω)) B ∂(P x) := by
  set Y : Path → Path := fun ω => shift (σ ω) ω with hY
  have hYm : Measurable Y := by
    have h1 : Continuous fun q : ℝ≥0 × Path => ContinuousPath.shift q.1 q.2 :=
      ContinuousPath.continuous_shift
    have hσm : Measurable σ := by
      refine measurable_of_Iic fun c => ?_
      have h2 := pathFiltration.le c _ (hσ c)
      simpa only [WithTop.coe_le_coe, preimage, mem_Iic] using h2
    exact h1.measurable.comp (hσm.prodMk measurable_id)
  -- the stopping times `σ + v`
  have hadd : ∀ v : ℝ≥0, IsStoppingTime pathFiltration
      fun ω => ((σ ω + v : ℝ≥0) : WithTop ℝ≥0) := by
    intro v j
    rcases le_or_gt v j with hvj | hvj
    · have h1 := pathFiltration.mono (tsub_le_self : j - v ≤ j) _ (hσ (j - v))
      have h2 : {ω : Path | ((σ ω + v : ℝ≥0) : WithTop ℝ≥0) ≤ (j : WithTop ℝ≥0)} =
          {ω | (σ ω : WithTop ℝ≥0) ≤ ((j - v : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        rw [mem_ofPred_eq, mem_ofPred_eq, WithTop.coe_le_coe, WithTop.coe_le_coe,
          le_tsub_iff_right hvj]
      rw [h2]
      exact h1
    · have h1 : {ω : Path | ((σ ω + v : ℝ≥0) : WithTop ℝ≥0) ≤ (j : WithTop ℝ≥0)} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω =>
          absurd (le_add_self.trans (WithTop.coe_le_coe.1 hω)) (not_le.2 hvj)
      rw [h1]
      exact @MeasurableSet.empty _ (pathFiltration j)
  have hmono : ∀ t v : ℝ≥0, t ≤ v → (hadd t).measurableSpace ≤ (hadd v).measurableSpace :=
    fun t v htv => IsStoppingTime.measurableSpace_mono (hadd t) (hadd v)
      fun ω => WithTop.coe_le_coe.2 (add_le_add_right htv _)
  have hprog : IsStronglyProgressive pathFiltration (fun (t : ℝ≥0) (ω : Path) => ω t) := by
    refine StronglyAdapted.isStronglyProgressive_of_continuous (fun t => ?_) fun ω => ω.continuous
    exact (measurable_eval_pathFiltration le_rfl).stronglyMeasurable
  have heval : ∀ t : ℝ≥0, Measurable[(hadd t).measurableSpace] fun ω : Path => ω (σ ω + t) :=
    fun t => measurable_stoppedValue hprog (hadd t)
  -- the past of the shifted path is observable at `σ + v`
  have hpast : ∀ v : ℝ≥0, Measurable[(hadd v).measurableSpace, pathFiltration v] Y := by
    intro v
    rw [← generateFrom_cylinders v]
    refine @measurable_generateFrom _ _ (hadd v).measurableSpace _ _ fun D hD => ?_
    obtain ⟨I, E, hI, hE, rfl⟩ := hD
    have h1 : Measurable[(hadd v).measurableSpace] fun (ω : Path) (t : I) => Y ω t :=
      @Measurable.of_eval _ _ _ (hadd v).measurableSpace _ _ fun t =>
        (heval t).mono (hmono t v (hI _ t.2)) le_rfl
    exact h1 hE
  have hA' : ∀ v, MeasurableSet[(hadd v).measurableSpace] A := fun v =>
    IsStoppingTime.measurableSpace_mono hσ (hadd v)
      (fun ω => WithTop.coe_le_coe.2 le_self_add) A hA
  set μ := (P x).restrict A with hμ
  have hμY : OneStep P μ Y := by
    intro v w hvw C hC E hE
    have hC' : MeasurableSet[(hadd v).measurableSpace] (Y ⁻¹' C) := hpast v hC
    have hCa : MeasurableSet (Y ⁻¹' C) := hYm (pathFiltration.le v _ hC)
    have hE' : MeasurableSet {ω : Path | Y ω w ∈ E} :=
      (ContinuousMap.measurable_eval w).comp hYm hE
    have h1 := map_eval_stoppingTime hmarkov hfeller x (fun ω => σ ω + v) (hadd v)
      (Y ⁻¹' C ∩ A) (MeasurableSet.inter hC' (hA' v)) (w - v)
    have h2 := congrArg (fun m : Measure Plane => m E) h1
    have hm : ∀ t : ℝ≥0, Measurable fun ω : Path => ω (σ ω + t) := fun t =>
      (heval t).mono (IsStoppingTime.measurableSpace_le _) le_rfl
    have hsum : ∀ ω : Path, σ ω + v + (w - v) = σ ω + w := fun ω => by
      rw [add_assoc, add_tsub_cancel_of_le hvw]
    simp only [hsum] at h2
    have hem : Measurable fun η : Path => η (w - v) := ContinuousMap.measurable_eval _
    rw [Measure.map_apply (hm w) hE, Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hE) (hm v)] at h2
    rw [hμ, Measure.restrict_apply (hCa.inter hE'), Measure.restrict_restrict hCa,
      inter_right_comm]
    rw [Measure.restrict_apply (s := Y ⁻¹' C ∩ A) (hm w hE), inter_comm] at h2
    refine h2.trans (lintegral_congr fun ω => ?_)
    rw [Kernel.map_apply' _ hem _ hE]
    rfl
  have h := congrArg (fun m : Measure Path => m B)
    (map_eq_comp_of_oneStep (P := P) (μ := μ) hYm hμY (oneStep_of_markov hmarkov))
  have h0m : Measurable fun ω : Path => Y ω 0 := (ContinuousMap.measurable_eval 0).comp hYm
  rw [Measure.map_apply hYm hB, Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (P.measurable_coe hB) h0m, hμ, Measure.restrict_apply (hYm hB),
    inter_comm] at h
  refine h.trans (lintegral_congr fun ω => ?_)
  change P (ω (σ ω + 0)) B = P (ω (σ ω)) B
  rw [add_zero]

end Process

open Process

/-- **The strong Markov property of a Feller family of path laws** (proof of Proposition 12.4). -/
theorem StrongMarkovOfFeller.proof : StrongMarkovOfFeller.Stmt := by
  intro P hP hmarkov hfeller x τ hτ A B hA hB
  have := hP
  set S : ℕ → Set Path := fun K => A ∩ {ω | τ ω ≤ ((K : ℝ≥0) : WithTop ℝ≥0)} with hS
  have hSmono : Monotone S := fun K L hKL ω hω =>
    ⟨hω.1, le_trans (show τ ω ≤ ((K : ℝ≥0) : WithTop ℝ≥0) from hω.2)
      (WithTop.coe_le_coe.2 (Nat.cast_le.2 hKL))⟩
  have hSunion : ⋃ K, S K = A ∩ {ω | τ ω < ⊤} := by
    rw [hS, ← inter_iUnion]
    congr 1
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨K, hK⟩ => hK.trans_lt (WithTop.coe_lt_top _), fun hω => ?_⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω.ne
    obtain ⟨K, hK⟩ := exists_nat_ge t
    exact ⟨K, ht ▸ WithTop.coe_le_coe.2 hK⟩
  set σ : ℕ → Path → ℝ≥0 := fun K ω => (min (τ ω) ((K : ℝ≥0) : WithTop ℝ≥0)).untopD 0
    with hσdef
  have hcoe : ∀ K ω, ((σ K ω : ℝ≥0) : WithTop ℝ≥0) = min (τ ω) ((K : ℝ≥0) : WithTop ℝ≥0) := by
    intro K ω
    have hne : min (τ ω) ((K : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
    simp only [hσdef, ← ht, WithTop.untopD_coe]
  have hσ : ∀ K, IsStoppingTime pathFiltration fun ω => (σ K ω : WithTop ℝ≥0) := by
    intro K
    simp only [hcoe]
    exact hτ.min_const _
  have hSm : ∀ K, MeasurableSet[(hσ K).measurableSpace] (S K) := by
    intro K
    have h1 : MeasurableSet[(hτ.min_const (K : ℝ≥0)).measurableSpace] (S K) := by
      refine (hτ.measurableSet_min_const_iff (S K)).2 ⟨?_, ?_⟩
      · exact MeasurableSet.inter hA (hτ.measurable measurableSet_Iic)
      · exact hA.2 (K : ℝ≥0)
    refine ⟨h1.1, fun i => ?_⟩
    have h2 := h1.2 i
    simpa only [hcoe] using h2
  have hval : ∀ K, ∀ ω ∈ S K, σ K ω = (τ ω).untopD 0 := by
    intro K ω hω
    have h : τ ω ≤ ((K : ℝ≥0) : WithTop ℝ≥0) := hω.2
    change (min (τ ω) ((K : ℝ≥0) : WithTop ℝ≥0)).untopD 0 = (τ ω).untopD 0
    rw [min_eq_left h]
  have hSa : ∀ K, MeasurableSet (S K) := fun K =>
    (hσ K).measurableSpace_le _ (hSm K)
  set C : Set Path := {ω | shift ((τ ω).untopD 0) ω ∈ B} with hC
  have hK : ∀ K, P x (S K ∩ C) = ∫⁻ ω in S K, P (ω ((τ ω).untopD 0)) B ∂(P x) := by
    intro K
    have h1 := restart_stoppingTime hmarkov hfeller x (σ K) (hσ K) (S K) (hSm K) B hB
    have h2 : S K ∩ {ω | shift (σ K ω) ω ∈ B} = S K ∩ C := by
      ext ω
      refine and_congr_right fun hω => ?_
      simp only [hC, mem_ofPred_eq, hval K ω hω]
    rw [h2] at h1
    refine h1.trans (setLIntegral_congr_fun (hSa K) fun ω hω => ?_)
    simp only [hval K ω hω]
  set f : Path → ℝ≥0∞ := fun ω => P (ω ((τ ω).untopD 0)) B with hf
  change P x (A ∩ {ω | τ ω < ⊤} ∩ C) = ∫⁻ ω in A ∩ {ω | τ ω < ⊤}, f ω ∂(P x)
  have hdir : Directed (· ⊆ ·) S := hSmono.directed_le
  rw [← hSunion, iUnion_inter, setLIntegral_iUnion_of_directed f hdir,
    Monotone.measure_iUnion fun K L hKL => inter_subset_inter_left _ (hSmono hKL)]
  exact iSup_congr hK

end PlanarASD
