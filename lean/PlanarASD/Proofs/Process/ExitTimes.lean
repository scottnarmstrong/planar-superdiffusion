module

public import PlanarASD.Defs.Exit
import PlanarASD.Proofs.Process.PathSpace

/-!
# Exit times of continuous paths

Tools for §12.1 and the proof of Proposition 12.4: for an open `U` the event
`stays U t = {t < τ_U}` is open and observable at time `t`, `τ_U` is a measurable stopping time,
a finite exit happens at a first time outside `U`, and the squares exhaust the paths.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PlanarASD

variable {U V : Set Plane} {t : ℝ≥0} {ω : Path}

/-- `{t < τ_U}` is open in the path space. -/
theorem isOpen_stays (hU : IsOpen U) (t : ℝ≥0) : IsOpen (stays U t) := by
  have h : stays U t = {ω : Path | MapsTo ω (Icc 0 t) U} := by
    ext ω
    exact ⟨fun h s hs => h s hs.2, fun h s hs => h ⟨bot_le, hs⟩⟩
  rw [h]
  exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU

theorem measurableSet_stays (hU : IsOpen U) (t : ℝ≥0) : MeasurableSet (stays U t) :=
  (isOpen_stays hU t).measurableSet

theorem stays_anti_time (U : Set Plane) : Antitone (stays U) :=
  fun _ _ h _ hω s hs => hω s (hs.trans h)

theorem stays_mono (h : U ⊆ V) (t : ℝ≥0) : stays U t ⊆ stays V t :=
  fun _ hω s hs => h (hω s hs)

/-- The exit time is at most every time at which the path is outside `U`. -/
theorem exitTime_le_of_notMem (h : ω t ∉ U) : exitTime U ω ≤ t :=
  iInf₂_le t h

theorem exitTime_eq_top_iff : exitTime U ω = ⊤ ↔ ∀ t, ω t ∈ U := by
  simp [exitTime]

/-- The first exit: at a finite exit time the path is outside the open set `U`. -/
theorem notMem_of_exitTime_eq (hU : IsOpen U) (h : exitTime U ω = t) : ω t ∉ U := by
  set S : Set ℝ≥0 := {s | ω s ∉ U} with hS
  have hSc : IsClosed S := hU.isClosed_compl.preimage ω.continuous
  have hne : S.Nonempty := by
    by_contra hne
    have h1 : exitTime U ω = ⊤ := exitTime_eq_top_iff.2 fun s => by
      by_contra hs
      exact hne ⟨s, hs⟩
    exact ENNReal.coe_ne_top (h.symm.trans h1)
  have hmem : sInf S ∈ S := hSc.csInf_mem hne (OrderBot.bddBelow S)
  have heq : exitTime U ω = (sInf S : ℝ≥0) := by
    rw [ENNReal.coe_sInf hne]
    rfl
  rw [heq, ENNReal.coe_inj] at h
  exact h ▸ hmem

/-- For an open set, `t < τ_U` is the event that the path stays in `U` up to time `t`. -/
theorem lt_exitTime_iff (hU : IsOpen U) : (t : ℝ≥0∞) < exitTime U ω ↔ ω ∈ stays U t := by
  constructor
  · intro h s hs
    by_contra hsU
    exact absurd h (not_lt.2 ((exitTime_le_of_notMem hsU).trans (ENNReal.coe_le_coe.2 hs)))
  · intro h
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨s, hs, hst⟩ := ENNReal.le_coe_iff.1 hle
    exact notMem_of_exitTime_eq hU hs (h s hst)

theorem exitTime_le_iff (hU : IsOpen U) : exitTime U ω ≤ t ↔ ω ∉ stays U t := by
  rw [← lt_exitTime_iff hU, not_lt]

/-- `{t < τ_U}` is observable at time `t`. -/
theorem measurableSet_stays_pathFiltration (hU : IsOpen U) (t : ℝ≥0) :
    MeasurableSet[pathFiltration t] (stays U t) := by
  -- it is the preimage of the open set of paths under the path stopped at `t`
  set Φ : Path → Path := fun ω => ω.comp ⟨fun s => min s t, by fun_prop⟩ with hΦ
  have h : stays U t = Φ ⁻¹' stays U t := by
    ext ω
    refine forall₂_congr fun s hs => ?_
    change ω s ∈ U ↔ ω (min s t) ∈ U
    rw [min_eq_left hs]
  have hm : Measurable[pathFiltration t, borel Path] Φ := by
    have h1 : ∀ s : ℝ≥0, Measurable[pathFiltration t] fun ω : Path => Φ ω s :=
      fun s => Process.measurable_eval_pathFiltration (min_le_right s t)
    refine Measurable.of_comap_le ?_
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_le fun s => ?_
    rw [← BorelSpace.measurable_eq (α := Plane)]
    exact (h1 s).comap_le
  rw [h]
  exact hm (measurableSet_stays hU t)

theorem measurable_exitTime (hU : IsOpen U) : Measurable (exitTime U) := by
  refine measurable_of_Iic fun c => ?_
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp only [Iic_top, preimage_univ, MeasurableSet.univ]
  lift c to ℝ≥0 using hc
  have h : exitTime U ⁻¹' Iic (c : ℝ≥0∞) = (stays U c)ᶜ := by
    ext ω
    exact exitTime_le_iff hU
  rw [h]
  exact (measurableSet_stays hU c).compl

/-- Every path stays in some square up to time `t`: the squares exhaust the path space. -/
theorem iUnion_stays_openSquare (t : ℝ≥0) : ⋃ n : ℕ, stays (openSquare 0 n) t = univ := by
  refine eq_univ_of_forall fun ω => ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    ω.continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
  refine mem_iUnion.2 ⟨n, fun s hs i => ?_⟩
  have h1 : |ω s i| ≤ C := (PiLp.norm_apply_le (ω s) i).trans (hC s ⟨bot_le, hs⟩)
  rw [PiLp.zero_apply, sub_zero]
  linarith

end PlanarASD
