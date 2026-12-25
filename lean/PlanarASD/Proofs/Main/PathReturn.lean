module

public import PlanarASD.Defs.Particle
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.CompactOpen

/-! The inequality (3.18), §3.4, for one family of laws. The paper stops the particle at
its first return and uses the strong Markov property. Here the first return is taken in a finite set
of times, where the Markov property at fixed times is enough, and the finite sets increase to a
dense set. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- The paths that stay in the closed disk of radius `ρ` up to time `h`. -/
@[expose] def staysNear (h : ℝ≥0) (ρ : ℝ) : Set Path := {x | ∀ s ≤ h, ‖x s‖ ≤ ρ}

theorem measurableSet_staysNear (h : ℝ≥0) (ρ : ℝ) : MeasurableSet (staysNear h ρ) := by
  have : IsClosed (staysNear h ρ) := by
    simp only [staysNear, ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  exact this.measurableSet

theorem measurableSet_near (ρ : ℝ) :
    MeasurableSet {p : ℝ × Path | ‖p.2 p.1.toNNReal‖ ≤ ρ} := by
  have h : Continuous fun p : ℝ × Path => ‖p.2 p.1.toNNReal‖ := by fun_prop
  exact measurableSet_le h.measurable measurable_const

/-- The time that a path spends in the disk during `[T,4T]`. -/
noncomputable def timeNear (T : ℝ≥0) (ρ : ℝ) (x : Path) : ℝ≥0∞ :=
  volume.restrict (Icc (T : ℝ) (4 * T)) {s | ‖x s.toNNReal‖ ≤ ρ}

theorem lintegral_timeNear (μ : Measure Path) [IsProbabilityMeasure μ] (T : ℝ≥0) (ρ : ℝ) :
    ∫⁻ x, timeNear T ρ x ∂μ = ∫⁻ s in Icc (T : ℝ) (4 * T), μ {x | ‖x s.toNNReal‖ ≤ ρ} := by
  have h1 := Measure.prod_apply (μ := volume.restrict (Icc (T : ℝ) (4 * T))) (ν := μ)
    (measurableSet_near ρ)
  have h2 := Measure.prod_apply_symm (μ := volume.restrict (Icc (T : ℝ) (4 * T))) (ν := μ)
    (measurableSet_near ρ)
  exact h2.symm.trans h1

/-- A path that stays near for the time `h` after the time `s ∈ [T,2T]` has spent this time there.
-/
theorem le_timeNear {T h s : ℝ≥0} (hh : h ≤ 2 * T) (hs : s ∈ Icc T (2 * T)) {ρ : ℝ} {x : Path}
    (hx : shift s x ∈ staysNear h ρ) : (h : ℝ≥0∞) ≤ timeNear T ρ x := by
  have hs1 : (T : ℝ) ≤ s := hs.1
  have hs2 : (s : ℝ) ≤ 2 * T := by exact_mod_cast hs.2
  have hh' : (h : ℝ) ≤ 2 * T := by exact_mod_cast hh
  have hsub : Icc (s : ℝ) (s + h) ⊆ {u | ‖x u.toNNReal‖ ≤ ρ} ∩ Icc (T : ℝ) (4 * T) := by
    intro u hu
    refine ⟨?_, hs1.trans hu.1, by linarith [hu.2]⟩
    have hu0 : (0 : ℝ) ≤ u - s := by linarith [hu.1]
    have h1 := hx (u - s).toNNReal (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; linarith [hu.2])
    have h2 : s + (u - s).toNNReal = u.toNNReal := by
      rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ hu0,
        Real.coe_toNNReal _ (s.2.trans hu.1)]
      ring
    change ‖x (s + (u - s).toNNReal)‖ ≤ ρ at h1
    rwa [h2] at h1
  calc (h : ℝ≥0∞) = volume (Icc (s : ℝ) (s + h)) := by rw [Real.volume_Icc]; simp
    _ ≤ volume ({u | ‖x u.toNNReal‖ ≤ ρ} ∩ Icc (T : ℝ) (4 * T)) := measure_mono hsub
    _ ≤ _ := Measure.le_restrict_apply _ _

variable {L : Kernel Plane Path}

/-- (3.18) for returns at the times of a finite set `F`. -/
theorem return_finset
    (hM : ∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
      MeasurableSet B → L x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, L (ω s) B ∂(L x))
    {T h : ℝ≥0} (hh : h ≤ 2 * T) {D ρ : ℝ}
    (hstay : ∀ y : Plane, ‖y‖ < D → 2⁻¹ ≤ L y (staysNear h ρ)) (F : Finset ℝ≥0)
    (hF : ∀ s ∈ F, s ∈ Icc T (2 * T)) :
    h * (2⁻¹ * L 0 {x | ∃ s ∈ F, ‖x s‖ < D}) ≤ ∫⁻ x, timeNear T ρ x ∂(L 0) := by
  let A : ℝ≥0 → Set Path := fun s => {x | ‖x s‖ < D ∧ ∀ u ∈ F, u < s → D ≤ ‖x u‖}
  have hev : ∀ {u s : ℝ≥0}, u ≤ s → Measurable[pathFiltration s] fun x : Path => ‖x u‖ := by
    intro u s hus
    have h1 : Measurable[MeasurableSpace.comap (fun x : Path => x u) inferInstance]
        fun x : Path => x u := comap_measurable _
    exact measurable_norm.comp (h1.mono (le_iSup₂_of_le u hus le_rfl) le_rfl)
  have hAs : ∀ s, MeasurableSet[pathFiltration s] (A s) := by
    intro s
    have h2 : A s = {x : Path | ‖x s‖ < D} ∩ ⋂ u ∈ F, ⋂ _ : u < s, {x : Path | D ≤ ‖x u‖} := by
      ext x; simp [A]
    rw [h2]
    refine MeasurableSet.inter (measurableSet_lt (hev le_rfl) measurable_const) ?_
    exact Finset.measurableSet_biInter _ fun u _ => MeasurableSet.iInter fun hu =>
      measurableSet_le measurable_const (hev hu.le)
  have hA : ∀ s, MeasurableSet (A s) := fun s => (pathFiltration.le s) _ (hAs s)
  have hU : {x : Path | ∃ s ∈ F, ‖x s‖ < D} = ⋃ s ∈ F, A s := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, A]
    constructor
    · rintro ⟨s, hs, hx⟩
      obtain ⟨m, hm, hmin⟩ := (F.filter fun s => ‖x s‖ < D).exists_minimal
        ⟨s, Finset.mem_filter.2 ⟨hs, hx⟩⟩
      rw [Finset.mem_filter] at hm
      refine ⟨m, hm.1, hm.2, fun u hu hum => ?_⟩
      by_contra hlt
      exact absurd (hmin (Finset.mem_filter.2 ⟨hu, not_le.1 hlt⟩) hum.le) (not_le.2 hum)
    · rintro ⟨s, hs, hx, -⟩
      exact ⟨s, hs, hx⟩
  have hdisj : Set.PairwiseDisjoint (F : Set ℝ≥0) A := by
    intro s hs u hu hsu
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases lt_or_gt_of_ne hsu with hlt | hlt
    · exact absurd h1 (not_lt.2 (h4 s hs hlt))
    · exact absurd h3 (not_lt.2 (h2 u hu hlt))
  have one : ∀ s ∈ F, h * (2⁻¹ * L 0 (A s)) ≤ ∫⁻ x in A s, timeNear T ρ x ∂(L 0) := by
    intro s hs
    have hB := measurableSet_staysNear h ρ
    have hsm : Measurable (shift s) := by
      have : Continuous (shift s) := by unfold shift; fun_prop
      exact this.measurable
    calc h * (2⁻¹ * L 0 (A s)) = h * ∫⁻ _ in A s, 2⁻¹ ∂(L 0) := by rw [setLIntegral_const]
      _ ≤ h * ∫⁻ x in A s, L (x s) (staysNear h ρ) ∂(L 0) := by
          gcongr h * ?_
          exact setLIntegral_mono' (hA s) fun x hx => hstay _ hx.1
      _ = h * L 0 (A s ∩ shift s ⁻¹' staysNear h ρ) := by rw [hM 0 s _ _ (hAs s) hB]
      _ = ∫⁻ _ in A s ∩ shift s ⁻¹' staysNear h ρ, h ∂(L 0) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in A s ∩ shift s ⁻¹' staysNear h ρ, timeNear T ρ x ∂(L 0) :=
          setLIntegral_mono' ((hA s).inter (hsm hB)) fun x hx => le_timeNear hh (hF s hs) hx.2
      _ ≤ _ := lintegral_mono_set inter_subset_left
  calc h * (2⁻¹ * L 0 {x | ∃ s ∈ F, ‖x s‖ < D}) = ∑ s ∈ F, h * (2⁻¹ * L 0 (A s)) := by
        rw [hU, measure_biUnion_finset hdisj fun s _ => hA s, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ s ∈ F, ∫⁻ x in A s, timeNear T ρ x ∂(L 0) := Finset.sum_le_sum one
    _ = ∫⁻ x in ⋃ s ∈ F, A s, timeNear T ρ x ∂(L 0) :=
        (lintegral_biUnion_finset hdisj (fun s _ => hA s) _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **(3.18)**, §3.4: if a particle that starts in the disk of radius `D` stays in the
disk of radius `ρ` up to time `h` with probability at least one half, then the probability of a
visit to the first disk during `[T,2T]` is bounded by the time spent in the second one during
`[T,4T]`. -/
theorem return_bound [IsMarkovKernel L]
    (hM : ∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
      MeasurableSet B → L x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, L (ω s) B ∂(L x))
    {T h : ℝ≥0} (hT : 0 < T) (hh : h ≤ 2 * T) {D ρ : ℝ}
    (hstay : ∀ y : Plane, ‖y‖ < D → 2⁻¹ ≤ L y (staysNear h ρ)) :
    h * (2⁻¹ * L 0 {x | ∃ s ∈ Icc T (2 * T), ‖x s‖ < D}) ≤
      ∫⁻ s in Icc (T : ℝ) (4 * T), L 0 {x | ‖x s.toNNReal‖ ≤ ρ} := by
  classical
  rw [← lintegral_timeNear]
  let F : ℕ → Finset ℝ≥0 := fun n =>
    ((Finset.range n).image (TopologicalSpace.denseSeq ℝ≥0)).filter (· ∈ Icc T (2 * T))
  have hsub : {x : Path | ∃ s ∈ Icc T (2 * T), ‖x s‖ < D} ⊆
      ⋃ n, {x : Path | ∃ s ∈ F n, ‖x s‖ < D} := by
    rintro x ⟨s, hs, hx⟩
    have hlt : T < 2 * T := by rw [two_mul]; exact lt_add_of_pos_left _ hT
    have hs' : s ∈ closure (Ioo T (2 * T)) := by rwa [closure_Ioo hlt.ne]
    have hO : IsOpen {u : ℝ≥0 | ‖x u‖ < D} := isOpen_lt (by fun_prop) continuous_const
    obtain ⟨_, ⟨h1, h2⟩, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _
      (hO.inter isOpen_Ioo) (mem_closure_iff.1 hs' _ hO hx)
    refine mem_iUnion.2 ⟨n + 1, _, ?_, h1⟩
    simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    exact ⟨⟨n, by omega, rfl⟩, Ioo_subset_Icc_self h2⟩
  have hmono : Monotone fun n => {x : Path | ∃ s ∈ F n, ‖x s‖ < D} := by
    intro m n hmn x ⟨s, hs, hx⟩
    refine ⟨s, ?_, hx⟩
    simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hs ⊢
    obtain ⟨⟨a, ha, rfl⟩, h⟩ := hs
    exact ⟨⟨a, by omega, rfl⟩, h⟩
  calc h * (2⁻¹ * L 0 {x | ∃ s ∈ Icc T (2 * T), ‖x s‖ < D})
      ≤ h * (2⁻¹ * L 0 (⋃ n, {x : Path | ∃ s ∈ F n, ‖x s‖ < D})) := by gcongr
    _ = ⨆ n, h * (2⁻¹ * L 0 {x : Path | ∃ s ∈ F n, ‖x s‖ < D}) := by
        rw [hmono.measure_iUnion, ENNReal.mul_iSup, ENNReal.mul_iSup]
    _ ≤ _ := iSup_le fun n => return_finset hM hh hstay (F n) fun s hs => (Finset.mem_filter.1 hs).2

end PlanarASD
