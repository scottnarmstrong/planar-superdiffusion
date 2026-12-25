module

public import PlanarASD.Statements.Crossings.Depth
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import PlanarASD.Proofs.Topology.SeparationProofs
import PlanarASD.Proofs.Topology.Thresholds

/-! # The shallow functions form a Borel set

Proof of `ShallowMeasurable.Stmt`, proof of Proposition 6.2. The pairs (function, height) are the
difference of two open sets, hence a countable union of closed sets with bounded heights, and the
projections of these are closed. -/

public section

open MeasureTheory Set Topology

namespace PlanarASD

/-- In the space `B`, a point lies in the component of `u` in `{f > b}` if and only if a path in
`B ∩ {f > b}` leads to it. -/
private theorem mem_component_iff {B : Set Plane} (hB : IsRegion B) (f : C(Plane, ℝ)) (b : ℝ)
    (u x : B) : x ∈ connectedComponentIn {y : B | b < f y.1} u ↔
      JoinedIn (B ∩ {z | b < f z}) u.1 x.1 := by
  have hO : IsOpen {y : B | b < f y.1} := isOpen_lt continuous_const (by fun_prop)
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (RegionSpaces.proof.1 B hB).2 _ hO u x h
    exact ⟨c.map continuous_subtype_val, fun t =>
      ⟨(c t).2, (connectedComponentIn_subset _ _ (hc t) : c t ∈ {y : B | b < f y.1})⟩⟩
  · rintro ⟨c, hc⟩
    let c' : unitInterval → B := fun t => ⟨c t, (hc t).1⟩
    have hc' : Continuous c' := c.continuous.subtype_mk _
    have h := (isPreconnected_range hc').subset_connectedComponentIn (F := {y : B | b < f y.1})
      (x := u) ⟨0, Subtype.ext c.source⟩ (range_subset_iff.2 fun t => (hc t).2)
    exact h ⟨1, Subtype.ext c.target⟩

/-- The projection of the difference of two open sets along the real axis is a Borel set. -/
private theorem measurableSet_projection {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] {U W : Set (X × ℝ)}
    (hU : IsOpen U) (hW : IsOpen W) : MeasurableSet {x | ∃ b, (x, b) ∈ U ∧ (x, b) ∉ W} := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  have key : {x | ∃ b, (x, b) ∈ U ∧ (x, b) ∉ W} =
      ⋃ (n : ℕ) (m : ℕ), Prod.fst '' (F n ∩ Wᶜ ∩ (univ ×ˢ Icc (-m : ℝ) m)) := by
    ext x
    simp only [← hFU, mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨b, ⟨n, hn⟩, hb⟩
      obtain ⟨m, hm⟩ := exists_nat_ge |b|
      exact ⟨n, m, b, ⟨hn, hb⟩, mem_univ _, abs_le.1 hm⟩
    · rintro ⟨n, m, b, ⟨hn, hb⟩, -⟩
      exact ⟨b, ⟨n, hn⟩, hb⟩
  rw [key]
  refine .iUnion fun n => .iUnion fun m => IsClosed.measurableSet ?_
  have hc : IsClosed (F n ∩ Wᶜ) := (hF n).inter hW.isClosed_compl
  have himg : Prod.fst '' (F n ∩ Wᶜ ∩ (univ ×ˢ Icc (-m : ℝ) m)) =
      Prod.fst '' ((fun p : X × Icc (-m : ℝ) m => (p.1, p.2.1)) ⁻¹' (F n ∩ Wᶜ)) := by
    ext x
    constructor
    · rintro ⟨⟨y, b⟩, ⟨h, -, hb⟩, rfl⟩
      exact ⟨(y, ⟨b, hb⟩), h, rfl⟩
    · rintro ⟨⟨y, b⟩, h, rfl⟩
      exact ⟨(y, b.1), ⟨h, mem_univ _, b.2⟩, rfl⟩
  rw [himg]
  exact isClosedMap_fst_of_compactSpace _ (hc.preimage (by fun_prop))

/-- **Step `u.shallowborel`**, proof of Proposition 6.2. -/
theorem ShallowMeasurable.proof : ShallowMeasurable.Stmt := by
  intro B hB V u v θ _
  have hU : ∀ x : B, IsOpen {p : C(Plane, ℝ) × ℝ | JoinedIn (B ∩ {z | p.2 < p.1 z}) u.1 x.1} := by
    intro x
    simpa using PathEventsOpen.proof B {u.1} {x.1}
  have hW : IsOpen (⋃ x ∈ V, {p : C(Plane, ℝ) × ℝ | JoinedIn (B ∩ {z | p.2 < p.1 z}) u.1 x.1} ∩
      {p | p.2 + θ < p.1 x.1}) := by
    refine isOpen_biUnion fun x _ => (hU x).inter (isOpen_lt (by fun_prop) ?_)
    exact (continuous_eval_const x.1).comp continuous_fst
  convert measurableSet_projection (hU v) hW using 1
  ext f
  simp only [IsShallow, mem_ofPred_eq, mem_component_iff hB, mem_iUnion, mem_inter_iff, not_exists,
    not_and, not_lt, exists_prop]
  exact exists_congr fun b => and_congr_right fun _ =>
    ⟨fun h x hx hj => h x ⟨hj, hx⟩, fun h x hx => h x hx.2 hx.1⟩

end PlanarASD
