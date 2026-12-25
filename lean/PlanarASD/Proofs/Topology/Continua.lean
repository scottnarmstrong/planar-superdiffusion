module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Components, continua and chains of closed sets

General topology used in Sections 6-11. No statement here is about the plane.

* A preconnected set that meets a set and its complement meets the frontier (proofs of Lemmas 8.3,
  8.4, 8.5 and 10.2 and of Propositions 3.5 and 3.6).
* Splittings of compact sets along components (§10.2, proof of Proposition 9.2).
* Cutting a continuum between two closed sets (proof of Proposition 9.2).
* Boundary bumping (proof of Proposition 3.5).
* A directed intersection of compact connected sets is connected (proof of Lemma 10.2).
* The pieces of a finite closed cover of a connected set form a connected graph (proofs of
  Propositions 7.1 and 10.1).
-/

public section

open Set Topology

namespace PlanarASD

section Components

variable {X : Type*} [TopologicalSpace X]

/-- A component of a closed set is closed. -/
theorem isClosed_connectedComponentIn_of_isClosed {F : Set X} (hF : IsClosed F) (x : X) :
    IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · rw [← closure_subset_iff_isClosed]
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset F x) hF)
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

variable [LocallyConnectedSpace X]

/-- A point of the closure of a component of an open set, inside the open set, is in it. -/
theorem closure_connectedComponentIn_inter_subset {O : Set X} (hO : IsOpen O) (x : X) :
    closure (connectedComponentIn O x) ∩ O ⊆ connectedComponentIn O x := by
  rintro z ⟨hz, hzO⟩
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz _ (hO.connectedComponentIn (x := z))
    (mem_connectedComponentIn hzO)
  have h1 := connectedComponentIn_eq hw1
  have h2 := connectedComponentIn_eq hw2
  rw [h2, ← h1]
  exact mem_connectedComponentIn hzO

/-- The frontier of a component of an open set misses the open set. -/
theorem frontier_connectedComponentIn_subset_compl {O : Set X} (hO : IsOpen O) (x : X) :
    frontier (connectedComponentIn O x) ⊆ Oᶜ := by
  intro z hz hzO
  rw [hO.connectedComponentIn.frontier_eq] at hz
  exact hz.2 (closure_connectedComponentIn_inter_subset hO x ⟨hz.1, hzO⟩)

end Components

/-- A preconnected set that meets `W` and its complement meets the frontier of `W` (proofs of
Lemmas 8.3, 8.4, 8.5 and 10.2 and of Propositions 3.5 and 3.6). -/
theorem inter_frontier_nonempty {X : Type*} [TopologicalSpace X] {S W : Set X}
    (hS : IsPreconnected S) (h1 : (S ∩ W).Nonempty) (h2 : (S ∩ Wᶜ).Nonempty) :
    (S ∩ frontier W).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : S ⊆ interior W ∪ interior Wᶜ := by
    intro z hz
    by_contra hcon
    rw [mem_union, not_or, interior_compl, mem_compl_iff, not_not] at hcon
    exact (Set.eq_empty_iff_forall_notMem.1 hne z) ⟨hz, hcon.2, hcon.1⟩
  have hd : Disjoint (interior W) (interior Wᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  obtain ⟨a, haS, haW⟩ := h1
  obtain ⟨b, hbS, hbW⟩ := h2
  rcases hS.subset_or_subset isOpen_interior isOpen_interior hd hsub with h | h
  · exact hbW (interior_subset (h hbS))
  · exact (interior_subset (h haS)) haW

section Split

/-- In a compact Hausdorff space two closed sets which no component joins are separated by a
closed and open set. -/
theorem exists_isClopen_of_notMem_connectedComponent {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ a ∈ A, ∀ b ∈ B, b ∉ connectedComponent a) :
    ∃ s : Set Y, IsClopen s ∧ A ⊆ s ∧ Disjoint s B := by
  have step : ∀ a ∈ A, ∃ s : Set Y, IsClopen s ∧ a ∈ s ∧ Disjoint s B := by
    intro a ha
    refine hB.isCompact.induction_on (p := fun T => ∃ s : Set Y, IsClopen s ∧ a ∈ s ∧ Disjoint s T)
      ⟨univ, isClopen_univ, trivial, disjoint_empty _⟩
      (fun S T hST ⟨s, h1, h2, h3⟩ => ⟨s, h1, h2, h3.mono_right hST⟩)
      (fun S T ⟨s, h1, h2, h3⟩ ⟨t, h1', h2', h3'⟩ => ⟨s ∩ t, h1.inter h1', ⟨h2, h2'⟩,
        disjoint_union_right.2 ⟨h3.mono_left inter_subset_left, h3'.mono_left inter_subset_right⟩⟩)
      (fun b hb => ?_)
    have h1 := h a ha b hb
    rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at h1
    push Not at h1
    obtain ⟨⟨s, hs, has⟩, hbs⟩ := h1
    exact ⟨sᶜ, mem_nhdsWithin_of_mem_nhds (hs.compl.isOpen.mem_nhds hbs), s, hs, has,
      disjoint_compl_right⟩
  refine hA.isCompact.induction_on (p := fun S => ∃ s : Set Y, IsClopen s ∧ S ⊆ s ∧ Disjoint s B)
    ⟨∅, isClopen_empty, Subset.rfl, empty_disjoint _⟩
    (fun S T hST ⟨s, h1, h2, h3⟩ => ⟨s, h1, hST.trans h2, h3⟩)
    (fun S T ⟨s, h1, h2, h3⟩ ⟨t, h1', h2', h3'⟩ => ⟨s ∪ t, h1.union h1',
      union_subset_union h2 h2', disjoint_union_left.2 ⟨h3, h3'⟩⟩) (fun a ha => ?_)
  obtain ⟨s, h1, h2, h3⟩ := step a ha
  exact ⟨s, mem_nhdsWithin_of_mem_nhds (h1.isOpen.mem_nhds h2), s, h1, Subset.rfl, h3⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Splitting.** If no component of the compact set `M` meets both closed sets `A`, `B`, then
`M` is the union of two disjoint compact sets which contain `M ∩ A` and `M ∩ B`. -/
theorem exists_compact_split {M A B : Set X} (hM : IsCompact M) (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ a ∈ M ∩ A, (connectedComponentIn M a ∩ B) = ∅) :
    ∃ P Q : Set X, IsCompact P ∧ IsCompact Q ∧ Disjoint P Q ∧ P ∪ Q = M ∧ M ∩ A ⊆ P ∧
      M ∩ B ⊆ Q := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨s, hs, hAs, hsB⟩ := exists_isClopen_of_notMem_connectedComponent (Y := M)
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) (by
      intro a ha b hb hab
      refine (eq_empty_iff_forall_notMem.1 (h a ⟨a.2, ha⟩)) b ⟨?_, hb⟩
      rw [connectedComponentIn_eq_image a.2]
      exact ⟨b, hab, rfl⟩)
  refine ⟨(↑) '' s, (↑) '' sᶜ, hs.1.isCompact.image continuous_subtype_val,
    hs.compl.1.isCompact.image continuous_subtype_val, ?_, ?_, ?_, ?_⟩
  · exact (disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right
  · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  · rintro x ⟨hx, hxA⟩; exact ⟨⟨x, hx⟩, hAs hxA, rfl⟩
  · rintro x ⟨hx, hxB⟩; exact ⟨⟨x, hx⟩, fun hxs => disjoint_left.1 hsB hxs hxB, rfl⟩

/-- Two points in different components of a compact set are separated by a splitting of it
(§10.2, "in a compact set a connected component is the intersection of the relatively open and
closed sets that contain it"). -/
theorem exists_compact_split_of_notMem_connectedComponentIn {E : Set X} (hE : IsCompact E)
    {x y : X} (hx : x ∈ E) (hy : y ∈ E) (hxy : y ∉ connectedComponentIn E x) :
    ∃ P Q : Set X, IsCompact P ∧ IsCompact Q ∧ Disjoint P Q ∧ P ∪ Q = E ∧ x ∈ P ∧ y ∈ Q := by
  obtain ⟨P, Q, hP, hQ, hPQ, hPQE, hxP, hyQ⟩ :=
    exists_compact_split hE (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (by
      rintro a ⟨-, rfl⟩
      exact eq_empty_iff_forall_notMem.2 fun z ⟨hz, hzy⟩ => hxy (hzy ▸ hz))
  exact ⟨P, Q, hP, hQ, hPQ, hPQE, hxP ⟨hx, rfl⟩, hyQ ⟨hy, rfl⟩⟩

/-- **Cutting** (replaces "last point in `S`, first point in `S'`", proof of Proposition 9.2): a
compact connected set which meets two disjoint closed sets contains a compact connected set which
meets both and does not meet their interiors. -/
theorem exists_cut {Γ S S' : Set X} (hΓ : IsCompact Γ) (hΓc : IsPreconnected Γ) (hS : IsClosed S)
    (hS' : IsClosed S') (hSS' : Disjoint S S') (h : (Γ ∩ S).Nonempty) (h' : (Γ ∩ S').Nonempty) :
    ∃ γ ⊆ Γ, IsCompact γ ∧ IsConnected γ ∧ Disjoint γ (interior S) ∧ Disjoint γ (interior S') ∧
      (γ ∩ S).Nonempty ∧ (γ ∩ S').Nonempty := by
  set M := Γ \ (interior S ∪ interior S') with hMdef
  have hM : IsCompact M := hΓ.diff (isOpen_interior.union isOpen_interior)
  by_cases hex : ∃ a ∈ M ∩ S, (connectedComponentIn M a ∩ S').Nonempty
  · obtain ⟨a, ha, ha'⟩ := hex
    have hsub := connectedComponentIn_subset M a
    refine ⟨connectedComponentIn M a, hsub.trans sdiff_subset, ?_,
      isConnected_connectedComponentIn_iff.2 ha.1, ?_, ?_,
      ⟨a, mem_connectedComponentIn ha.1, ha.2⟩, ha'⟩
    · exact hM.of_isClosed_subset (isClosed_connectedComponentIn_of_isClosed hM.isClosed a) hsub
    · exact disjoint_left.2 fun z hz hz' => (hsub hz).2 (Or.inl hz')
    · exact disjoint_left.2 fun z hz hz' => (hsub hz).2 (Or.inr hz')
  push Not at hex
  obtain ⟨P, Q, hP, hQ, hPQ, hPQM, hAP, hBQ⟩ := exists_compact_split hM hS hS' hex
  have hcov : Γ ⊆ (P ∪ Γ ∩ S) ∪ (Q ∪ Γ ∩ S') := by
    intro z hz
    by_cases hzM : z ∈ M
    · rw [← hPQM] at hzM
      rcases hzM with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · have : z ∈ interior S ∪ interior S' := by
        by_contra hcon; exact hzM ⟨hz, hcon⟩
      rcases this with h | h
      · exact Or.inl (Or.inr ⟨hz, interior_subset h⟩)
      · exact Or.inr (Or.inr ⟨hz, interior_subset h⟩)
  have hPM : P ⊆ M := hPQM ▸ subset_union_left
  have hQM : Q ⊆ M := hPQM ▸ subset_union_right
  obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hΓc _ _
    (hP.isClosed.union (hΓ.isClosed.inter hS)) (hQ.isClosed.union (hΓ.isClosed.inter hS')) hcov
    (h.mono fun z hz => ⟨hz.1, Or.inr hz⟩) (h'.mono fun z hz => ⟨hz.1, Or.inr hz⟩)
  exfalso
  rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
  · exact disjoint_left.1 hPQ h1 h2
  · exact disjoint_left.1 hPQ h1 (hBQ ⟨hPM h1, h2.2⟩)
  · exact disjoint_left.1 hPQ (hAP ⟨hQM h2, h1.2⟩) h2
  · exact disjoint_left.1 hSS' h1.2 h2.2

/-- **Boundary bumping**: a component of `Γ ∩ F` reaches the frontier of `F`, unless
`Γ ⊆ F` (proof of Proposition 3.5). -/
theorem component_meets_frontier {Γ F : Set X} (hΓ : IsCompact Γ) (hΓc : IsPreconnected Γ)
    (hF : IsClosed F) (hΓF : ¬ Γ ⊆ F) {x : X} (hx : x ∈ Γ ∩ F) :
    (connectedComponentIn (Γ ∩ F) x ∩ frontier F).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨P, Q, hP, hQ, hPQ, hPQM, hAP, hBQ⟩ := exists_compact_split (hΓ.inter_right hF)
    (isClosed_singleton (x := x)) (isClosed_frontier (s := F)) (by
      rintro a ⟨-, rfl⟩; exact hne)
  have hPM : P ⊆ Γ ∩ F := hPQM ▸ subset_union_left
  apply hΓF
  have hcl : IsClosed (Q ∪ Γ \ interior F) :=
    hQ.isClosed.union (hΓ.diff isOpen_interior).isClosed
  have hcov : Γ ⊆ P ∪ (Q ∪ Γ \ interior F) := by
    intro z hz
    by_cases hzF : z ∈ interior F
    · have : z ∈ P ∪ Q := hPQM ▸ ⟨hz, interior_subset hzF⟩
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hz, hzF⟩)
  have hdis : Disjoint P (Q ∪ Γ \ interior F) := by
    refine disjoint_union_right.2 ⟨hPQ, disjoint_left.2 fun z hz hz' => ?_⟩
    refine disjoint_left.1 hPQ hz (hBQ ⟨hPM hz, ?_⟩)
    rw [hF.frontier_eq]; exact ⟨(hPM hz).2, hz'.2⟩
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hΓc) _ _ hP.isClosed hcl hcov
    (by rw [disjoint_iff_inter_eq_empty.1 hdis, inter_empty]) with h | h
  · exact h.trans (hPM.trans inter_subset_right)
  · exact absurd (h hx.1) (disjoint_left.1 hdis (hAP ⟨hx, rfl⟩))

end Split

/-- A directed intersection of compact connected sets is connected (proof of Lemma 10.2). -/
theorem isPreconnected_iInter_of_directed {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormalSpace X] [Nonempty ι] {K : ι → Set X} (hd : Directed (· ⊇ ·) K)
    (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) : IsPreconnected (⋂ i, K i) := by
  have hcl : IsClosed (⋂ i, K i) := isClosed_iInter fun i => (hK i).isClosed
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hcl]
  intro P Q hP hQ hsub hPQ
  obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ := normal_separation hP hQ hPQ
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact hd hK (U := U ∪ V)
    ((hU.union hV).mem_nhdsSet.2 (hsub.trans (union_subset_union hPU hQV)))
  rcases (hKc i).subset_or_subset hU hV hUV hi with h | h
  · left; intro x hx
    exact (hsub hx).resolve_right fun hxQ => disjoint_left.1 hUV (h (mem_iInter.1 hx i)) (hQV hxQ)
  · right; intro x hx
    exact (hsub hx).resolve_left fun hxP => disjoint_left.1 hUV (hPU hxP) (h (mem_iInter.1 hx i))

/-- **Chains of cells**: a connected set covered by finitely many closed sets, each of which it
meets, has a connected intersection graph (proofs of Propositions 7.1 and 10.1). -/
theorem reflTransGen_of_closed_cover {X ι : Type*} [TopologicalSpace X] {Γ : Set X}
    (hΓ : IsPreconnected Γ) (t : Finset ι) (q : ι → Set X) (hq : ∀ i ∈ t, IsClosed (q i))
    (hcov : Γ ⊆ ⋃ i ∈ t, q i) (hmeet : ∀ i ∈ t, (Γ ∩ q i).Nonempty) :
    ∀ i ∈ t, ∀ j ∈ t, Relation.ReflTransGen
      (fun i j => i ∈ t ∧ j ∈ t ∧ (Γ ∩ q i ∩ q j).Nonempty) i j := by
  classical
  intro i hi j hj
  by_contra hij
  let r := fun i j => i ∈ t ∧ j ∈ t ∧ (Γ ∩ q i ∩ q j).Nonempty
  let t₁ := t.filter fun k => Relation.ReflTransGen r i k
  let t₂ := t.filter fun k => ¬ Relation.ReflTransGen r i k
  have hcl : ∀ s : Finset ι, s ⊆ t → IsClosed (⋃ k ∈ s, q k) := fun s hs =>
    isClosed_biUnion_finset fun k hk => hq k (hs hk)
  obtain ⟨a, haq⟩ := hmeet i hi
  obtain ⟨b, hbq⟩ := hmeet j hj
  obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hΓ _ _
    (hcl t₁ (Finset.filter_subset _ _)) (hcl t₂ (Finset.filter_subset _ _))
    (fun z hz => by
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 (hcov hz)
      by_cases h : Relation.ReflTransGen r i k
      · exact Or.inl (mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk, h⟩, hzk⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk, h⟩, hzk⟩))
    ⟨a, haq.1, mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, .refl⟩, haq.2⟩⟩
    ⟨b, hbq.1, mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨hj, hij⟩, hbq.2⟩⟩
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz1
  obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz2
  rw [Finset.mem_filter] at hk hl
  exact hl.2 (hk.2.tail ⟨hk.1, hl.1, z, ⟨hz, hzk⟩, hzl⟩)

end PlanarASD
