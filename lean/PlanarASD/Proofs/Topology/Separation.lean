module

public import PlanarASD.Proofs.Topology.Unicoherence
public import PlanarASD.Proofs.Topology.Continua
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# Separation in unicoherent spaces, and Poincaré-Miranda

The planar separation theorems, all from unicoherence
(`PlanarASD.isPreconnected_inter_of_union_eq_univ`). They hold in every simply connected, locally
path connected, normal space, so in the plane and in a closed rectangle or square `B`.

* `isPreconnected_frontier_component`: the frontier of a component of the complement of a closed
  connected set is connected (proof of Lemma 8.3 in the plane, proof of Lemma 10.2 in `B`).
* `exists_component_separates`: a closed set that separates two points has a component that
  separates them (proof of Proposition 7.1, proof of Corollary 1.1, §10.2).
* `exists_connected_separating_components`: two components of a compact set are separated by a
  continuum that misses the set (§10.2).
* `poincare_miranda`: the Poincaré-Miranda theorem on the unit square, used for the order of
  disjoint curves (Lemma 9.4).
* `isConnected_exterior`: the closed exterior of a disk is connected (proof of Lemma 8.3).
-/

public section

open Set Topology

namespace PlanarASD

section Components

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

/-- The complement of a component of the complement of a closed connected set is connected. -/
theorem isPreconnected_compl_connectedComponentIn_compl [PreconnectedSpace X] {C : Set X}
    (hC : IsClosed C) (hCc : IsPreconnected C) (hCne : C.Nonempty) (y : X) :
    IsPreconnected (connectedComponentIn Cᶜ y)ᶜ := by
  set W := connectedComponentIn Cᶜ y with hW
  have hWo : IsOpen W := hC.isOpen_compl.connectedComponentIn
  have hCW : C ⊆ Wᶜ := fun z hz hzW => connectedComponentIn_subset _ _ hzW hz
  -- a closed-open piece `Q` of `Wᶜ` which misses `C` is empty
  have key : ∀ P Q : Set X, IsClosed P → IsClosed Q → Wᶜ ⊆ P ∪ Q → Wᶜ ∩ (P ∩ Q) = ∅ → C ⊆ P →
      Wᶜ ⊆ P := by
    intro P Q hP hQ hsub hdis hCP z hz
    by_contra hzP
    have hQ' : IsClosed (Wᶜ ∩ Q) := hWo.isClosed_compl.inter hQ
    have hQo : IsOpen (Wᶜ ∩ Q) := by
      rw [isOpen_iff_mem_nhds]
      rintro q ⟨hqW, hqQ⟩
      have hqP : q ∉ P := fun h => (Set.eq_empty_iff_forall_notMem.1 hdis q) ⟨hqW, h, hqQ⟩
      have hqC : q ∈ Cᶜ := fun h => hqP (hCP h)
      refine Filter.mem_of_superset (hC.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hqC)) ?_
      have hVW : connectedComponentIn Cᶜ q ⊆ Wᶜ := by
        intro v hv hvW
        apply hqW
        rw [hW, connectedComponentIn_eq hvW, ← connectedComponentIn_eq hv]
        exact mem_connectedComponentIn hqC
      have hV := (isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_connectedComponentIn (F := Cᶜ) (x := q))) P Q hP hQ (hVW.trans hsub)
        (Set.eq_empty_of_subset_empty (by rw [← hdis]; exact inter_subset_inter_left _ hVW))
      rcases hV with h | h
      · exact absurd (h (mem_connectedComponentIn hqC)) hqP
      · exact subset_inter hVW h
    have hzQ : z ∈ Wᶜ ∩ Q := ⟨hz, (hsub hz).resolve_left hzP⟩
    have huniv := (IsClopen.eq_univ ⟨hQ', hQo⟩ ⟨z, hzQ⟩)
    obtain ⟨c, hc⟩ := hCne
    have hcQ : c ∈ Wᶜ ∩ Q := huniv ▸ mem_univ c
    exact (Set.eq_empty_iff_forall_notMem.1 hdis c) ⟨hcQ.1, hCP hc, hcQ.2⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro P Q hP hQ hsub hdis
  have hC2 := (isPreconnected_iff_subset_of_disjoint_closed.1 hCc) P Q hP hQ (hCW.trans hsub)
    (Set.eq_empty_of_subset_empty (by rw [← hdis]; exact inter_subset_inter_left _ hCW))
  rcases hC2 with h | h
  · exact Or.inl (key P Q hP hQ hsub hdis h)
  · exact Or.inr (key Q P hQ hP (by rwa [union_comm]) (by rwa [inter_comm Q P]) h)

/-- **Connected boundary** of a component of the complement of a closed connected set, in a simply
connected, locally path connected, normal space (proof of Lemma 8.3, proof of Lemma 10.2). `C` need
not be bounded. If `y ∈ C` the component is empty and the statement is empty. -/
theorem isPreconnected_frontier_component {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [NormalSpace X] {C : Set X} (hC : IsClosed C)
    (hCc : IsPreconnected C) (y : X) :
    IsPreconnected (frontier (connectedComponentIn Cᶜ y)) := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · by_cases h : (connectedComponentIn (∅ᶜ : Set X) y) = univ
    · rw [h, frontier_univ]; exact isPreconnected_empty
    · rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ,
        frontier_univ]
      exact isPreconnected_empty
  have hWo : IsOpen (connectedComponentIn Cᶜ y) := hC.isOpen_compl.connectedComponentIn
  have h := isPreconnected_inter_of_union_eq_univ isClosed_closure hWo.isClosed_compl
    (isPreconnected_connectedComponentIn (F := Cᶜ) (x := y)).closure
    (isPreconnected_compl_connectedComponentIn_compl hC hCc hCne y)
    (by rw [eq_univ_iff_forall]; intro z
        by_cases hz : z ∈ connectedComponentIn Cᶜ y
        · exact Or.inl (subset_closure hz)
        · exact Or.inr hz)
  rwa [hWo.frontier_eq, sdiff_eq]

/-- **A component of a separating closed set separates** (Stone 1949, Janiszewski, Newman), in a
simply connected, locally path connected, normal space (proof of Proposition 7.1, proof of
Corollary 1.1, §10.2, proof of Lemma 10.2). -/
theorem exists_component_separates {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [NormalSpace X] {F : Set X} (hF : IsClosed F) {x y : X}
    (hx : x ∉ F) (hy : y ∉ F)
    (hsep : ∀ S : Set X, IsPreconnected S → x ∈ S → y ∈ S → (S ∩ F).Nonempty) :
    ∃ z ∈ F, ∀ S : Set X, IsPreconnected S → x ∈ S → y ∈ S →
      (S ∩ connectedComponentIn F z).Nonempty := by
  have hFo : IsOpen Fᶜ := hF.isOpen_compl
  set U := connectedComponentIn Fᶜ x with hU
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hUo : IsOpen U := hFo.connectedComponentIn
  have hyU : y ∉ closure U := by
    intro h
    have hyU' : y ∈ U := closure_connectedComponentIn_inter_subset hFo x ⟨h, hy⟩
    obtain ⟨z, hz, hzF⟩ := hsep U isPreconnected_connectedComponentIn hxU hyU'
    exact connectedComponentIn_subset _ _ hz hzF
  set W := connectedComponentIn (closure U)ᶜ y with hW
  have hyW : y ∈ W := mem_connectedComponentIn hyU
  have hxW : x ∉ W := fun h => connectedComponentIn_subset _ _ h (subset_closure hxU)
  have hfr : IsPreconnected (frontier W) := isPreconnected_frontier_component isClosed_closure
    isPreconnected_connectedComponentIn.closure y
  have hfrF : frontier W ⊆ F := by
    intro z hz
    by_contra hzF
    have h1 : z ∈ closure U := not_not.1
      (frontier_connectedComponentIn_subset_compl isClosed_closure.isOpen_compl y hz)
    have h2 : z ∈ U := closure_connectedComponentIn_inter_subset hFo x ⟨h1, hzF⟩
    obtain ⟨w, hwU, hwW⟩ := mem_closure_iff.1 hz.1 U hUo h2
    exact connectedComponentIn_subset _ _ hwW (subset_closure hwU)
  obtain ⟨z, -, hz⟩ := inter_frontier_nonempty (S := univ) (W := W) isPreconnected_univ
    ⟨y, trivial, hyW⟩ ⟨x, trivial, hxW⟩
  refine ⟨z, hfrF hz, fun S hS hxS hyS => ?_⟩
  obtain ⟨w, hwS, hw⟩ := inter_frontier_nonempty hS ⟨y, hyS, hyW⟩ ⟨x, hxS, hxW⟩
  exact ⟨w, hwS, hfr.subset_connectedComponentIn hz hfrF hw⟩

end Components

/-- **Separation of two components** (§10.2, proof of Lemma 10.2): two components of a compact set
are separated by a closed connected set which misses the compact set. -/
theorem exists_connected_separating_components {X : Type*} [MetricSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {E : Set X} (hE : IsCompact E) {x y : X}
    (hx : x ∈ E) (hy : y ∈ E) (hxy : y ∉ connectedComponentIn E x) :
    ∃ K : Set X, IsClosed K ∧ IsConnected K ∧ Disjoint K E ∧
      ∀ S : Set X, IsPreconnected S → (S ∩ connectedComponentIn E x).Nonempty →
        (S ∩ connectedComponentIn E y).Nonempty → (S ∩ K).Nonempty := by
  obtain ⟨P, Q, hP, hQ, hPQ, hPQE, hxP, hyQ⟩ :=
    exists_compact_split_of_notMem_connectedComponentIn hE hx hy hxy
  let f : X → ℝ := fun z => Metric.infDist z P - Metric.infDist z Q
  have hf : Continuous f := (Metric.continuous_infDist_pt P).sub (Metric.continuous_infDist_pt Q)
  have hfP : ∀ z ∈ P, f z < 0 := fun z hz => by
    have h1 : Metric.infDist z P = 0 := Metric.infDist_zero_of_mem hz
    have h2 : 0 < Metric.infDist z Q :=
      (hQ.isClosed.notMem_iff_infDist_pos ⟨y, hyQ⟩).1 (disjoint_left.1 hPQ hz)
    simp only [f]; linarith
  have hfQ : ∀ z ∈ Q, 0 < f z := fun z hz => by
    have h1 : Metric.infDist z Q = 0 := Metric.infDist_zero_of_mem hz
    have h2 : 0 < Metric.infDist z P :=
      (hP.isClosed.notMem_iff_infDist_pos ⟨x, hxP⟩).1 (disjoint_right.1 hPQ hz)
    simp only [f]; linarith
  have hM : IsClosed {z | f z = 0} := isClosed_eq hf continuous_const
  have hME : Disjoint {z | f z = 0} E := by
    rw [disjoint_left]; rintro z hz hzE
    rw [← hPQE] at hzE
    rcases hzE with h | h
    · exact (hfP z h).ne hz
    · exact (hfQ z h).ne' hz
  obtain ⟨z, hz, hsep⟩ := exists_component_separates hM (x := x) (y := y)
    (fun h => disjoint_left.1 hME h hx) (fun h => disjoint_left.1 hME h hy) (by
      intro S hS hxS hyS
      obtain ⟨w, hw, hw0⟩ := hS.intermediate_value hxS hyS hf.continuousOn
        ⟨(hfP x hxP).le, (hfQ y hyQ).le⟩
      exact ⟨w, hw, hw0⟩)
  have hKE : Disjoint (connectedComponentIn {z | f z = 0} z) E :=
    hME.mono_left (connectedComponentIn_subset _ _)
  refine ⟨_, isClosed_connectedComponentIn_of_isClosed hM z,
    isConnected_connectedComponentIn_iff.2 hz, hKE, ?_⟩
  rintro S hS ⟨a, haS, ha⟩ ⟨b, hbS, hb⟩
  have h1 : IsPreconnected (connectedComponentIn E x ∪ S ∪ connectedComponentIn E y) :=
    IsPreconnected.union b (Or.inr hbS) hb
      (IsPreconnected.union a ha haS isPreconnected_connectedComponentIn hS)
      isPreconnected_connectedComponentIn
  obtain ⟨w, hw, hwK⟩ := hsep _ h1 (Or.inl (Or.inl (mem_connectedComponentIn hx)))
    (Or.inr (mem_connectedComponentIn hy))
  rcases hw with (hw | hw) | hw
  · exact absurd (connectedComponentIn_subset _ _ hw) (disjoint_left.1 hKE hwK)
  · exact ⟨w, hw, hwK⟩
  · exact absurd (connectedComponentIn_subset _ _ hw) (disjoint_left.1 hKE hwK)

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`exists_component_separates` in a closed convex set** `B` of a normed space (fact (a) of
§10.2; proof of Proposition 7.1, proof of Corollary 1.1). The connected set `K` lies in `F ∩ B`. -/
theorem exists_connected_separates_of_convex {B F : Set E} (hB : Convex ℝ B) (hBc : IsClosed B)
    (hF : IsClosed F) {x y : E} (hxB : x ∈ B) (hyB : y ∈ B) (hx : x ∉ F) (hy : y ∉ F)
    (hsep : ∀ S ⊆ B, IsPreconnected S → x ∈ S → y ∈ S → (S ∩ F).Nonempty) :
    ∃ K ⊆ F ∩ B, IsClosed K ∧ IsConnected K ∧
      ∀ S ⊆ B, IsPreconnected S → x ∈ S → y ∈ S → (S ∩ K).Nonempty := by
  have := simplyConnectedSpace_of_convex hB ⟨x, hxB⟩
  have := hB.locallyPathConnectedSpace
  have hF' : IsClosed ((↑) ⁻¹' F : Set B) := hF.preimage continuous_subtype_val
  obtain ⟨z, hz, h⟩ := exists_component_separates hF' (x := ⟨x, hxB⟩) (y := ⟨y, hyB⟩) hx hy (by
    intro S hS hxS hyS
    obtain ⟨w, ⟨w', hw', rfl⟩, hw⟩ := hsep ((↑) '' S) (by rintro _ ⟨w, -, rfl⟩; exact w.2)
      (hS.image _ continuous_subtype_val.continuousOn) ⟨_, hxS, rfl⟩ ⟨_, hyS, rfl⟩
    exact ⟨w', hw', hw⟩)
  refine ⟨(↑) '' connectedComponentIn ((↑) ⁻¹' F : Set B) z, ?_,
    hBc.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_connectedComponentIn_of_isClosed hF' z),
    (isConnected_connectedComponentIn_iff.2 hz).image _ continuous_subtype_val.continuousOn, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨connectedComponentIn_subset ((↑) ⁻¹' F : Set B) _ hw, w.2⟩
  · intro S hSB hS hxS hyS
    have hS' : IsPreconnected ((↑) ⁻¹' S : Set B) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hSB]
      exact hS
    obtain ⟨w, hw, hwK⟩ := h _ hS' hxS hyS
    exact ⟨w, hw, w, hwK, rfl⟩

/-- **Poincaré-Miranda** on the unit square, from `exists_connected_separates_of_convex`:
`f ≤ 0 ≤ f` on the left and right sides and `g ≤ 0 ≤ g` on the lower and upper sides give a common
zero. It is used for the order of disjoint curves (§9.3, proof of Lemma 9.4). -/
theorem poincare_miranda {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t ∈ Icc (0:ℝ) 1, f (0, t) ≤ 0) (hf1 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f (1, t))
    (hg0 : ∀ s ∈ Icc (0:ℝ) 1, g (s, 0) ≤ 0) (hg1 : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g (s, 1)) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, f (s, t) = 0 ∧ g (s, t) = 0 := by
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set B : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 with hBdef
  have hB : Convex ℝ B := (convex_Icc 0 1).prod (convex_Icc 0 1)
  have hBk : IsCompact B := isCompact_Icc.prod isCompact_Icc
  -- the strict case
  have strict : ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ t ∈ Icc (0:ℝ) 1, f (0, t) < 0) →
      (∀ t ∈ Icc (0:ℝ) 1, 0 < f (1, t)) → ∃ z ∈ B, f z = 0 ∧ g z = 0 := by
    intro f hf hf0 hf1
    obtain ⟨K, hKF, -, hKc, hK⟩ := exists_connected_separates_of_convex hB hBk.isClosed
      (isClosed_eq hf continuous_const : IsClosed {z | f z = 0}) (x := (0, 0)) (y := (1, 0))
      ⟨h01, h01⟩ ⟨h11, h01⟩ (hf0 0 h01).ne (hf1 0 h01).ne' (by
        intro S _ hS hxS hyS
        obtain ⟨w, hw, hw0⟩ := hS.intermediate_value hxS hyS hf.continuousOn
          ⟨(hf0 0 h01).le, (hf1 0 h01).le⟩
        exact ⟨w, hw, hw0⟩)
    obtain ⟨p, ⟨hp1, hp2⟩, hpK⟩ := hK (Icc (0:ℝ) 1 ×ˢ {0})
      (prod_mono Subset.rfl (singleton_subset_iff.2 h01))
      (isPreconnected_Icc.prod isPreconnected_singleton) ⟨h01, rfl⟩ ⟨h11, rfl⟩
    have hleft : IsPreconnected (({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1) :=
      isPreconnected_singleton.prod isPreconnected_Icc
    have htop : IsPreconnected (Icc (0:ℝ) 1 ×ˢ ({1} : Set ℝ)) :=
      isPreconnected_Icc.prod isPreconnected_singleton
    have hright : IsPreconnected (({1} : Set ℝ) ×ˢ Icc (0:ℝ) 1) :=
      isPreconnected_singleton.prod isPreconnected_Icc
    obtain ⟨q, hq, hqK⟩ := hK _
      (union_subset (union_subset (prod_mono (singleton_subset_iff.2 h01) Subset.rfl)
        (prod_mono Subset.rfl (singleton_subset_iff.2 h11)))
        (prod_mono (singleton_subset_iff.2 h11) Subset.rfl))
      (IsPreconnected.union ((1:ℝ), (1:ℝ)) (Or.inr ⟨h11, rfl⟩) ⟨rfl, h11⟩
        (IsPreconnected.union ((0:ℝ), (1:ℝ)) ⟨rfl, h11⟩ ⟨h01, rfl⟩ hleft htop) hright)
      (Or.inl (Or.inl ⟨rfl, h01⟩)) (Or.inr ⟨rfl, h01⟩)
    have hgp : g p ≤ 0 := by
      have : p = (p.1, 0) := Prod.ext rfl hp2
      rw [this]; exact hg0 _ hp1
    have hgq : 0 ≤ g q := by
      rcases hq with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · have : q = (0, q.2) := Prod.ext h1 rfl
        exact absurd (hKF hqK).1 (by rw [this]; exact (hf0 _ h2).ne)
      · have : q = (q.1, 1) := Prod.ext rfl h2
        rw [this]; exact hg1 _ h1
      · have : q = (1, q.2) := Prod.ext h1 rfl
        exact absurd (hKF hqK).1 (by rw [this]; exact (hf1 _ h2).ne')
    obtain ⟨w, hw, hw0⟩ := hKc.isPreconnected.intermediate_value hpK hqK hg.continuousOn
      ⟨hgp, hgq⟩
    exact ⟨w, (hKF hw).2, (hKF hw).1, hw0⟩
  -- the general case by a small perturbation
  obtain ⟨m, hmB, hm⟩ := hBk.exists_isMinOn ⟨(0, 0), h01, h01⟩
    ((hf.abs.add hg.abs).continuousOn (s := B))
  by_cases hm0 : |f m| + |g m| = 0
  · refine ⟨m.1, hmB.1, m.2, hmB.2, ?_, ?_⟩
    · exact abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (g m)]) (abs_nonneg _))
    · exact abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (f m)]) (abs_nonneg _))
  have hpos : 0 < |f m| + |g m| := lt_of_le_of_ne (by positivity) (Ne.symm hm0)
  set e := (|f m| + |g m|) / 2 with he
  obtain ⟨z, hzB, hz1, hz2⟩ := strict (fun z => f z + e * (2 * z.1 - 1)) (by fun_prop)
    (fun t ht => by have := hf0 t ht; simp only; linarith)
    (fun t ht => by have := hf1 t ht; simp only; linarith)
  have h1 : |f m| + |g m| ≤ |f z| + |g z| := hm hzB
  have h2 : |f z| ≤ e := by
    have : f z = -(e * (2 * z.1 - 1)) := by linarith
    rw [this, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < e)]
    have : |2 * z.1 - 1| ≤ 1 := abs_le.2 ⟨by linarith [hzB.1.1], by linarith [hzB.1.2]⟩
    nlinarith
  rw [hz2, abs_zero] at h1
  linarith

end Convex

section Applications

/-- The closed exterior of a disk is connected (proof of Lemma 8.3, the set `K_h`). -/
theorem isConnected_exterior {r : ℝ} (hr : 0 < r) : IsConnected {z : Plane | r ≤ ‖z‖} := by
  have h1 : IsConnected (Metric.sphere (0 : Plane) 1) := isConnected_sphere (by
    rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one
  have h2 := (h1.prod (isConnected_Ici (a := r))).image (fun p : Plane × ℝ => p.2 • p.1)
    (by fun_prop)
  convert h2 using 1
  ext z
  simp only [mem_ofPred_eq, mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ici, Prod.exists]
  constructor
  · intro hz
    have h0 : ‖z‖ ≠ 0 := by linarith
    exact ⟨‖z‖⁻¹ • z, ‖z‖, ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0], hz⟩, by
      rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
  · rintro ⟨u, s, ⟨hu, hs⟩, rfl⟩
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]; exact hs

end Applications

end PlanarASD
