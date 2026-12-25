module

public import PlanarASD.Proofs.Insertion.Shores.Sides
import PlanarASD.Proofs.Topology.Continua
import PlanarASD.Proofs.Topology.Thresholds

/-!
# The signs on the two sides of `Γ_v`

Proof of `ShoreSigns.Stmt` (`u.shore.signs`, proof of Lemma 10.2). If the stream is larger than
`h(v)` on both sides, `h(v)` is a threshold between two rational points. The set
`Γ_v ∪ O^up ∪ O^low` is connected and lies in `{ψ > h(v) - ε}`, which replaces the small
neighbourhood of `Γ_v`.
-/

public section

open Set Filter Topology

namespace PlanarASD

namespace Shores

variable {a b : Plane} {U : Plane → ℝ} {v : ℝ}

/-- A side of `Γ_v` is open and nonempty. -/
theorem IsShoreSide.isOpen_nonempty {f : Plane → ℝ} {h : ℝ} {up : Prop}
    {O : Set (closedRect a b)} (hf : ContinuousOn f (closedRect a b))
    (hO : IsShoreSide a b f U v h up O) : IsOpen O ∧ O.Nonempty ∧ IsPreconnected O ∧
      O ⊆ {y | f y.1 ≠ h} := by
  obtain ⟨x, hx, rfl⟩ := hO.component
  exact ⟨(isOpen_ne_fun (continuous_restrict_rect hf) continuous_const).connectedComponentIn,
    ⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn,
    connectedComponentIn_subset _ _⟩

/-- A connected set on which the function does not take the value `h` lies above or below `h`. -/
theorem sign_of_preconnected {X : Type*} [TopologicalSpace X] {O : Set X} (hO : IsPreconnected O)
    {g : X → ℝ} (hg : Continuous g) {h : ℝ} (hne : ∀ x ∈ O, g x ≠ h) :
    (∀ x ∈ O, h < g x) ∨ ∀ x ∈ O, g x < h := by
  by_contra hc
  rw [not_or] at hc
  push Not at hc
  obtain ⟨⟨x, hx, hxh⟩, y, hy, hyh⟩ := hc
  obtain ⟨z, hz, hzh⟩ := hO.intermediate_value hx hy hg.continuousOn ⟨hxh, hyh⟩
  exact hne z hz hzh

/-- If `g = c` on `Γ_v` and `g > c` on two connected sets on the two sides of `Γ_v` whose closures
contain `Γ_v`, then `c` is the threshold between any two points of these sets, proof of Lemma 10.2.
-/
private theorem threshold_eq_of_sides (hab : ∀ i, a i < b i)
    (hU : ContinuousOn U (closedRect a b)) (hv : v ∈ shoreValues a b U)
    {g : closedRect a b → ℝ} (hg : Continuous g) {c : ℝ} (hc : ∀ x ∈ rectShore a b U v, g x = c)
    {O O' : Set (closedRect a b)} (hO : IsPreconnected O) (hO' : IsPreconnected O')
    (hOG : O ⊆ highRegion a b U v) (hOG' : O' ⊆ (closure (highRegion a b U v))ᶜ)
    (hcl : rectShore a b U v ⊆ closure O) (hcl' : rectShore a b U v ⊆ closure O')
    (hpos : ∀ x ∈ O, c < g x) (hpos' : ∀ x ∈ O', c < g x) {p p' : closedRect a b} (hp : p ∈ O)
    (hp' : p' ∈ O') : threshold univ {p} {p'} g = c := by
  have F := shoreFacts hab hU hv
  have := simplyConnectedSpace_rect hab
  have hjoin : ∃ x ∈ ({p} : Set (closedRect a b)), ∃ y ∈ ({p'} : Set (closedRect a b)),
      JoinedIn univ x y := by
    have h : IsPathConnected (univ : Set (closedRect a b)) := isPathConnected_univ
    exact ⟨p, rfl, p', rfl, h.joinedIn p trivial p' trivial⟩
  have hthr := (Thresholds.proof (closedRect a b) univ {p} {p'} g isCompact_univ
    hg.continuousOn hjoin).1
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_forall_lt fun d hd => ?_)
  · obtain ⟨x, rfl, y, rfl, ⟨γ, hγ⟩⟩ := (hthr c).1 hlt
    obtain ⟨z, ⟨s, rfl⟩, hz⟩ := inter_frontier_nonempty (isPreconnected_range γ.continuous)
      (W := highRegion a b U v) ⟨x, ⟨0, γ.source⟩, hOG hp⟩
      ⟨y, ⟨1, γ.target⟩, fun h => hOG' hp' (subset_closure h)⟩
    exact (hγ s).2.ne' (hc _ hz)
  · refine (hthr d).2 ⟨p, rfl, p', rfl, ?_⟩
    set W : Set (closedRect a b) := {z | d < g z} with hW
    have hWo : IsOpen W := isOpen_lt continuous_const hg
    have hΓW : rectShore a b U v ⊆ W := fun z hz => by
      change d < g z
      rw [hc z hz]; exact hd
    have h1 : IsPreconnected (O ∪ rectShore a b U v) :=
      hO.subset_closure subset_union_left (union_subset subset_closure hcl)
    have h2 : IsPreconnected (O' ∪ rectShore a b U v) :=
      hO'.subset_closure subset_union_left (union_subset subset_closure hcl')
    obtain ⟨z, hz⟩ := F.shore_conn.nonempty
    have h3 := h1.union z (Or.inr hz) (Or.inr hz) h2
    have hsub : O ∪ rectShore a b U v ∪ (O' ∪ rectShore a b U v) ⊆ W :=
      union_subset (union_subset (fun x hx => hd.trans (hpos x hx)) hΓW)
        (union_subset (fun x hx => hd.trans (hpos' x hx)) hΓW)
    have hpW : p ∈ W := hsub (Or.inl (Or.inl hp))
    have hp'W : p' ∈ connectedComponentIn W p :=
      h3.subset_connectedComponentIn (Or.inl (Or.inl hp)) hsub (Or.inr (Or.inl hp'))
    have hpc : IsPathConnected (connectedComponentIn W p) :=
      hWo.connectedComponentIn.isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 hpW)
    refine (hpc.joinedIn p (mem_connectedComponentIn hpW) p' hp'W).mono ?_
    rw [univ_inter]
    exact connectedComponentIn_subset _ _

end Shores

open Shores

/-- Step `u.shore.signs`, proof of Lemma 10.2. -/
theorem ShoreSigns.proof : ShoreSigns.Stmt := by
  intro a b f U A η H
  have hU := continuousOn_carried H
  have hg := continuous_restrict_rect H.continuousOn
  have h1 := ShoreSides.proof a b f U A η H
  set T : closedRect a b → closedRect a b → ℝ := fun p p' =>
    threshold univ {p} {p'} (fun x => f x.1) with hT
  set T' : closedRect a b → closedRect a b → ℝ := fun p p' =>
    -threshold univ {p} {p'} (fun x => -f x.1) with hT'
  set Z : ℝ → Set ℝ := fun h => {v ∈ shoreValues a b U | ∀ x ∈ rectShore a b U v, f x.1 = h}
    with hZ
  have hZc : ∀ h, (Z h).Countable := by
    intro h
    obtain ⟨n, hn⟩ := H.components (b 0 - a 0) (sub_pos.2 (H.lt 0))
    exact (finite_of_encard_le_coe (ShoreFinite.proof a b f U A η H h n (hn h) :
      _ ≤ ((n + 1 : ℕ) : ℕ∞))).countable
  have h2 : (⋃ q ∈ ratPoints a b ×ˢ ratPoints a b, (Z (T q.1 q.2) ∪ Z (T' q.1 q.2))).Countable :=
    ((countable_ratPoints a b).prod (countable_ratPoints a b)).biUnion fun q _ =>
      (hZc _).union (hZc _)
  refine (h1.union h2).mono ?_
  rintro v ⟨hv, hbad⟩
  by_contra hex
  rw [mem_union, not_or] at hex
  obtain ⟨h, hf, ⟨O, hO⟩, O', hO'⟩ : ∃ h : ℝ, (∀ x ∈ rectShore a b U v, f x.1 = h) ∧
      (∃ O, IsShoreSide a b f U v h True O) ∧ ∃ O, IsShoreSide a b f U v h False O :=
    by_contra fun c => hex.1 ⟨hv, c⟩
  obtain ⟨hOo, hOne, hOc, hOne'⟩ := IsShoreSide.isOpen_nonempty H.continuousOn hO
  obtain ⟨hOo', hOne₂, hOc', hOne''⟩ := IsShoreSide.isOpen_nonempty H.continuousOn hO'
  have hOG := hO.above trivial
  have hOG' := hO'.below not_false
  obtain ⟨p, hpr, hp⟩ := ratPoints_inter_nonempty H.lt hOo hOne
  obtain ⟨p', hpr', hp'⟩ := ratPoints_inter_nonempty H.lt hOo' hOne₂
  have hbadq : v ∉ Z (T p p') ∪ Z (T' p p') := fun c =>
    hex.2 (mem_biUnion (x := (p, p')) ⟨hpr, hpr'⟩ c)
  rcases sign_of_preconnected hOc hg hOne' with s | s <;>
    rcases sign_of_preconnected hOc' hg hOne'' with s' | s'
  · have e : T p p' = h := threshold_eq_of_sides H.lt hU hv hg hf hOc hOc' hOG hOG' hO.closure
      hO'.closure s s' hp hp'
    exact hbadq (Or.inl ⟨hv, e ▸ hf⟩)
  · exact hbad ⟨h, True, O, O', hf, hO, s,
      ⟨hO'.component, fun c => absurd trivial c, fun _ => hOG', hO'.closure⟩, s'⟩
  · exact hbad ⟨h, False, O', O, hf,
      ⟨hO'.component, fun c => c.elim, fun _ => hOG', hO'.closure⟩, s',
      ⟨hO.component, fun _ => hOG, fun c => absurd not_false c, hO.closure⟩, s⟩
  · have e : threshold univ {p} {p'} (fun x => -f x.1) = -h :=
      threshold_eq_of_sides H.lt hU hv hg.neg (fun x hx => neg_inj.2 (hf x hx)) hOc hOc' hOG hOG'
        hO.closure hO'.closure (fun x hx => neg_lt_neg (s x hx))
        (fun x hx => neg_lt_neg (s' x hx)) hp hp'
    have e' : T' p p' = h := by rw [hT']; simp only [e, neg_neg]
    exact hbadq (Or.inr ⟨hv, e' ▸ hf⟩)

end PlanarASD
