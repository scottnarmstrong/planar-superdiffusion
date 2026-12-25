module

public import PlanarASD.Proofs.Insertion.Shores.Basic
import PlanarASD.Proofs.Topology.Continua
import PlanarASD.Proofs.Topology.Separation

/-!
# The sets `K_v`, `G_v`, `Γ_v` and their order

Proofs of `ShoreSets.Stmt` (`x.shore`, proof of Lemma 10.2) and `ShoreOrder.Stmt` (`u.shore.order`,
(10.3)).
-/

public section

open Set Filter Topology

namespace PlanarASD

namespace Shores

section Frontier

variable {X : Type*} [TopologicalSpace X] {S G : Set X}

/-- A connected set that does not meet the boundary of `G`, and meets `G`, lies in `G`. -/
theorem subset_of_disjoint_frontier (hS : IsPreconnected S) (hd : Disjoint S (frontier G))
    (h : (S ∩ G).Nonempty) : S ⊆ G := by
  intro x hx
  by_contra hxG
  obtain ⟨y, hyS, hy⟩ := inter_frontier_nonempty hS h ⟨x, hx, hxG⟩
  exact disjoint_left.1 hd hyS hy

/-- A connected set that does not meet the boundary of `G`, and meets the exterior of `G`, lies in
the exterior. -/
theorem subset_compl_closure_of_disjoint_frontier (hS : IsPreconnected S)
    (hd : Disjoint S (frontier G)) (h : (S ∩ (closure G)ᶜ).Nonempty) : S ⊆ (closure G)ᶜ := by
  refine subset_of_disjoint_frontier hS (hd.mono_right ?_) h
  rw [frontier_compl]
  exact frontier_closure_subset

end Frontier

variable {a b : Plane} {U : Plane → ℝ} {v v' : ℝ}

/-- `K_v` is the component of `{U ≤ v}` of every point of the lower side. -/
theorem lowRegion_eq (hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v) {s : closedRect a b}
    (hs : s ∈ sideLo a b 1) :
    lowRegion a b U v = connectedComponentIn {x : closedRect a b | U x.1 ≤ v} s :=
  componentOf_eq_connectedComponentIn (isPreconnected_sideLo 1) hlo hs

theorem sideLo_subset_lowRegion (hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v) :
    sideLo a b 1 ⊆ lowRegion a b U v := fun s hs => by
  rw [lowRegion_eq hlo hs]
  exact mem_connectedComponentIn (hlo s hs)

theorem isPreconnected_lowRegion (hab : ∀ i, a i < b i)
    (hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v) : IsPreconnected (lowRegion a b U v) := by
  obtain ⟨s, hs⟩ := sideLo_one_nonempty hab
  rw [lowRegion_eq hlo hs]
  exact isPreconnected_connectedComponentIn

theorem isClosed_lowRegion (hab : ∀ i, a i < b i) (hU : ContinuousOn U (closedRect a b))
    (hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v) : IsClosed (lowRegion a b U v) := by
  obtain ⟨s, hs⟩ := sideLo_one_nonempty hab
  rw [lowRegion_eq hlo hs]
  exact isClosed_connectedComponentIn_of_isClosed
    (isClosed_le (continuous_restrict_rect hU) continuous_const) s

theorem lowRegion_le (hab : ∀ i, a i < b i) (hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v) :
    ∀ x ∈ lowRegion a b U v, U x.1 ≤ v := by
  obtain ⟨s, hs⟩ := sideLo_one_nonempty hab
  rw [lowRegion_eq hlo hs]
  intro x hx
  have h : x ∈ {y : closedRect a b | U y.1 ≤ v} := connectedComponentIn_subset _ _ hx
  exact h

theorem lowRegion_mono (hab : ∀ i, a i < b i) (hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v)
    (hvv : v ≤ v') : lowRegion a b U v ⊆ lowRegion a b U v' := by
  obtain ⟨s, hs⟩ := sideLo_one_nonempty hab
  rw [lowRegion_eq hlo hs, lowRegion_eq (fun x hx => (hlo x hx).trans hvv) hs]
  exact connectedComponentIn_mono s fun x (hx : U x.1 ≤ v) => hx.trans hvv

/-- The open set `{v < U}` near the upper side does not meet `K_v`. -/
theorem sideHi_subset_compl_lowRegion (hab : ∀ i, a i < b i)
    (hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v) (hhi : ∀ x ∈ sideHi a b 1, v < U x.1) :
    sideHi a b 1 ⊆ (lowRegion a b U v)ᶜ :=
  fun x hx h => (hhi x hx).not_ge (lowRegion_le hab hlo x h)

/-- `G_v` is the component of the complement of `K_v` of every point of the upper side. -/
theorem highRegion_eq (hab : ∀ i, a i < b i) (hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v)
    (hhi : ∀ x ∈ sideHi a b 1, v < U x.1) {t : closedRect a b} (ht : t ∈ sideHi a b 1) :
    highRegion a b U v = connectedComponentIn (lowRegion a b U v)ᶜ t :=
  componentOf_eq_connectedComponentIn (isPreconnected_sideHi 1)
    (sideHi_subset_compl_lowRegion hab hlo hhi) ht

/-- The properties of `K_v`, `G_v`, `Γ_v` for `v` between the two sides. -/
structure ShoreFacts (a b : Plane) (U : Plane → ℝ) (v : ℝ) : Prop where
  lowClosed : IsClosed (lowRegion a b U v)
  lowConn : IsConnected (lowRegion a b U v)
  sideLo_sub : sideLo a b 1 ⊆ lowRegion a b U v
  low_le : ∀ x ∈ lowRegion a b U v, U x.1 ≤ v
  highOpen : IsOpen (highRegion a b U v)
  highConn : IsConnected (highRegion a b U v)
  sideHi_sub : sideHi a b 1 ⊆ highRegion a b U v
  high_disj : Disjoint (highRegion a b U v) (lowRegion a b U v)
  shore_sub : rectShore a b U v ⊆ lowRegion a b U v
  shore_compact : IsCompact (rectShore a b U v)
  shore_conn : IsConnected (rectShore a b U v)
  shore_eq : ∀ x ∈ rectShore a b U v, U x.1 = v
  separates : Separates univ (rectShore a b U v) (sideLo a b 1) (sideHi a b 1)
  left : (rectShore a b U v ∩ sideLo a b 0).Nonempty
  right : (rectShore a b U v ∩ sideHi a b 0).Nonempty
  diam : b 0 - a 0 ≤ Metric.diam (rectShore a b U v)

theorem shoreFacts (hab : ∀ i, a i < b i) (hU : ContinuousOn U (closedRect a b))
    (hv : v ∈ shoreValues a b U) : ShoreFacts a b U v := by
  have := simplyConnectedSpace_rect hab
  have hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v := fun x hx => (hv.1 x hx).le
  have hhi := hv.2
  obtain ⟨s, hs⟩ := sideLo_one_nonempty hab
  obtain ⟨t, ht⟩ := sideHi_one_nonempty hab
  have hclosed := isClosed_lowRegion hab hU hlo
  have hpre := isPreconnected_lowRegion hab hlo
  have hsub := sideLo_subset_lowRegion hlo
  have htc := sideHi_subset_compl_lowRegion hab hlo hhi ht
  have hGeq := highRegion_eq hab hlo hhi ht
  have hopen : IsOpen (highRegion a b U v) := by
    rw [hGeq]; exact hclosed.isOpen_compl.connectedComponentIn
  have hconn : IsConnected (highRegion a b U v) := by
    rw [hGeq]; exact isConnected_connectedComponentIn_iff.2 htc
  have hHi : sideHi a b 1 ⊆ highRegion a b U v := by
    rw [hGeq]
    exact (isPreconnected_sideHi 1).subset_connectedComponentIn ht
      (sideHi_subset_compl_lowRegion hab hlo hhi)
  have hdisj : Disjoint (highRegion a b U v) (lowRegion a b U v) := by
    rw [hGeq]
    exact disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx
  have hshore : rectShore a b U v = frontier (highRegion a b U v) := rfl
  have hsubK : rectShore a b U v ⊆ lowRegion a b U v := by
    rw [hshore, hGeq]
    refine (frontier_connectedComponentIn_subset_compl hclosed.isOpen_compl t).trans ?_
    rw [compl_compl]
  have hsep : Separates univ (rectShore a b U v) (sideLo a b 1) (sideHi a b 1) := by
    rintro S - hS ⟨x, hxS, hx⟩ ⟨y, hyS, hy⟩
    refine inter_frontier_nonempty hS ⟨y, hyS, hHi hy⟩ ⟨x, hxS, fun h => ?_⟩
    exact disjoint_left.1 hdisj h (hsub hx)
  have hside : ∀ c : ℝ, c = a 0 ∨ c = b 0 → ∀ S : Set (closedRect a b), IsPreconnected S →
      (∀ x : closedRect a b, x.1 0 = c → x ∈ S) → (rectShore a b U v ∩ S).Nonempty := by
    intro c hc S hS hmem
    obtain ⟨p, hp0, hp1⟩ := exists_point hab hc (.inl rfl)
    obtain ⟨q, hq0, hq1⟩ := exists_point hab hc (.inr rfl)
    rw [inter_comm]
    exact hsep S (subset_univ S) hS ⟨p, hmem p hp0, hp1⟩ ⟨q, hmem q hq0, hq1⟩
  have hleft := hside _ (.inl rfl) _ (isPreconnected_sideLo 0) fun x hx => hx
  have hright := hside _ (.inr rfl) _ (isPreconnected_sideHi 0) fun x hx => hx
  have hcomp : IsCompact (rectShore a b U v) := isClosed_frontier.isCompact
  refine
    { lowClosed := hclosed, lowConn := ⟨⟨s, hsub hs⟩, hpre⟩, sideLo_sub := hsub
      low_le := lowRegion_le hab hlo, highOpen := hopen, highConn := hconn
      sideHi_sub := hHi, high_disj := hdisj, shore_sub := hsubK, shore_compact := hcomp
      shore_conn := ⟨hleft.mono inter_subset_left, ?_⟩, shore_eq := ?_, separates := hsep
      left := hleft, right := hright, diam := ?_ }
  · rw [hshore, hGeq]
    exact isPreconnected_frontier_component hclosed hpre t
  · intro x hx
    have hxK := hsubK hx
    refine le_antisymm (lowRegion_le hab hlo x hxK) (not_lt.1 fun hlt => ?_)
    have hnhds : {y : closedRect a b | U y.1 < v} ∈ 𝓝 x :=
      (isOpen_lt (continuous_restrict_rect hU) continuous_const).mem_nhds hlt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    have hN : Metric.ball x r ⊆ lowRegion a b U v := by
      have e : connectedComponentIn {y : closedRect a b | U y.1 ≤ v} x = lowRegion a b U v := by
        rw [lowRegion_eq hlo hs]
        rw [lowRegion_eq hlo hs] at hxK
        exact (connectedComponentIn_eq hxK).symm
      rw [← e]
      refine (isPreconnected_ball x r).subset_connectedComponentIn (Metric.mem_ball_self hr)
        fun y hy => ?_
      exact (show U y.1 < v from hball hy).le
    obtain ⟨y, hyN, hyG⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _ Metric.isOpen_ball
      (Metric.mem_ball_self hr)
    exact disjoint_left.1 hdisj hyG (hN hyN)
  · obtain ⟨x, hx, hx0⟩ := hleft
    obtain ⟨y, hy, hy0⟩ := hright
    refine le_trans ?_ (Metric.dist_le_diam_of_mem hcomp.isBounded hx hy)
    have h := PiLp.norm_apply_le (y.1 - x.1) 0
    rw [PiLp.sub_apply, show y.1 0 = b 0 from hy0, show x.1 0 = a 0 from hx0,
      Real.norm_eq_abs, ← dist_eq_norm, dist_comm] at h
    exact (le_abs_self _).trans h

theorem highRegion_anti (hab : ∀ i, a i < b i) (hU : ContinuousOn U (closedRect a b))
    (hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v) (hv' : v' ∈ shoreValues a b U) (hvv : v ≤ v') :
    highRegion a b U v' ⊆ highRegion a b U v := by
  obtain ⟨t, ht⟩ := sideHi_one_nonempty hab
  have F' := shoreFacts hab hU hv'
  have hhi : ∀ x ∈ sideHi a b 1, v < U x.1 := fun x hx => hvv.trans_lt (hv'.2 x hx)
  rw [highRegion_eq hab hlo hhi ht]
  exact F'.highConn.isPreconnected.subset_connectedComponentIn (F'.sideHi_sub ht) fun x hx h =>
    disjoint_left.1 F'.high_disj hx (lowRegion_mono hab hlo hvv h)

end Shores

open Shores

/-- `x.shore`, proof of Lemma 10.2. -/
theorem ShoreSets.proof : ShoreSets.Stmt := by
  intro a b U hab hU v hv
  have F := shoreFacts hab hU hv
  exact ⟨⟨F.lowClosed, F.lowConn, F.sideLo_sub, F.low_le⟩,
    ⟨F.highOpen, F.highConn, F.sideHi_sub, F.high_disj⟩, F.shore_sub, F.shore_compact,
    F.shore_conn, F.shore_eq, F.separates, F.left, F.right, F.diam⟩

/-- Step `u.shore.order`, (10.3), proof of Lemma 10.2. -/
theorem ShoreOrder.proof : ShoreOrder.Stmt := by
  intro a b U hab hU v hv v' hv' hvv
  have F := shoreFacts hab hU hv
  have F' := shoreFacts hab hU hv'
  have hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v := fun x hx => (hv.1 x hx).le
  have h1 : highRegion a b U v' ⊆ highRegion a b U v :=
    highRegion_anti hab hU hlo hv' hvv.le
  have hne : ∀ x ∈ rectShore a b U v, x ∉ rectShore a b U v' := fun x hx hx' =>
    hvv.ne ((F.shore_eq x hx).symm.trans (F'.shore_eq x hx'))
  have h2 : rectShore a b U v' ⊆ highRegion a b U v := by
    intro x hx
    have hcl : x ∈ closure (highRegion a b U v) := closure_mono h1 (frontier_subset_closure hx)
    rw [closure_eq_self_union_frontier] at hcl
    exact hcl.resolve_right fun h => hne x h hx
  have h3 : rectShore a b U v ⊆ (closure (highRegion a b U v'))ᶜ := by
    intro x hx hcl
    rw [closure_eq_self_union_frontier] at hcl
    exact hcl.elim (fun h => disjoint_left.1 F'.high_disj h
      (lowRegion_mono hab hlo hvv.le (F.shore_sub hx))) (hne x hx)
  refine ⟨h1, h2, h3, fun v'' hv'' hvv' => ?_⟩
  rintro S - hS ⟨x, hxS, hx⟩ ⟨y, hyS, hy⟩
  have hlo' : ∀ x ∈ sideLo a b 1, U x.1 ≤ v' := fun x hx => (hv'.1 x hx).le
  have F'' := shoreFacts hab hU hv''
  have hy' : y ∈ highRegion a b U v' := by
    have hcl : y ∈ closure (highRegion a b U v') :=
      closure_mono (highRegion_anti hab hU hlo' hv'' hvv'.le) (frontier_subset_closure hy)
    rw [closure_eq_self_union_frontier] at hcl
    exact hcl.resolve_right fun h => hvv'.ne ((F'.shore_eq y h).symm.trans (F''.shore_eq y hy))
  exact inter_frontier_nonempty hS ⟨y, hyS, hy'⟩
    ⟨x, hxS, fun h => h3 hx (subset_closure h)⟩

end PlanarASD
