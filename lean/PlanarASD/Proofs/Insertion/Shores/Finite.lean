module

public import PlanarASD.Proofs.Insertion.Shores.Sets

/-!
# Every height occurs only finitely often

Proof of `ShoreFinite.Stmt` (`u.shore.finite`, proof of Lemma 10.2). The set which
separates `Γ_v` from `Γ_{v'}` there lies in `G_v` and outside the closure of `G_{v'}` because it has
to meet the connected sets `closure G_v` and `K_{v'}`; the segment `σ'` is not needed.
-/

public section

open Set Filter Topology

namespace PlanarASD

namespace Shores

variable {a b : Plane} {f U : Plane → ℝ} {A η : ℝ}

/-- Between two sets `Γ_v`, `Γ_{v'}` with the same height there is a large component of `{f ≠
h}`, proof of Lemma 10.2. -/
theorem exists_component_between (H : CarriedData a b f U A η) {h v v' : ℝ}
    (hv : v ∈ shoreValues a b U) (hv' : v' ∈ shoreValues a b U) (hvv : v < v')
    (hf : ∀ x ∈ rectShore a b U v, f x.1 = h) (hf' : ∀ x ∈ rectShore a b U v', f x.1 = h) :
    ∃ O ∈ largeComponents (fun x : closedRect a b => f x.1) h (b 0 - a 0), O.Nonempty ∧
      O ⊆ highRegion a b U v ∧ O ⊆ (closure (highRegion a b U v'))ᶜ := by
  have := simplyConnectedSpace_rect H.lt
  have hU := continuousOn_carried H
  have hg := continuous_restrict_rect H.continuousOn
  have F := shoreFacts H.lt hU hv
  have F' := shoreFacts H.lt hU hv'
  have ord := ShoreOrder.proof a b U H.lt hU v hv v' hv' hvv
  set E : Set (closedRect a b) := {z | f z.1 = h} with hE
  have hEc : IsCompact E := (isClosed_eq hg continuous_const).isCompact
  obtain ⟨x, hx⟩ := F.shore_conn.nonempty
  obtain ⟨y, hy⟩ := F'.shore_conn.nonempty
  have hΓ : rectShore a b U v ⊆ connectedComponentIn E x :=
    F.shore_conn.isPreconnected.subset_connectedComponentIn hx hf
  have hΓ' : rectShore a b U v' ⊆ connectedComponentIn E y :=
    F'.shore_conn.isPreconnected.subset_connectedComponentIn hy hf'
  have hxy : y ∉ connectedComponentIn E x := by
    intro hc
    have h1 := carried_eq_of_level H isPreconnected_connectedComponentIn (h := h)
      (fun w hw => connectedComponentIn_subset E x hw) (mem_connectedComponentIn (hf x hx)) hc
    rw [F.shore_eq x hx, F'.shore_eq y hy] at h1
    exact hvv.ne h1
  obtain ⟨K, -, hKc, hKE, hK⟩ :=
    SeparatingContinuum.proof (closedRect a b) E hEc x (hf x hx) y (hf' y hy) hxy
  have hmeet : ∀ S : Set (closedRect a b), IsPreconnected S →
      (S ∩ rectShore a b U v).Nonempty → (S ∩ rectShore a b U v').Nonempty → (K ∩ S).Nonempty := by
    intro S hS h1 h2
    rw [inter_comm]
    exact hK S (subset_univ S) hS (h1.mono (inter_subset_inter_right S hΓ))
      (h2.mono (inter_subset_inter_right S hΓ'))
  have hfr : ∀ S : Set (closedRect a b), S ⊆ Eᶜ →
      Disjoint S (frontier (highRegion a b U v)) ∧
        Disjoint S (frontier (highRegion a b U v')) := fun S hS =>
    ⟨disjoint_left.2 fun z hz hfz => hS hz (hf z hfz),
      disjoint_left.2 fun z hz hfz => hS hz (hf' z hfz)⟩
  have hKsub : K ⊆ Eᶜ := hKE.subset_compl_right
  have hKG : (K ∩ highRegion a b U v).Nonempty := by
    obtain ⟨z, hzK, hzG⟩ := hmeet _ F.highConn.isPreconnected.closure
      ⟨x, frontier_subset_closure hx, hx⟩ ⟨y, subset_closure (ord.2.1 hy), hy⟩
    rw [closure_eq_self_union_frontier] at hzG
    exact ⟨z, hzK, hzG.resolve_right (disjoint_left.1 (hfr K hKsub).1 hzK)⟩
  have hKG' : (K ∩ (closure (highRegion a b U v'))ᶜ).Nonempty := by
    have hlo : ∀ z ∈ sideLo a b 1, U z.1 ≤ v := fun z hz => (hv.1 z hz).le
    obtain ⟨z, hzK, hzL⟩ := hmeet _ F'.lowConn.isPreconnected
      ⟨x, lowRegion_mono H.lt hlo hvv.le (F.shore_sub hx), hx⟩ ⟨y, F'.shore_sub hy, hy⟩
    refine ⟨z, hzK, fun hc => ?_⟩
    rw [closure_eq_self_union_frontier] at hc
    exact hc.elim (fun h => disjoint_left.1 F'.high_disj h hzL)
      (disjoint_left.1 (hfr K hKsub).2 hzK)
  obtain ⟨p, hp⟩ := hKc.nonempty
  set O := connectedComponentIn Eᶜ p with hO
  have hKO : K ⊆ O := hKc.isPreconnected.subset_connectedComponentIn hp hKsub
  have hOE : O ⊆ Eᶜ := connectedComponentIn_subset _ _
  refine ⟨O, ⟨⟨p, rfl⟩, ?_⟩, ⟨p, hKO hp⟩, ?_, ?_⟩
  · have hside : ∀ S : Set (closedRect a b), IsPreconnected S →
        (rectShore a b U v ∩ S).Nonempty → (rectShore a b U v' ∩ S).Nonempty →
          (K ∩ S).Nonempty := fun S hS h1 h2 => by
      rw [inter_comm] at h1 h2
      exact hmeet S hS h1 h2
    obtain ⟨q, hqK, hq⟩ := hside _ (isPreconnected_sideLo 0) F.left F'.left
    obtain ⟨r, hrK, hr⟩ := hside _ (isPreconnected_sideHi 0) F.right F'.right
    have hOb : Bornology.IsBounded O := isClosed_closure.isCompact.isBounded.subset subset_closure
    refine le_trans ?_ (Metric.dist_le_diam_of_mem hOb (hKO hqK) (hKO hrK))
    have h1 := PiLp.norm_apply_le (r.1 - q.1) 0
    rw [PiLp.sub_apply, show r.1 0 = b 0 from hr, show q.1 0 = a 0 from hq,
      Real.norm_eq_abs, ← dist_eq_norm, dist_comm] at h1
    exact (le_abs_self _).trans h1
  · exact subset_of_disjoint_frontier isPreconnected_connectedComponentIn (hfr O hOE).1
      (hKG.mono (inter_subset_inter_left _ hKO))
  · exact subset_compl_closure_of_disjoint_frontier isPreconnected_connectedComponentIn
      (hfr O hOE).2 (hKG'.mono (inter_subset_inter_left _ hKO))

end Shores

open Shores

/-- Step `u.shore.finite`, proof of Lemma 10.2. -/
theorem ShoreFinite.proof : ShoreFinite.Stmt := by
  intro a b f U A η H h n hn
  set V := {v ∈ shoreValues a b U | ∀ x ∈ rectShore a b U v, f x.1 = h} with hV
  have hU := continuousOn_carried H
  have key : ∀ t : Finset ℝ, ↑t ⊆ V → t.card ≤ n + 1 := by
    intro t ht
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp
    set s := t.erase (t.max' hne) with hs
    have hsucc : ∀ v ∈ s, ∃ v' ∈ V, v < v' ∧ ∀ w ∈ s, v < w → v' ≤ w := by
      intro v hv
      have hvt := Finset.mem_of_mem_erase hv
      have hlt : v < t.max' hne :=
        lt_of_le_of_ne (t.le_max' v hvt) (Finset.ne_of_mem_erase hv)
      have hne' : (t.filter fun w => v < w).Nonempty :=
        ⟨_, Finset.mem_filter.2 ⟨t.max'_mem hne, hlt⟩⟩
      have hm := Finset.mem_filter.1 ((t.filter fun w => v < w).min'_mem hne')
      exact ⟨_, ht hm.1, hm.2, fun w hw hvw => Finset.min'_le _ _
        (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hw, hvw⟩)⟩
    choose! σ hσV hσlt hσle using hsucc
    have hsV : ∀ v ∈ s, v ∈ V := fun v hv => ht (Finset.mem_of_mem_erase hv)
    have hcomp : ∀ v ∈ s, ∃ O ∈ largeComponents (fun x : closedRect a b => f x.1) h (b 0 - a 0),
        O.Nonempty ∧ O ⊆ highRegion a b U v ∧ O ⊆ (closure (highRegion a b U (σ v)))ᶜ :=
      fun v hv => exists_component_between H (hsV v hv).1 (hσV v hv).1 (hσlt v hv) (hsV v hv).2
        (hσV v hv).2
    choose! O hOl hOne hOG hOG' using hcomp
    have hdisj : ∀ v ∈ s, ∀ w ∈ s, v < w → O v ≠ O w := by
      intro v hv w hw hvw heq
      obtain ⟨z, hz⟩ := hOne w hw
      have h1 : z ∈ (closure (highRegion a b U (σ v)))ᶜ := hOG' v hv (heq ▸ hz)
      have h2 : z ∈ highRegion a b U (σ v) := by
        have h3 : z ∈ highRegion a b U w := hOG w hw hz
        rcases (hσle v hv w hw hvw).eq_or_lt with e | e
        · rw [e]; exact h3
        · exact highRegion_anti H.lt hU (fun x hx => ((hσV v hv).1.1 x hx).le) (hsV w hw).1
            e.le h3
      exact h1 (subset_closure h2)
    have hinj : InjOn O s := by
      intro v hv w hw heq
      rcases lt_trichotomy v w with h1 | h1 | h1
      · exact absurd heq (hdisj v hv w hw h1)
      · exact h1
      · exact absurd heq.symm (hdisj w hw v hv h1)
    have hcard : (s.card : ℕ∞) ≤ n := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← hinj.encard_image]
      refine (encard_le_encard ?_).trans hn
      rintro _ ⟨v, hv, rfl⟩
      exact hOl v hv
    have h1 : s.card ≤ n := by exact_mod_cast hcard
    have h2 : s.card = t.card - 1 := Finset.card_erase_of_mem (t.max'_mem hne)
    omega
  by_contra hlt
  have h2 : ((n + 2 : ℕ) : ℕ∞) ≤ V.encard := by
    have e : ((n + 2 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 + 1 := by push_cast; ring
    rw [e]
    exact Order.add_one_le_of_lt (not_le.1 hlt)
  obtain ⟨t, ht, htc⟩ := exists_subset_encard_eq h2
  have htf : t.Finite := finite_of_encard_eq_coe htc
  have h3 := key htf.toFinset (by simpa using ht)
  rw [htf.encard_eq_coe_toFinset_card] at htc
  have h4 : htf.toFinset.card = n + 2 := by exact_mod_cast htc
  omega

end PlanarASD
