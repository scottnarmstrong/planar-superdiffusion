module

public import PlanarASD.Proofs.Insertion.Shores.Sets
import PlanarASD.Proofs.Topology.Continua

/-!
# Approximation of `Γ_v` from both sides

Proof of `ShoreNear.Stmt` (`u.shore.near`, proof of Lemma 10.2). The countable base consists of the
balls of `↥B` around the points with rational coordinates; they are connected.
-/

public section

open Set Filter Topology

namespace PlanarASD

namespace Shores

variable {a b : Plane} {U : Plane → ℝ} {v : ℝ}

theorem isOpen_shoreValues (hab : ∀ i, a i < b i) (hU : ContinuousOn U (closedRect a b)) :
    IsOpen (shoreValues a b U) := by
  have hg := continuous_restrict_rect hU
  have hlo : IsCompact (sideLo a b 1) := (isClosed_sideLo 1).isCompact
  have hhi : IsCompact (sideHi a b 1) := (isClosed_sideHi 1).isCompact
  obtain ⟨p, hp, hmax⟩ := hlo.exists_isMaxOn (sideLo_one_nonempty hab) hg.continuousOn
  obtain ⟨q, hq, hmin⟩ := hhi.exists_isMinOn (sideHi_one_nonempty hab) hg.continuousOn
  have h : shoreValues a b U = Ioo (U p.1) (U q.1) := by
    ext v
    exact ⟨fun hv => ⟨hv.1 p hp, hv.2 q hq⟩, fun hv =>
      ⟨fun x hx => (hmax hx).trans_lt hv.1, fun x hx => hv.2.trans_le (hmin hx)⟩⟩
  rw [h]
  exact isOpen_Ioo

/-- The sets `K_w`, `w > v`, decrease to a set inside `K_v`; hence a compact set outside `K_v` is
outside `K_w` for some `w > v`, proof of Lemma 10.2. -/
private theorem exists_lowRegion_disjoint (hab : ∀ i, a i < b i)
    (hU : ContinuousOn U (closedRect a b)) (hv : v ∈ shoreValues a b U)
    {Γ : Set (closedRect a b)} (hΓ : IsCompact Γ) (hd : Disjoint Γ (lowRegion a b U v)) :
    ∃ w ∈ shoreValues a b U, v < w ∧ Disjoint Γ (lowRegion a b U w) := by
  have hlo : ∀ x ∈ sideLo a b 1, U x.1 ≤ v := fun x hx => (hv.1 x hx).le
  let ι := {w : ℝ // w ∈ shoreValues a b U ∧ v < w}
  have hne : Nonempty ι := by
    have h : ∀ᶠ w in 𝓝[>] v, w ∈ shoreValues a b U ∧ v < w :=
      (eventually_nhdsWithin_of_eventually_nhds
        ((isOpen_shoreValues hab hU).eventually_mem hv)).and self_mem_nhdsWithin
    obtain ⟨w, hw⟩ := h.exists
    exact ⟨⟨w, hw⟩⟩
  have hF : ∀ w : ι, ShoreFacts a b U w.1 := fun w => shoreFacts hab hU w.2.1
  have hmono : ∀ w w' : ι, w.1 ≤ w'.1 → lowRegion a b U w.1 ⊆ lowRegion a b U w'.1 :=
    fun w w' h => lowRegion_mono hab (fun x hx => (w.2.1.1 x hx).le) h
  have hdir : Directed (· ⊇ ·) fun w : ι => lowRegion a b U w.1 := by
    intro w w'
    rcases le_total w.1 w'.1 with h | h
    · exact ⟨w, Subset.rfl, hmono w w' h⟩
    · exact ⟨w', hmono w' w h, Subset.rfl⟩
  have hpre : IsPreconnected (⋂ w : ι, lowRegion a b U w.1) :=
    isPreconnected_iInter_of_directed hdir (fun w => (hF w).lowClosed.isCompact)
      fun w => (hF w).lowConn.isPreconnected
  have hsub : (⋂ w : ι, lowRegion a b U w.1) ⊆ lowRegion a b U v := by
    obtain ⟨s, hs⟩ := sideLo_one_nonempty hab
    have hmem : ∀ x ∈ sideLo a b 1, x ∈ ⋂ w : ι, lowRegion a b U w.1 :=
      fun x hx => mem_iInter.2 fun w => (hF w).sideLo_sub hx
    have hle : (⋂ w : ι, lowRegion a b U w.1) ⊆ {x : closedRect a b | U x.1 ≤ v} := by
      intro x hx
      change U x.1 ≤ v
      refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
      have h : ∀ᶠ w in 𝓝[>] v, w ∈ shoreValues a b U ∧ v < w ∧ w < c :=
        (eventually_nhdsWithin_of_eventually_nhds
          ((isOpen_shoreValues hab hU).eventually_mem hv)).and
          (eventually_nhdsWithin_of_forall (fun _ h => h) |>.and
            (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc)))
      obtain ⟨w, hw1, hw2, hw3⟩ := h.exists
      exact ((hF ⟨w, hw1, hw2⟩).low_le x (mem_iInter.1 hx ⟨w, hw1, hw2⟩)).trans hw3.le
    rw [lowRegion_eq hlo hs]
    exact hpre.subset_connectedComponentIn (hmem s hs) hle
  obtain ⟨w, hw⟩ := hΓ.elim_directed_family_closed (fun w : ι => lowRegion a b U w.1)
    (fun w => (hF w).lowClosed)
    (hd.mono_right hsub) hdir
  exact ⟨w.1, w.2.1, w.2.2, hw⟩

/-- A connected set that meets `G_w` and is not contained in it meets `Γ_w`. -/
theorem meets_shore {w : ℝ} {S : Set (closedRect a b)} (hS : IsPreconnected S)
    (h1 : (S ∩ highRegion a b U w).Nonempty) (h2 : ¬ S ⊆ highRegion a b U w) :
    (rectShore a b U w ∩ S).Nonempty := by
  by_contra h
  exact h2 (subset_of_disjoint_frontier hS (disjoint_left.2 fun x hx hx' => h ⟨x, hx', hx⟩) h1)

end Shores

open Shores

/-- Step `u.shore.near`, proof of Lemma 10.2. -/
theorem ShoreNear.proof : ShoreNear.Stmt := by
  intro a b U hab hU
  have := simplyConnectedSpace_rect hab
  set I := shoreValues a b U with hI
  -- for one connected set `D` there is at most one exceptional `v`
  set B : closedRect a b × ℚ → Set ℝ := fun i =>
    {v ∈ I | ¬ Metric.ball i.1 (i.2 : ℝ) ⊆ highRegion a b U v ∧
      ∀ w ∈ I, w < v → Metric.ball i.1 (i.2 : ℝ) ⊆ highRegion a b U w} with hB
  have hBsub : ∀ i, (B i).Subsingleton := by
    intro i v hv w hw
    rcases lt_trichotomy v w with h | h | h
    · exact absurd (hw.2.2 v hv.1 h) hv.2.1
    · exact h
    · exact absurd (hv.2.2 w hw.1 h) hw.2.1
  have hcount : (⋃ i ∈ ratPoints a b ×ˢ (univ : Set ℚ), B i).Countable :=
    ((countable_ratPoints a b).prod countable_univ).biUnion fun i _ => (hBsub i).countable
  refine hcount.mono ?_
  rintro v ⟨hv, hbad⟩
  by_contra hex
  refine hbad fun x hx Δ hΔ => ?_
  have F := shoreFacts hab hU hv
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hΔ
  obtain ⟨q, hq, hqx⟩ := ratPoints_inter_nonempty hab (Metric.isOpen_ball (x := x) (ε := ε / 3))
    ⟨x, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 3 < ε / 2 by linarith)
  set D := Metric.ball q (r : ℝ) with hD
  have hxD : x ∈ D := by
    rw [hD, Metric.mem_ball, dist_comm]
    exact (Metric.mem_ball.1 hqx).trans hr1
  have hDΔ : D ⊆ Δ := by
    intro z hz
    refine hball ?_
    have h1 := Metric.mem_ball.1 hz
    have h2 := Metric.mem_ball.1 hqx
    exact Metric.mem_ball.2 ((dist_triangle z q x).trans_lt (by linarith))
  have hDc : IsPreconnected D := isPreconnected_ball q r
  -- `D` meets `G_v`
  obtain ⟨x', hx'D, hx'G⟩ := mem_closure_iff.1 (frontier_subset_closure hx) D Metric.isOpen_ball
    hxD
  have hxG : x ∉ highRegion a b U v := fun h => disjoint_left.1 F.high_disj h (F.shore_sub hx)
  have hlo : ∀ z ∈ sideLo a b 1, U z.1 ≤ v := fun z hz => (hv.1 z hz).le
  have finish : ∀ w ∈ I, x' ∈ highRegion a b U w → ¬ D ⊆ highRegion a b U w →
      (rectShore a b U w ∩ Δ).Nonempty := fun w _ h1 h2 =>
    (meets_shore hDc ⟨x', hx'D, h1⟩ h2).mono
      (inter_subset_inter_right _ hDΔ)
  -- values below `v`
  have hbelow : ∀ᶠ w in 𝓝 v, w < v → (rectShore a b U w ∩ Δ).Nonempty := by
    have hex' : ∃ v0 ∈ I, v0 < v ∧ ¬ D ⊆ highRegion a b U v0 := by
      by_contra h
      push Not at h
      exact hex (mem_biUnion (x := (q, r)) ⟨hq, mem_univ _⟩ ⟨hv, fun hs => hxG (hs hxD), h⟩)
    obtain ⟨v0, hv0, hv0v, hv0D⟩ := hex'
    filter_upwards [eventually_gt_nhds hv0v, (isOpen_shoreValues hab hU).eventually_mem hv]
      with w hw1 hwI hwv
    refine finish w hwI (highRegion_anti hab hU (fun z hz => (hwI.1 z hz).le) hv hwv.le hx'G)
      fun h => hv0D (h.trans ?_)
    exact highRegion_anti hab hU (fun z hz => (hv0.1 z hz).le) hwI hw1.le
  -- values above `v`
  have habove : ∀ᶠ w in 𝓝 v, v < w → (rectShore a b U w ∩ Δ).Nonempty := by
    obtain ⟨t, ht⟩ := sideHi_one_nonempty hab
    have hpc : IsPathConnected (highRegion a b U v) :=
      F.highOpen.isConnected_iff_isPathConnected.1 F.highConn
    obtain ⟨γ, hγ⟩ := hpc.joinedIn x' hx'G t (F.sideHi_sub ht)
    have hΓc : IsCompact (range γ) := isCompact_range γ.continuous
    have hΓ : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    have hdis : Disjoint (range γ) (lowRegion a b U v) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ h
      exact disjoint_left.1 F.high_disj (hγ s) h
    obtain ⟨w1, hw1, hvw1, hdis1⟩ := exists_lowRegion_disjoint hab hU hv hΓc hdis
    filter_upwards [eventually_lt_nhds hvw1, (isOpen_shoreValues hab hU).eventually_mem hv]
      with w hww1 hwI hvw
    have Fw := shoreFacts hab hU hwI
    have hsub : range γ ⊆ highRegion a b U w := by
      have hGeq := highRegion_eq hab (fun z hz => (hwI.1 z hz).le) hwI.2 ht
      rw [hGeq]
      refine hΓ.subset_connectedComponentIn ⟨1, γ.target⟩ fun z hz h => ?_
      exact disjoint_left.1 hdis1 hz
        (lowRegion_mono hab (fun z hz => (hwI.1 z hz).le) hww1.le h)
    refine finish w hwI (hsub ⟨0, γ.source⟩) fun h => ?_
    exact disjoint_left.1 Fw.high_disj (h hxD)
      (lowRegion_mono hab hlo hvw.le (F.shore_sub hx))
  filter_upwards [hbelow, habove] with w h1 h2
  rcases lt_trichotomy w v with h | rfl | h
  · exact h1 h
  · exact ⟨x, hx, hDΔ hxD⟩
  · exact h2 h

end PlanarASD
