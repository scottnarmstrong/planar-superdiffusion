module

public import PlanarASD.Proofs.Insertion.Shores.Sets

/-!
# The stream is constant on `Γ_v`

Proof of `ShoreConstant.Stmt` (`u.shore.constant`, proof of Lemma 10.2). Instead of the covering by
small rectangles, two subsequences of end points are taken which converge.
-/

public section

open Set Filter Topology

namespace PlanarASD

open Shores

/-- For every `ε > 0` the stream oscillates by `ε` or more on only finitely many `Γ_v`. -/
private theorem finite_large_oscillation {a b : Plane} {f U : Plane → ℝ} {A η ε : ℝ}
    (H : CarriedData a b f U A η) (hε : 0 < ε) :
    {v ∈ shoreValues a b U | ∃ x ∈ rectShore a b U v, ∃ y ∈ rectShore a b U v,
      ε ≤ f x.1 - f y.1}.Finite := by
  by_contra hinf
  have := simplyConnectedSpace_rect H.lt
  have hU := continuousOn_carried H
  have hg := continuous_restrict_rect H.continuousOn
  set e := Set.Infinite.natEmbedding _ hinf with he
  choose x hx y hy hxy using fun n => (e n).2.2
  obtain ⟨⟨x0, y0⟩, -, φ, hφ, hlim⟩ := (isCompact_univ (X := closedRect a b × closedRect a b)
    ).tendsto_subseq (x := fun n => (x n, y n)) fun _ => mem_univ _
  have hxlim : Tendsto (fun n => x (φ n)) atTop (𝓝 x0) := (continuous_fst.tendsto _).comp hlim
  have hylim : Tendsto (fun n => y (φ n)) atTop (𝓝 y0) := (continuous_snd.tendsto _).comp hlim
  have hnear : ∀ z : closedRect a b, ∃ δ > 0, ∀ w ∈ Metric.ball z δ, |f w.1 - f z.1| < ε / 8 := by
    intro z
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hg z (ε / 8) (by linarith)
    exact ⟨δ, hδ, fun w hw => by simpa [Real.dist_eq] using h w hw⟩
  obtain ⟨δ, hδ, hδx⟩ := hnear x0
  obtain ⟨δ', hδ', hδy⟩ := hnear y0
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hxlim.eventually (Metric.ball_mem_nhds x0 hδ)).and
    (hylim.eventually (Metric.ball_mem_nhds y0 hδ')))
  set i := φ N with hi
  set j := φ (N + 1) with hj
  have hij : i ≠ j := (hφ N.lt_succ_self).ne
  have hxi : x i ∈ Metric.ball x0 δ := (hN N le_rfl).1
  have hyi : y i ∈ Metric.ball y0 δ' := (hN N le_rfl).2
  have hxj : x j ∈ Metric.ball x0 δ := (hN (N + 1) N.le_succ).1
  have hyj : y j ∈ Metric.ball y0 δ' := (hN (N + 1) N.le_succ).2
  set c := (f x0.1 + f y0.1) / 2 with hc
  have hgap : 3 * ε / 4 ≤ f x0.1 - f y0.1 := by
    have h1 := abs_lt.1 (hδx _ hxi)
    have h2 := abs_lt.1 (hδy _ hyi)
    have h3 := hxy i
    linarith [h1.1, h1.2, h2.1, h2.2]
  have habove : ∀ w ∈ Metric.ball x0 δ, c < f w.1 := fun w hw => by
    have h1 := abs_lt.1 (hδx _ hw)
    linarith [h1.1]
  have hbelow : ∀ w ∈ Metric.ball y0 δ', f w.1 < c := fun w hw => by
    have h1 := abs_lt.1 (hδy _ hw)
    linarith [h1.2]
  have hseg : ∀ (z p q : closedRect a b) (r : ℝ), p ∈ Metric.ball z r → q ∈ Metric.ball z r →
      ∃ S : Set (closedRect a b), IsPreconnected S ∧ p ∈ S ∧ q ∈ S ∧ S ⊆ Metric.ball z r := by
    intro z p q r hp hq
    obtain ⟨S, hS, hpS, hqS, hval⟩ := exists_segment p q
    refine ⟨S, hS, hpS, hqS, fun w hw => ?_⟩
    exact (convex_ball z.1 r).segment_subset hp hq (hval ▸ mem_image_of_mem _ hw)
  obtain ⟨S, hS, hxiS, hxjS, hSb⟩ := hseg x0 (x i) (x j) δ hxi hxj
  obtain ⟨T, hT, hyiT, hyjT, hTb⟩ := hseg y0 (y i) (y j) δ' hyi hyj
  set F : Set (closedRect a b) := {z | f z.1 = c} with hF
  have hFc : IsClosed F := isClosed_eq hg continuous_const
  obtain ⟨z, -, hsep⟩ := SeparatingComponent.proof (closedRect a b) F hFc (x i) (y i)
    (habove _ hxi).ne' (hbelow _ hyi).ne (by
      rintro R - hR ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩
      obtain ⟨w, hw, hwc⟩ := hR.intermediate_value h2 h1 hg.continuousOn
        ⟨(hbelow _ hyi).le, (habove _ hxi).le⟩
      exact ⟨w, hw, hwc⟩)
  set E := connectedComponentIn F z with hE
  have hEF : E ⊆ F := connectedComponentIn_subset _ _
  have Fi := shoreFacts H.lt hU (e i).2.1
  have Fj := shoreFacts H.lt hU (e j).2.1
  obtain ⟨p, hp, hpE⟩ := hsep _ (subset_univ _) Fi.shore_conn.isPreconnected
    ⟨x i, hx i, rfl⟩ ⟨y i, hy i, rfl⟩
  have hunion : IsPreconnected (S ∪ rectShore a b U (e j).1 ∪ T) := by
    refine (hS.union (x j) hxjS (hx j) Fj.shore_conn.isPreconnected).union (y j)
      (Or.inr (hy j)) hyjT hT
  obtain ⟨q, hq, hqE⟩ := hsep _ (subset_univ _) hunion
    ⟨x i, Or.inl (Or.inl hxiS), rfl⟩ ⟨y i, Or.inr hyiT, rfl⟩
  have hqj : q ∈ rectShore a b U (e j).1 := by
    rcases hq with (hq | hq) | hq
    · exact absurd (hEF hqE) (habove _ (hSb hq)).ne'
    · exact hq
    · exact absurd (hEF hqE) (hbelow _ (hTb hq)).ne
  have hUpq : U p.1 = U q.1 :=
    carried_eq_of_level H isPreconnected_connectedComponentIn (h := c) (fun w hw => hEF hw) hpE hqE
  rw [Fi.shore_eq p hp, Fj.shore_eq q hqj] at hUpq
  exact hij (e.injective (Subtype.ext hUpq))

/-- Step `u.shore.constant`, proof of Lemma 10.2. -/
theorem ShoreConstant.proof : ShoreConstant.Stmt := by
  intro a b f U A η H
  refine Set.Countable.mono ?_ (countable_iUnion fun n : ℕ =>
    (finite_large_oscillation H (Nat.one_div_pos_of_nat (n := n))).countable)
  rintro v ⟨hv, hne⟩
  obtain ⟨p, hp⟩ := (shoreFacts H.lt (continuousOn_carried H) hv).shore_conn.nonempty
  have h : ∃ q ∈ rectShore a b U v, f q.1 ≠ f p.1 := by
    by_contra h
    push Not at h
    exact hne ⟨f p.1, h⟩
  obtain ⟨q, hq, hqp⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hqp))
  refine mem_iUnion.2 ⟨n, hv, ?_⟩
  rcases le_total (f p.1) (f q.1) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hn
    exact ⟨q, hq, p, hp, hn.le⟩
  · rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hn
    exact ⟨p, hp, q, hq, hn.le⟩

end PlanarASD
