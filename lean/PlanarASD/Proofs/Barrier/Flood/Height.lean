module

public import PlanarASD.Proofs.Barrier.Flood.Sets
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! The function `P` of (8.2) and its arms, §8.1: `FloodHeightSets.Stmt`, `FloodHeightValues.Stmt`,
`FloodHeightCross.Stmt`, `FloodHeightOsc.Stmt`, `FloodHeightStable.Stmt` (Lemma 8.4) and
`FloodArms.Stmt` (Lemma 8.5). -/

public section

open Set Topology MeasureTheory

namespace PlanarASD.Flood

/-- The set whose supremum is `P x`. -/
private def heights (f : Plane → ℝ) (x : Plane) : Set ℝ :=
  insert (-(1 / 2)) {h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) | x ∉ floodIsland f h}

private theorem heights_le (f : Plane → ℝ) (x : Plane) : ∀ h ∈ heights f x, h ≤ 1 / 2 := by
  rintro h (rfl | ⟨h1, -⟩)
  · norm_num
  · exact h1.2.le

private theorem bddAbove_heights (f : Plane → ℝ) (x : Plane) : BddAbove (heights f x) :=
  ⟨1 / 2, heights_le f x⟩

theorem floodHeight_mem_Icc (f : Plane → ℝ) (x : Plane) :
    floodHeight f x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
  ⟨le_csSup (bddAbove_heights f x) (mem_insert _ _),
    csSup_le (insert_nonempty _ _) (heights_le f x)⟩

/-- A shore of the flood, at a height between `h` and `h'`. -/
private theorem escapes_of_shore {Γ U : Set Plane} {z w₀ : Plane} {s ρ : ℝ} (hΓ : IsCompact Γ)
    (hΓc : IsPreconnected Γ) (hd : 2 * ρ ≤ Metric.diam Γ) (hU : IsOpen U) (hΓU : Γ ⊆ U)
    (hw₀ : w₀ ∈ Γ) (hz : w₀ ∈ Metric.ball z s) (hsρ : s < ρ) : Escapes U z s ρ := by
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ Γ, ρ ≤ dist w z := by
    obtain ⟨w, hw, hmax⟩ := hΓ.exists_isMaxOn ⟨w₀, hw₀⟩
      (continuous_id.dist (continuous_const (y := z))).continuousOn
    refine ⟨w, hw, le_of_not_gt fun hc => ?_⟩
    have : Metric.diam Γ ≤ 2 * dist w z := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb => ?_
      have h1 : dist a z ≤ dist w z := hmax ha
      have h2 : dist b z ≤ dist w z := hmax hb
      linarith [dist_triangle_right a b z]
    linarith
  set C := connectedComponentIn U w₀ with hC
  have hΓC : Γ ⊆ C := hΓc.subset_connectedComponentIn hw₀ hΓU
  have hpc : IsPathConnected C :=
    (hU.connectedComponentIn.isConnected_iff_isPathConnected).mp
      ⟨⟨w₀, hΓC hw₀⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn w₀ (hΓC hw₀) w (hΓC hw)
  have h0 : dist (γ 0) z ≤ ρ := by
    rw [γ.source]
    exact (Metric.mem_ball.mp hz).le.trans hsρ.le
  have h1 : ρ ≤ dist (γ 1) z := by rwa [γ.target]
  obtain ⟨t, ht⟩ : ∃ t : unitInterval, dist (γ t) z = ρ :=
    mem_range_of_exists_le_of_exists_ge (γ.continuous.dist continuous_const) ⟨0, h0⟩ ⟨1, h1⟩
  refine ⟨⟨fun a => γ.extend (a.1 * t.1),
    γ.continuous_extend.comp (continuous_subtype_val.mul continuous_const)⟩, ?_, ?_, fun a => ?_⟩
  · show γ.extend (((0 : unitInterval) : ℝ) * t.1) ∈ Metric.closedBall z s
    rw [Set.Icc.coe_zero, zero_mul, γ.extend_zero]
    exact Metric.ball_subset_closedBall hz
  · show γ.extend (((1 : unitInterval) : ℝ) * t.1) ∈ Metric.sphere z ρ
    rw [Set.Icc.coe_one, one_mul, γ.extend_apply t.2]
    exact ht
  · show γ.extend (a.1 * t.1) ∈ U
    have : γ.extend (a.1 * t.1) ∈ range γ := by
      rw [← γ.extend_range]
      exact mem_range_self _
    obtain ⟨b, hb⟩ := this
    rw [← hb]
    exact connectedComponentIn_subset _ _ (hγ b)

/-- The heights at which a path in `{f > h}` escapes form an open set. -/
private theorem isOpen_escapes_gt {f : Plane → ℝ} (hf : Continuous f) (z : Plane) (s ρ : ℝ) :
    IsOpen {h | Escapes {x | h < f x} z s ρ} := by
  refine isOpen_iff_mem_nhds.mpr fun h ⟨c, h0, h1, hc⟩ => ?_
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hf.comp c.continuous).continuousOn
  refine Filter.mem_of_superset (Iio_mem_nhds (hc t)) fun h' hh' => ⟨c, h0, h1, fun a => ?_⟩
  exact lt_of_lt_of_le hh' (ht (mem_univ a))

private theorem isOpen_escapes_lt {f : Plane → ℝ} (hf : Continuous f) (z : Plane) (s ρ : ℝ) :
    IsOpen {h | Escapes {x | f x < h} z s ρ} := by
  refine isOpen_iff_mem_nhds.mpr fun h ⟨c, h0, h1, hc⟩ => ?_
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (hf.comp c.continuous).continuousOn
  refine Filter.mem_of_superset (Ioi_mem_nhds (hc t)) fun h' hh' => ⟨c, h0, h1, fun a => ?_⟩
  exact lt_of_le_of_lt (ht (mem_univ a)) hh'

end PlanarASD.Flood

namespace PlanarASD

open PlanarASD.Flood

/-- (8.3): `P x < h` implies `x ∈ U_h`, and `P x > h` implies `x ∉ U_h`. -/
theorem FloodHeightSets.proof : FloodHeightSets.Stmt := by
  intro f _ h hh x
  refine ⟨fun hlt => by_contra fun hx => ?_, fun hlt hx => ?_⟩
  · exact not_le.mpr hlt (le_csSup (bddAbove_heights f x) (mem_insert_of_mem _ ⟨hh, hx⟩))
  · obtain ⟨k, hk, hhk⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _)
      (show h < sSup (heights f x) from hlt)
    rcases hk with rfl | ⟨-, hk⟩
    · exact lt_asymm hhk hh.1
    · exact hk (floodIsland_mono f hhk.le hx)

/-- Lemma 8.4(i): the values of `P`; on `Γ_h` both `P` and `f` are equal to `h`. -/
theorem FloodHeightValues.proof : FloodHeightValues.Stmt := by
  intro f hf
  have hm1 : ∀ h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), -1 < h := fun h hh => by linarith [hh.1]
  refine ⟨floodHeight_mem_Icc f, fun x hx => ?_, fun x hx => ?_, fun h hh x hx => ?_⟩
  · refine le_antisymm (csSup_le (insert_nonempty _ _) ?_) (floodHeight_mem_Icc f x).1
    rintro k (rfl | ⟨hk, hxk⟩)
    · exact le_rfl
    · exact absurd (disk_subset_floodIsland hf (hm1 k hk) hx) hxk
  · refine le_antisymm (floodHeight_mem_Icc f x).2 (le_of_forall_lt_imp_le_of_dense fun k hk => ?_)
    rcases le_or_gt k (-(1 / 2)) with h1 | h1
    · exact h1.trans (floodHeight_mem_Icc f x).1
    · refine le_csSup (bddAbove_heights f x) (mem_insert_of_mem _ ⟨⟨h1, hk⟩, fun hc => ?_⟩)
      exact not_le.mpr (floodIsland_subset_ball hf (by linarith) hc : ‖x‖ < 5 / 4) hx
  · have h1 := hm1 h hh
    obtain ⟨-, -, -, hval, -⟩ := (FloodShores.proof f hf).2 h ⟨h1, by linarith [hh.2]⟩
    have hfx := hval x hx
    have hxsea := floodShore_subset_floodSea hf h1 hx
    have hxr : x ∈ floodRing :=
      ((FloodShores.proof f hf).2 h ⟨h1, by linarith [hh.2]⟩).2.2.1 hx
    have hxU : x ∉ floodIsland f h := fun hc =>
      disjoint_left.mp (disjoint_floodIsland_floodSea hf h1) hc hxsea
    refine ⟨le_antisymm ?_ (le_csSup (bddAbove_heights f x) (mem_insert_of_mem _ ⟨hh, hxU⟩)), hfx⟩
    refine le_of_forall_gt_imp_ge_of_dense fun k hk => ?_
    rcases le_or_gt (1 / 2) k with hk2 | hk2
    · exact (floodHeight_mem_Icc f x).2.trans hk2
    have hk1 : -1 < k := h1.trans hk
    -- `x` is in the island of the height `k`
    have hxk : x ∈ floodIsland f k := by
      have hnot : x ∉ floodable f k := by
        rintro (h5 | ⟨-, h5⟩)
        · linarith [hf.high x (le_antisymm hxr.2 h5), hh.2]
        · linarith
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp
        (isClosed_floodable hf k).isOpen_compl x hnot
      have hsub' : Metric.ball x δ ⊆ (floodSea f k)ᶜ :=
        hsub.trans (compl_subset_compl.mpr (floodSea_subset f k))
      obtain ⟨y, hyU, hy⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hx) δ hδ
      have hball : Metric.ball x δ ⊆ floodIsland f k := by
        have hy' : y ∈ floodIsland f k := floodIsland_mono f hk.le hyU
        rw [floodIsland_eq hf hk1] at hy' ⊢
        rw [connectedComponentIn_eq hy']
        exact (convex_ball x δ).isPreconnected.subset_connectedComponentIn
          (Metric.mem_ball'.mpr hy) hsub'
      exact hball (Metric.mem_ball_self hδ)
    refine csSup_le (insert_nonempty _ _) ?_
    rintro j (rfl | ⟨-, hxj⟩)
    · linarith [hh.1]
    · exact le_of_not_ge fun hc => hxj (floodIsland_mono f hc hxk)

/-- Lemma 8.4(ii): a connected set on which `P` takes values below and above `h` meets `Γ_h`. -/
theorem FloodHeightCross.proof : FloodHeightCross.Stmt := by
  intro f hf G h hG ⟨x, hx, hxh⟩ ⟨y, hy, hyh⟩
  have hh : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    ⟨(floodHeight_mem_Icc f x).1.trans_lt hxh, hyh.trans_le (floodHeight_mem_Icc f y).2⟩
  have h1 := (FloodHeightSets.proof f hf h hh x).1 hxh
  have h2 := (FloodHeightSets.proof f hf h hh y).2 hyh
  exact inter_frontier_nonempty (W := floodIsland f h) hG ⟨x, hx, h1⟩ ⟨y, hy, h2⟩

/-- Lemma 8.4(iii): `P` is continuous, and its oscillation is at most that of `f`. -/
theorem FloodHeightOsc.proof : FloodHeightOsc.Stmt := by
  intro f hf
  have hbdd : ∀ G : Set Plane, Bornology.IsBounded (f '' (G ∩ floodRing)) := fun G =>
    (isCompact_floodRing.image_of_continuousOn hf.continuousOn).isBounded.subset
      (image_mono inter_subset_right)
  have key : ∀ G : Set Plane, IsPreconnected G → ∀ x ∈ G, ∀ y ∈ G,
      dist (floodHeight f x) (floodHeight f y) ≤ osc f (G ∩ floodRing) := by
    intro G hG
    have hlt : ∀ x ∈ G, ∀ y ∈ G, floodHeight f x < floodHeight f y →
        floodHeight f y - floodHeight f x ≤ osc f (G ∩ floodRing) := by
      intro x hx y hy hxy
      have hsub : Ioo (floodHeight f x) (floodHeight f y) ⊆ f '' (G ∩ floodRing) := by
        intro h hh
        obtain ⟨z, hzG, hz⟩ := FloodHeightCross.proof f hf G h hG ⟨x, hx, hh.1⟩ ⟨y, hy, hh.2⟩
        have hh' : h ∈ Ioo (-1 : ℝ) 1 :=
          ⟨by linarith [(floodHeight_mem_Icc f x).1, hh.1],
            by linarith [(floodHeight_mem_Icc f y).2, hh.2]⟩
        obtain ⟨-, -, hring, hval, -⟩ := (FloodShores.proof f hf).2 h hh'
        exact ⟨z, ⟨hzG, hring hz⟩, hval z hz⟩
      rw [← Real.diam_Ioo hxy.le]
      exact Metric.diam_mono hsub (hbdd G)
    intro x hx y hy
    rcases lt_trichotomy (floodHeight f x) (floodHeight f y) with h | h | h
    · rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr h)]
      exact hlt x hx y hy h
    · rw [h, dist_self]
      exact Metric.diam_nonneg
    · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h)]
      exact hlt y hy x hx h
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_, fun G hG _ => ?_⟩
  · have hv := FloodHeightValues.proof f hf
    rcases lt_or_ge ‖x‖ (3 / 4) with h1 | h1
    · refine (continuousAt_const (y := -(1 / 2 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const h1] with y hy
      exact hv.2.1 y hy.le
    rcases lt_or_ge (5 / 4) ‖x‖ with h2 | h2
    · refine (continuousAt_const (y := (1 / 2 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt h2] with y hy
      exact hv.2.2.1 y hy.le
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousWithinAt_iff.mp (hf.continuousOn x ⟨h1, h2⟩)
      (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun {y} hy => ?_⟩
    have hosc : osc f (Metric.ball x δ ∩ floodRing) ≤ 2 * (ε / 3) := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨a, ⟨ha, har⟩, rfl⟩ _ ⟨b, ⟨hb, hbr⟩, rfl⟩
      linarith [dist_triangle_right (f a) (f b) (f x), (hfδ har ha).le, (hfδ hbr hb).le]
    have := key _ (convex_ball x δ).isPreconnected y hy x (Metric.mem_ball_self hδ)
    linarith
  · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact key G hG x hx y hy

/-- `P` changes at most as much as `f` on the ring. -/
theorem FloodHeightStable.proof : FloodHeightStable.Stmt := by
  intro f f' hf hf' δ hδ
  have hδ0 : 0 ≤ δ := by
    have h : unit ∈ floodRing := by
      constructor <;> rw [norm_unit] <;> norm_num
    exact (abs_nonneg _).trans (hδ _ h)
  have key : ∀ g g' : Plane → ℝ, IsLowHigh g → IsLowHigh g' →
      (∀ x ∈ floodRing, |g x - g' x| ≤ δ) → ∀ x, floodHeight g x ≤ floodHeight g' x + δ := by
    intro g g' hg hg' H x
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨h, h1, h2⟩ := exists_between hlt
    have hx' := (floodHeight_mem_Icc g' x).1
    have hx := (floodHeight_mem_Icc g x).2
    have hh : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have hhd : h - δ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have hU' := (FloodHeightSets.proof g' hg' (h - δ) hhd x).1 (by linarith)
    have hU := (FloodHeightSets.proof g hg h hh x).2 h2
    refine hU (floodIsland_subset_of_subset ?_ hU')
    refine union_subset_union_right _ fun y hy => ⟨hy.1, ?_⟩
    linarith [(abs_le.mp (H y hy.1)).2, hy.2]
  intro x
  have h1 := key f f' hf hf' hδ x
  have h2 := key f' f hf' hf (fun y hy => by rw [abs_sub_comm]; exact hδ y hy) x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Lemma 8.5: the oscillation of `P` near a mesh square and the heights with arms. -/
theorem FloodArms.proof : FloodArms.Stmt := by
  intro f hfc hf r k hr hr27
  set z := meshCentre r k with hz
  have arms : ∀ h : ℝ, (∃ x ∈ Metric.ball z (2 * r), floodHeight f x < h) →
      (∃ y ∈ Metric.ball z (2 * r), h < floodHeight f y) → HasArms f r (3 / 4) k h h := by
    rintro h ⟨x, hx, hxh⟩ ⟨y, hy, hyh⟩
    have hball := (convex_ball z (2 * r)).isPreconnected
    have shoreEsc : ∀ h' : ℝ, floodHeight f x < h' → h' < floodHeight f y → ∀ U : Set Plane,
        IsOpen U → (∀ w, f w = h' → w ∈ U) → Escapes U z (2 * r) (3 / 4) := by
      intro h' h1 h2 U hU hsub
      have hh' : h' ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [(floodHeight_mem_Icc f x).1], by linarith [(floodHeight_mem_Icc f y).2]⟩
      obtain ⟨hc, hcon, -, hval, hdiam⟩ := (FloodShores.proof f hf).2 h' hh'
      obtain ⟨w, hwb, hw⟩ := FloodHeightCross.proof f hf _ h' hball ⟨x, hx, h1⟩ ⟨y, hy, h2⟩
      exact escapes_of_shore hc hcon.isPreconnected (by linarith) hU
        (fun a ha => hsub a (hval a ha)) hw hwb (by linarith)
    obtain ⟨hp, hp1, hp2⟩ := exists_between hyh
    obtain ⟨hm, hm1, hm2⟩ := exists_between hxh
    exact ⟨shoreEsc hp (hxh.trans hp1) hp2 _ (isOpen_lt continuous_const hfc)
        fun w hw => show h < f w by rw [hw]; exact hp1,
      shoreEsc hm hm1 (hm2.trans hyh) _ (isOpen_lt hfc continuous_const)
        fun w hw => show f w < h by rw [hw]; exact hm2⟩
  refine ⟨arms, (isOpen_escapes_gt hfc _ _ _).inter (isOpen_escapes_lt hfc _ _ _), ?_⟩
  set S := floodHeight f '' Metric.ball z (2 * r) with hS
  have hne : S.Nonempty := (Metric.nonempty_ball.mpr (by positivity)).image _
  have hSb : Bornology.IsBounded S := (Metric.isBounded_Icc (-(1 / 2) : ℝ) (1 / 2)).subset
    (by rintro _ ⟨x, -, rfl⟩; exact floodHeight_mem_Icc f x)
  have hsub : Ioo (sInf S) (sSup S) ⊆
      {h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) | HasArms f r (3 / 4) k h h} := by
    intro h hh
    obtain ⟨_, ⟨x, hx, rfl⟩, hxh⟩ := exists_lt_of_csInf_lt hne hh.1
    obtain ⟨_, ⟨y, hy, rfl⟩, hyh⟩ := exists_lt_of_lt_csSup hne hh.2
    exact ⟨⟨(floodHeight_mem_Icc f x).1.trans_lt hxh, hyh.trans_le (floodHeight_mem_Icc f y).2⟩,
      arms h ⟨x, hx, hxh⟩ ⟨y, hy, hyh⟩⟩
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Real.volume_Ioo, ← Real.diam_eq hSb]
  rfl

end PlanarASD
