module

public import PlanarASD.Statements.Barrier.Flood
public import PlanarASD.Proofs.Topology.Continua
public import PlanarASD.Proofs.Topology.SeparationProofs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-! The flood of a ring, §8.1: `FloodSets.Stmt` and `FloodShores.Stmt` (Lemma 8.3). -/

public section

open Set Topology

namespace PlanarASD.Flood

theorem componentOf_mono {X : Type*} [TopologicalSpace X] {F F' : Set X} (h : F ⊆ F') (S : Set X) :
    componentOf F S ⊆ componentOf F' S :=
  iUnion₂_mono fun x _ => connectedComponentIn_mono x h

theorem floodSea_subset_of_subset {f f' : Plane → ℝ} {h h' : ℝ}
    (H : floodable f h ⊆ floodable f' h') : floodSea f h ⊆ floodSea f' h' :=
  componentOf_mono H _

theorem floodIsland_subset_of_subset {f f' : Plane → ℝ} {h h' : ℝ}
    (H : floodable f h ⊆ floodable f' h') : floodIsland f' h' ⊆ floodIsland f h :=
  componentOf_mono (compl_subset_compl.mpr (floodSea_subset_of_subset H)) _

theorem floodable_anti (f : Plane → ℝ) {h h' : ℝ} (hh : h ≤ h') :
    floodable f h' ⊆ floodable f h :=
  union_subset_union_right _ fun _ hx => ⟨hx.1, hh.trans hx.2⟩

theorem floodIsland_mono (f : Plane → ℝ) {h h' : ℝ} (hh : h ≤ h') :
    floodIsland f h ⊆ floodIsland f h' :=
  floodIsland_subset_of_subset (floodable_anti f hh)

theorem isCompact_floodRing : IsCompact floodRing := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 5 / 4)).subset
      fun x hx => mem_closedBall_zero_iff.mpr hx.2

theorem isClosed_floodable {f : Plane → ℝ} (hf : IsLowHigh f) (h : ℝ) :
    IsClosed (floodable f h) :=
  (isClosed_le continuous_const continuous_norm).union
    (hf.continuousOn.preimage_isClosed_of_isClosed isCompact_floodRing.isClosed isClosed_Ici)

theorem notMem_floodable {f : Plane → ℝ} (hf : IsLowHigh f) {h : ℝ} (hh : -1 < h) {x : Plane}
    (hx : ‖x‖ ≤ 3 / 4) : x ∉ floodable f h := by
  rintro (h1 | ⟨h1, h2⟩)
  · have : (5 / 4 : ℝ) ≤ ‖x‖ := h1
    linarith
  · linarith [hf.low x (le_antisymm hx h1.1)]

/-- A point of the plane of norm one. -/
noncomputable def unit : Plane := EuclideanSpace.single 0 1

theorem norm_unit : ‖unit‖ = 1 := by simp [unit]

theorem floodSea_eq (f : Plane → ℝ) (h : ℝ) :
    floodSea f h = connectedComponentIn (floodable f h) ((2 : ℝ) • unit) := by
  refine componentOf_eq_connectedComponentIn
    (ExteriorConnected.proof (5 / 4) (by norm_num)).isPreconnected subset_union_left ?_
  show (5 / 4 : ℝ) ≤ ‖(2 : ℝ) • unit‖
  rw [norm_smul, norm_unit]
  norm_num

theorem exterior_subset_floodSea (f : Plane → ℝ) (h : ℝ) :
    {x | 5 / 4 ≤ ‖x‖} ⊆ floodSea f h := by
  rw [floodSea_eq]
  refine (ExteriorConnected.proof (5 / 4) (by norm_num)).isPreconnected.subset_connectedComponentIn
    ?_ subset_union_left
  show (5 / 4 : ℝ) ≤ ‖(2 : ℝ) • unit‖
  rw [norm_smul, norm_unit]
  norm_num

theorem floodSea_subset (f : Plane → ℝ) (h : ℝ) : floodSea f h ⊆ floodable f h := by
  rw [floodSea_eq]
  exact connectedComponentIn_subset _ _

theorem isClosed_floodSea {f : Plane → ℝ} (hf : IsLowHigh f) (h : ℝ) :
    IsClosed (floodSea f h) := by
  rw [floodSea_eq]
  exact isClosed_connectedComponentIn_of_isClosed (isClosed_floodable hf h) _

theorem isConnected_floodSea (f : Plane → ℝ) (h : ℝ) : IsConnected (floodSea f h) := by
  have hm : (2 : ℝ) • unit ∈ floodSea f h := by
    refine exterior_subset_floodSea f h ?_
    show (5 / 4 : ℝ) ≤ ‖(2 : ℝ) • unit‖
    rw [norm_smul, norm_unit]
    norm_num
  refine ⟨⟨_, hm⟩, ?_⟩
  rw [floodSea_eq]
  exact isPreconnected_connectedComponentIn

theorem disk_subset_compl {f : Plane → ℝ} (hf : IsLowHigh f) {h : ℝ} (hh : -1 < h) :
    {x : Plane | ‖x‖ ≤ 3 / 4} ⊆ (floodSea f h)ᶜ :=
  fun _ hx hs => notMem_floodable hf hh hx (floodSea_subset f h hs)

private theorem disk_eq : {x : Plane | ‖x‖ ≤ 3 / 4} = Metric.closedBall 0 (3 / 4) := by
  ext x
  simp

private theorem isPreconnected_disk : IsPreconnected {x : Plane | ‖x‖ ≤ 3 / 4} := by
  rw [disk_eq]
  exact (convex_closedBall 0 (3 / 4)).isPreconnected

theorem floodIsland_eq {f : Plane → ℝ} (hf : IsLowHigh f) {h : ℝ} (hh : -1 < h) :
    floodIsland f h = connectedComponentIn (floodSea f h)ᶜ 0 :=
  componentOf_eq_connectedComponentIn isPreconnected_disk (disk_subset_compl hf hh)
    (by show ‖(0 : Plane)‖ ≤ 3 / 4; rw [norm_zero]; norm_num)

theorem disk_subset_floodIsland {f : Plane → ℝ} (hf : IsLowHigh f) {h : ℝ} (hh : -1 < h) :
    {x : Plane | ‖x‖ ≤ 3 / 4} ⊆ floodIsland f h := by
  rw [floodIsland_eq hf hh]
  exact isPreconnected_disk.subset_connectedComponentIn
    (by show ‖(0 : Plane)‖ ≤ 3 / 4; rw [norm_zero]; norm_num) (disk_subset_compl hf hh)

theorem isOpen_floodIsland {f : Plane → ℝ} (hf : IsLowHigh f) {h : ℝ} (hh : -1 < h) :
    IsOpen (floodIsland f h) := by
  rw [floodIsland_eq hf hh]
  exact (isClosed_floodSea hf h).isOpen_compl.connectedComponentIn

theorem isPreconnected_floodIsland {f : Plane → ℝ} (hf : IsLowHigh f) {h : ℝ} (hh : -1 < h) :
    IsPreconnected (floodIsland f h) := by
  rw [floodIsland_eq hf hh]
  exact isPreconnected_connectedComponentIn

theorem disjoint_floodIsland_floodSea {f : Plane → ℝ} (hf : IsLowHigh f) {h : ℝ} (hh : -1 < h) :
    Disjoint (floodIsland f h) (floodSea f h) := by
  rw [floodIsland_eq hf hh]
  exact disjoint_left.mpr fun _ hx => connectedComponentIn_subset _ _ hx

theorem floodShore_subset_floodSea {f : Plane → ℝ} (hf : IsLowHigh f) {h : ℝ} (hh : -1 < h) :
    floodShore f h ⊆ floodSea f h := by
  have e : floodShore f h = frontier (floodIsland f h) := rfl
  rw [e, floodIsland_eq hf hh]
  refine (frontier_connectedComponentIn_subset_compl
    (isClosed_floodSea hf h).isOpen_compl _).trans ?_
  rw [compl_compl]

theorem floodIsland_subset_ball {f : Plane → ℝ} (hf : IsLowHigh f) {h : ℝ} (hh : -1 < h) :
    floodIsland f h ⊆ {x | ‖x‖ < 5 / 4} := fun x hx => by
  show ‖x‖ < 5 / 4
  exact lt_of_not_ge fun hc => disjoint_left.mp (disjoint_floodIsland_floodSea hf hh) hx
    (exterior_subset_floodSea f h hc)

/-- Each ray from the origin meets the shore outside the disk of radius `3/4`. -/
theorem exists_ray_mem_floodShore {f : Plane → ℝ} (hf : IsLowHigh f) {h : ℝ} (hh : -1 < h)
    {u : Plane} (hu : ‖u‖ = 1) : ∃ t : ℝ, 3 / 4 < t ∧ t • u ∈ floodShore f h := by
  have hS : IsPreconnected ((fun t : ℝ => t • u) '' Icc 0 2) :=
    isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
  have h0 : (0 : Plane) ∈ floodIsland f h :=
    disk_subset_floodIsland hf hh (by show ‖(0 : Plane)‖ ≤ 3 / 4; rw [norm_zero]; norm_num)
  have h2 : (2 : ℝ) • u ∉ floodIsland f h := fun hc => by
    have : ‖(2 : ℝ) • u‖ < 5 / 4 := floodIsland_subset_ball hf hh hc
    rw [norm_smul, hu] at this
    norm_num at this
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := inter_frontier_nonempty (W := floodIsland f h) hS
    ⟨0, ⟨0, ⟨le_rfl, zero_le_two⟩, zero_smul _ _⟩, h0⟩
    ⟨(2 : ℝ) • u, ⟨2, ⟨zero_le_two, le_rfl⟩, rfl⟩, h2⟩
  refine ⟨t, lt_of_not_ge fun hc => ?_, hz⟩
  have hzU : t • u ∉ floodIsland f h := by
    rw [(isOpen_floodIsland hf hh).frontier_eq] at hz
    exact hz.2
  refine hzU (disk_subset_floodIsland hf hh ?_)
  show ‖t • u‖ ≤ 3 / 4
  rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1]
  exact hc

end PlanarASD.Flood

namespace PlanarASD

open PlanarASD.Flood

/-- The first properties of the sets `K_h`, `U_h`, `Γ_h`, §8.1. -/
theorem FloodSets.proof : FloodSets.Stmt := by
  intro f hf h hh
  have h1 : -1 < h := hh.1
  have hd : {x : Plane | ‖x‖ ≤ 3 / 4} ⊆ floodIsland f h := disk_subset_floodIsland hf h1
  refine ⟨⟨isClosed_floodSea hf h, isConnected_floodSea f h, exterior_subset_floodSea f h,
      floodSea_subset f h, ?_⟩, isOpen_floodIsland hf h1,
    ⟨⟨0, hd (by show ‖(0 : Plane)‖ ≤ 3 / 4; rw [norm_zero]; norm_num)⟩,
      isPreconnected_floodIsland hf h1⟩, hd, disjoint_floodIsland_floodSea hf h1,
    floodShore_subset_floodSea hf h1⟩
  exact disjoint_left.mpr fun x hx hx' => disk_subset_compl hf h1 hx' hx

/-- Lemma 8.3: `U_h` increases with `h`, and `Γ_h` is a connected part of `{f = h}` in the ring. -/
theorem FloodShores.proof : FloodShores.Stmt := by
  intro f hf
  refine ⟨fun h h' h1 h2 _ => ⟨floodIsland_mono f h2.le,
    floodIsland_subset_ball hf (h1.trans h2)⟩, fun h hh => ?_⟩
  have h1 : -1 < h := hh.1
  have hsea := floodShore_subset_floodSea hf h1
  have hclos : floodShore f h ⊆ Metric.closedBall 0 (5 / 4) := by
    refine frontier_subset_closure.trans (closure_minimal ?_ Metric.isClosed_closedBall)
    exact fun x hx => mem_closedBall_zero_iff.mpr (floodIsland_subset_ball hf h1 hx).le
  have hcpt : IsCompact (floodShore f h) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (Metric.isBounded_closedBall.subset hclos)
  have hgt : ∀ x ∈ floodShore f h, 3 / 4 < ‖x‖ := fun x hx =>
    lt_of_not_ge fun hc => notMem_floodable hf h1 hc (floodSea_subset f h (hsea hx))
  have hring : floodShore f h ⊆ floodRing := fun x hx =>
    ⟨(hgt x hx).le, mem_closedBall_zero_iff.mp (hclos hx)⟩
  have hval : ∀ x ∈ floodShore f h, f x = h := by
    intro x hx
    have hxr := hring hx
    have hge : h ≤ f x := by
      rcases floodSea_subset f h (hsea hx) with h5 | h5
      · linarith [hf.high x (le_antisymm hxr.2 h5), hh.2]
      · exact h5.2
    refine le_antisymm (le_of_not_gt fun hgt' => ?_) hge
    -- a disk around `x` is flooded, so `x` is not on the shore
    have hev : ∀ᶠ y in 𝓝 x, y ∈ floodable f h := by
      have h3 : ∀ᶠ y in 𝓝[floodRing] x, h < f y :=
        (hf.continuousOn x hxr).eventually_const_lt hgt'
      rw [eventually_nhdsWithin_iff] at h3
      have h4 : ∀ᶠ y in 𝓝 x, 3 / 4 < ‖y‖ :=
        continuous_norm.continuousAt.eventually_const_lt (hgt x hx)
      filter_upwards [h3, h4] with y hy hy'
      rcases le_or_gt (5 / 4) ‖y‖ with h5 | h5
      · exact Or.inl h5
      · have hyr : y ∈ floodRing := ⟨hy'.le, h5.le⟩
        exact Or.inr ⟨hyr, (hy hyr).le⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hball : Metric.ball x δ ⊆ floodSea f h := by
      have hxs := hsea hx
      rw [floodSea_eq] at hxs ⊢
      rw [connectedComponentIn_eq hxs]
      exact (convex_ball x δ).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hδ) hsub
    obtain ⟨y, hyU, hy⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hx) δ hδ
    exact disjoint_left.mp (disjoint_floodIsland_floodSea hf h1) hyU
      (hball (Metric.mem_ball'.mpr hy))
  have hu : ‖-unit‖ = 1 := by rw [norm_neg, norm_unit]
  obtain ⟨t, ht, htm⟩ := exists_ray_mem_floodShore hf h1 norm_unit
  obtain ⟨s, hs, hsm⟩ := exists_ray_mem_floodShore hf h1 hu
  refine ⟨hcpt, ⟨⟨_, htm⟩, ?_⟩, hring, hval, ?_⟩
  · exact FrontierConnected.proof Plane (floodSea f h) (isClosed_floodSea hf h)
      (isConnected_floodSea f h).isPreconnected 0 |> fun H => by
        have e : floodShore f h = frontier (floodIsland f h) := rfl
        rw [e, floodIsland_eq hf h1]
        exact H
  · refine le_trans ?_ (Metric.dist_le_diam_of_mem hcpt.isBounded htm hsm)
    rw [dist_eq_norm, smul_neg, sub_neg_eq_add, ← add_smul, norm_smul, norm_unit, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith

end PlanarASD
