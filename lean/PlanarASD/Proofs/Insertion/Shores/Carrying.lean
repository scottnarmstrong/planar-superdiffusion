module

public import PlanarASD.Proofs.Insertion.Shores.Signs
import PlanarASD.Proofs.Topology.ContourDistance
import PlanarASD.Proofs.Topology.Continua

/-!
# The contours that carry the function

Proof of `CarryingContours.Stmt` (Lemma 10.2).
-/

public section

open MeasureTheory Set Filter Topology

namespace PlanarASD

namespace Shores

variable {a b : Plane} {f U : Plane → ℝ} {A η : ℝ}

/-- The two sides of `Γ_v`, sorted by the sign of the stream: `P` is where it is larger than `h`,
`M` where it is smaller, and `up` says that `P` is on the side `G_v`. -/
private structure Sides (a b : Plane) (f U : Plane → ℝ) (v h : ℝ) (up : Bool)
    (P M : Set (closedRect a b)) : Prop where
  level : ∀ x ∈ rectShore a b U v, f x.1 = h
  openP : IsOpen P
  openM : IsOpen M
  connP : IsPreconnected P
  connM : IsPreconnected M
  above : ∀ x ∈ P, h < f x.1
  below : ∀ x ∈ M, f x.1 < h
  clP : rectShore a b U v ⊆ closure P
  clM : rectShore a b U v ⊆ closure M
  sideP : if up then P ⊆ highRegion a b U v else P ⊆ (closure (highRegion a b U v))ᶜ
  sideM : if up then M ⊆ (closure (highRegion a b U v))ᶜ else M ⊆ highRegion a b U v

private theorem exists_sides (H : CarriedData a b f U A η) :
    {v ∈ shoreValues a b U | ¬ ∃ (h : ℝ) (up : Bool) (P M : Set (closedRect a b)),
      Sides a b f U v h up P M}.Countable := by
  refine (ShoreSigns.proof a b f U A η H).mono ?_
  rintro v ⟨hv, hbad⟩
  refine ⟨hv, fun ⟨h, up, O, O', hf, hO, hs, hO', hs'⟩ => hbad ?_⟩
  obtain ⟨hOo, -, hOc, -⟩ := IsShoreSide.isOpen_nonempty H.continuousOn hO
  obtain ⟨hOo', -, hOc', -⟩ := IsShoreSide.isOpen_nonempty H.continuousOn hO'
  classical
  by_cases hup : up
  · exact ⟨h, true, O, O', hf, hOo, hOo', hOc, hOc', hs, hs', hO.closure, hO'.closure,
      hO.above hup, hO'.below (not_not_intro hup)⟩
  · exact ⟨h, false, O, O', hf, hOo, hOo', hOc, hOc', hs, hs', hO.closure, hO'.closure,
      hO.below hup, hO'.above hup⟩

/-- Two sets `Γ_v`, `Γ_w` with the heights `hv < hw` lie in one connected component of
`{hv ≤ ψ ≤ hw}`, if the negative side of `Γ_w` meets `Γ_v` and the positive side of `Γ_v` meets
`Γ_w`; proof of Lemma 10.2. -/
private theorem contourDist_le_of_meets (H : CarriedData a b f U A η)
    {Γ Γ' P M : Set (closedRect a b)} {h h' : ℝ} (hh : h < h') (hΓ : IsPreconnected Γ)
    (hΓ' : IsPreconnected Γ') (hf : ∀ x ∈ Γ, f x.1 = h) (hf' : ∀ x ∈ Γ', f x.1 = h')
    (hP : IsPreconnected P) (hM : IsPreconnected M) (hPf : ∀ x ∈ P, h < f x.1)
    (hMf : ∀ x ∈ M, f x.1 < h') (hPcl : Γ ⊆ closure P) (hMcl : Γ' ⊆ closure M)
    (hMΓ : (M ∩ Γ).Nonempty) (hPΓ : (P ∩ Γ').Nonempty) {x y : closedRect a b} (hx : x ∈ Γ)
    (hy : y ∈ Γ') : contourDist f (closedRect a b) x.1 y.1 ≤ h' - h := by
  have := simplyConnectedSpace_rect H.lt
  have hg := continuous_restrict_rect H.continuousOn
  set E : Set (closedRect a b) := (fun z => f z.1) ⁻¹' Icc h h' with hE
  have hEc : IsCompact E := (isClosed_Icc.preimage hg).isCompact
  have hΓE : Γ ⊆ E := fun z hz => ⟨(hf z hz).ge, (hf z hz).le.trans hh.le⟩
  have hΓ'E : Γ' ⊆ E := fun z hz => ⟨hh.le.trans (hf' z hz).ge, (hf' z hz).le⟩
  have hsame : y ∈ connectedComponentIn E x := by
    by_contra hxy
    obtain ⟨K, -, hKc, hKE, hK⟩ := SeparatingContinuum.proof (closedRect a b) E hEc x (hΓE hx)
      y (hΓ'E hy) hxy
    have hΓC : Γ ⊆ connectedComponentIn E x := hΓ.subset_connectedComponentIn hx hΓE
    have hΓ'C : Γ' ⊆ connectedComponentIn E y := hΓ'.subset_connectedComponentIn hy hΓ'E
    have h1 : IsPreconnected (M ∪ Γ') :=
      hM.subset_closure subset_union_left (union_subset subset_closure hMcl)
    have h2 : IsPreconnected (P ∪ Γ) :=
      hP.subset_closure subset_union_left (union_subset subset_closure hPcl)
    obtain ⟨z, hz, hzK⟩ : ∃ z ∈ M, z ∈ K := by
      obtain ⟨w, hwM, hwΓ⟩ := hMΓ
      obtain ⟨z, hz, hzK⟩ := hK _ (subset_univ _) h1 ⟨w, Or.inl hwM, hΓC hwΓ⟩
        ⟨y, Or.inr hy, hΓ'C hy⟩
      exact ⟨z, hz.resolve_right fun c => disjoint_left.1 hKE hzK (hΓ'E c), hzK⟩
    obtain ⟨z', hz', hz'K⟩ : ∃ z ∈ P, z ∈ K := by
      obtain ⟨w, hwP, hwΓ⟩ := hPΓ
      obtain ⟨z', hz', hz'K⟩ := hK _ (subset_univ _) h2 ⟨x, Or.inr hx, hΓC hx⟩
        ⟨w, Or.inl hwP, hΓ'C hwΓ⟩
      exact ⟨z', hz'.resolve_right fun c => disjoint_left.1 hKE hz'K (hΓE c), hz'K⟩
    have hlow : f z.1 < h := lt_of_not_ge fun c =>
      disjoint_left.1 hKE hzK ⟨c, (hMf z hz).le⟩
    have hhigh : h' < f z'.1 := lt_of_not_ge fun c =>
      disjoint_left.1 hKE hz'K ⟨(hPf z' hz').le, c⟩
    obtain ⟨w, hwK, hw⟩ := hKc.isPreconnected.intermediate_value hzK hz'K hg.continuousOn
      (show h ∈ Icc (f z.1) (f z'.1) from ⟨hlow.le, hh.le.trans hhigh.le⟩)
    exact disjoint_left.1 hKE hwK ⟨hw.ge, hw.le.trans hh.le⟩
  set C := connectedComponentIn E x with hC
  have hCc : IsCompact C :=
    (isClosed_connectedComponentIn_of_isClosed hEc.isClosed x).isCompact
  have hconn : IsConnected (Subtype.val '' C) :=
    ⟨⟨x.1, x, mem_connectedComponentIn (hΓE hx), rfl⟩,
      isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn⟩
  have hle : ∀ i, a i ≤ b i := fun i => (H.lt i).le
  refine (((ContourDistance.proof a b f hle H.continuousOn).2.1 x.1 x.2 y.1 y.2).2.2.1 _
    (Subtype.coe_image_subset _ _) (hCc.image continuous_subtype_val) hconn
    ⟨x, mem_connectedComponentIn (hΓE hx), rfl⟩ ⟨y, hsame, rfl⟩).trans ?_
  refine Metric.diam_le_of_forall_dist_le (sub_nonneg.2 hh.le) ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have h1 : f z.1 ∈ Icc h h' := connectedComponentIn_subset E x hz
  have h2 : f w.1 ∈ Icc h h' := connectedComponentIn_subset E x hw
  exact Real.dist_le_of_mem_Icc h1 h2

/-- The data which are chosen for `v`, proof of Lemma 10.2: two rational points on the two sides,
the distance `1 / (n + 1)`, and the side of the positive set. -/
private structure Good (a b : Plane) (f U : Plane → ℝ) (p q : closedRect a b) (n : ℕ) (up : Bool)
    (v h : ℝ) : Prop where
  value : v ∈ shoreValues a b U
  sides : ∃ P M : Set (closedRect a b), Sides a b f U v h up P M ∧ p ∈ P ∧ q ∈ M
  away : ∀ x ∈ rectShore a b U v, (1 : ℝ) / (n + 1) ≤ dist x p ∧ (1 : ℝ) / (n + 1) ≤ dist x q ∧
    a 1 + 1 / (n + 1) ≤ x.1 1 ∧ x.1 1 ≤ b 1 - 1 / (n + 1)

private theorem exists_good (H : CarriedData a b f U A η) {v h : ℝ} {up : Bool}
    {P M : Set (closedRect a b)} (hv : v ∈ shoreValues a b U) (S : Sides a b f U v h up P M) :
    ∃ p ∈ ratPoints a b, ∃ q ∈ ratPoints a b, ∃ n : ℕ, Good a b f U p q n up v h := by
  have F := shoreFacts H.lt (continuousOn_carried H) hv
  obtain ⟨x0, hx0⟩ := F.shore_conn.nonempty
  have hne : ∀ O : Set (closedRect a b), rectShore a b U v ⊆ closure O → O.Nonempty :=
    fun O hO => closure_nonempty_iff.1 ⟨x0, hO hx0⟩
  obtain ⟨p, hpr, hp⟩ := ratPoints_inter_nonempty H.lt S.openP (hne _ S.clP)
  obtain ⟨q, hqr, hq⟩ := ratPoints_inter_nonempty H.lt S.openM (hne _ S.clM)
  have hcont : Continuous fun x : closedRect a b =>
      min (min (dist x p) (dist x q)) (min (x.1 1 - a 1) (b 1 - x.1 1)) := by
    have h1 : Continuous fun x : closedRect a b => x.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    exact ((continuous_id.dist continuous_const).min (continuous_id.dist continuous_const)).min
      ((h1.sub continuous_const).min (continuous_const.sub h1))
  obtain ⟨z, hz, hmin⟩ := F.shore_compact.exists_isMinOn ⟨x0, hx0⟩ hcont.continuousOn
  have hpos : 0 < min (min (dist z p) (dist z q)) (min (z.1 1 - a 1) (b 1 - z.1 1)) := by
    have hzf := S.level z hz
    refine lt_min (lt_min (dist_pos.2 fun c => ?_) (dist_pos.2 fun c => ?_))
      (lt_min (sub_pos.2 ?_) (sub_pos.2 ?_))
    · exact (S.above p hp).ne' (c ▸ hzf)
    · exact (S.below q hq).ne (c ▸ hzf)
    · refine lt_of_le_of_ne (z.2 1).1 fun c => ?_
      have h1 := hv.1 z c.symm
      rw [F.shore_eq z hz] at h1
      exact lt_irrefl _ h1
    · refine lt_of_le_of_ne (z.2 1).2 fun c => ?_
      have h1 := hv.2 z c
      rw [F.shore_eq z hz] at h1
      exact lt_irrefl _ h1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  refine ⟨p, hpr, q, hqr, n, hv, ⟨P, M, S, hp, hq⟩, fun x hx => ?_⟩
  have h1 := hn.le.trans (hmin hx)
  obtain ⟨h2, h3⟩ := le_min_iff.1 h1
  obtain ⟨h4, h5⟩ := le_min_iff.1 h2
  obtain ⟨h6, h7⟩ := le_min_iff.1 h3
  exact ⟨h4, h5, by linarith, by linarith⟩

/-- A side of `Γ_v` which meets `G_w` and the exterior of `G_w` meets `Γ_w`. -/
private theorem meets_of_points {w : ℝ} {O : Set (closedRect a b)} (hO : IsPreconnected O)
    (h1 : (O ∩ highRegion a b U w).Nonempty) {z : closedRect a b} (hz : z ∈ O)
    (hzG : z ∈ (closure (highRegion a b U w))ᶜ) : (O ∩ rectShore a b U w).Nonempty := by
  rw [inter_comm]
  exact meets_shore hO h1 fun h => hzG (subset_closure (h hz))

private theorem meets_of_closure {w : ℝ} {O Γ : Set (closedRect a b)}
    (hG : IsOpen (highRegion a b U w)) (hcl : Γ ⊆ closure O) {x : closedRect a b} (hx : x ∈ Γ)
    (hxG : x ∈ highRegion a b U w) : (O ∩ highRegion a b U w).Nonempty := by
  rw [inter_comm]
  exact mem_closure_iff.1 (hcl hx) _ hG hxG

/-- Proof of Lemma 10.2: the heights are strictly monotone in `v`, and
`|v - v'| ≤ A |h(v) - h(v')|^η`. -/
private theorem height_compare (H : CarriedData a b f U A η) {p q : closedRect a b} {n m : ℕ}
    {up : Bool} {v w h k : ℝ} (hv : Good a b f U p q n up v h) (hw : Good a b f U p q m up w k)
    (hvw : v < w) :
    (if up then h < k else k < h) ∧ |v - w| ≤ A * |h - k| ^ η := by
  have hU := continuousOn_carried H
  have F := shoreFacts H.lt hU hv.value
  have F' := shoreFacts H.lt hU hw.value
  have ord := ShoreOrder.proof a b U H.lt hU v hv.value w hw.value hvw
  obtain ⟨P, M, S, hp, hq⟩ := hv.sides
  obtain ⟨P', M', S', hp', hq'⟩ := hw.sides
  obtain ⟨x, hx⟩ := F.shore_conn.nonempty
  obtain ⟨y, hy⟩ := F'.shore_conn.nonempty
  have hUx := F.shore_eq x hx
  have hUy := F'.shore_eq y hy
  have finish : ∀ d : ℝ, contourDist f (closedRect a b) x.1 y.1 ≤ d →
      |v - w| ≤ A * d ^ η := by
    intro d hd
    have h0 : 0 ≤ contourDist f (closedRect a b) x.1 y.1 :=
      (abs_nonneg _).trans ((ContourDistance.proof a b f (fun i => (H.lt i).le)
        H.continuousOn).2.1 x.1 x.2 y.1 y.2).2.1
    have h1 := H.carried x.1 x.2 y.1 y.2
    rw [hUx, hUy] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 hd H.pos_exp.le)
      H.pos_const.le)
  cases up with
  | true =>
    have sP : P ⊆ highRegion a b U v := by simpa using S.sideP
    have sM : M ⊆ (closure (highRegion a b U v))ᶜ := by simpa using S.sideM
    have sP' : P' ⊆ highRegion a b U w := by simpa using S'.sideP
    have sM' : M' ⊆ (closure (highRegion a b U w))ᶜ := by simpa using S'.sideM
    have hM' : (M' ∩ rectShore a b U v).Nonempty :=
      meets_of_points S'.connM (meets_of_closure F.highOpen S'.clM hy (ord.2.1 hy)) hq' (sM hq)
    have hP : (P ∩ rectShore a b U w).Nonempty := by
      have h1 : (P ∩ (closure (highRegion a b U w))ᶜ).Nonempty := by
        rw [inter_comm]
        exact mem_closure_iff.1 (S.clP hx) _ isClosed_closure.isOpen_compl (ord.2.2.1 hx)
      obtain ⟨z, hz, hzG⟩ := h1
      exact meets_of_points S.connP ⟨p, hp, sP' hp'⟩ hz hzG
    have hlt : h < k := by
      obtain ⟨z, hzM, hzΓ⟩ := hM'
      rw [← S.level z hzΓ]
      exact S'.below z hzM
    refine ⟨by simpa using hlt, ?_⟩
    rw [abs_sub_comm h k, abs_of_pos (sub_pos.2 hlt)]
    exact finish _ (contourDist_le_of_meets H hlt F.shore_conn.isPreconnected
      F'.shore_conn.isPreconnected S.level S'.level S.connP S'.connM S.above S'.below S.clP
      S'.clM hM' hP hx hy)
  | false =>
    have sP : P ⊆ (closure (highRegion a b U v))ᶜ := by simpa using S.sideP
    have sM : M ⊆ highRegion a b U v := by simpa using S.sideM
    have sP' : P' ⊆ (closure (highRegion a b U w))ᶜ := by simpa using S'.sideP
    have sM' : M' ⊆ highRegion a b U w := by simpa using S'.sideM
    have hP' : (P' ∩ rectShore a b U v).Nonempty :=
      meets_of_points S'.connP (meets_of_closure F.highOpen S'.clP hy (ord.2.1 hy)) hp' (sP hp)
    have hM : (M ∩ rectShore a b U w).Nonempty := by
      have h1 : (M ∩ (closure (highRegion a b U w))ᶜ).Nonempty := by
        rw [inter_comm]
        exact mem_closure_iff.1 (S.clM hx) _ isClosed_closure.isOpen_compl (ord.2.2.1 hx)
      obtain ⟨z, hz, hzG⟩ := h1
      exact meets_of_points S.connM ⟨q, hq, sM' hq'⟩ hz hzG
    have hlt : k < h := by
      obtain ⟨z, hzP, hzΓ⟩ := hP'
      rw [← S.level z hzΓ]
      exact S'.above z hzP
    refine ⟨by simpa using hlt, ?_⟩
    rw [abs_of_pos (sub_pos.2 hlt)]
    refine finish _ ?_
    have h1 := contourDist_le_of_meets H hlt F'.shore_conn.isPreconnected
      F.shore_conn.isPreconnected S'.level S.level S'.connP S.connM S'.above S.below S'.clP
      S.clM hM hP' hy hx
    exact (((ContourDistance.proof a b f (fun i => (H.lt i).le) H.continuousOn).2.1
      x.1 x.2 y.1 y.2).1).le.trans h1

/-- The interval `(v₋, v₊)` is not empty, proof of Lemma 10.2. -/
theorem shoreValues_nonempty (H : CarriedData a b f U A η) : (shoreValues a b U).Nonempty := by
  have hg := continuous_restrict_rect (continuousOn_carried H)
  have hlo : IsCompact (sideLo a b 1) := (isClosed_sideLo 1).isCompact
  have hhi : IsCompact (sideHi a b 1) := (isClosed_sideHi 1).isCompact
  obtain ⟨p, hp, hmax⟩ := hlo.exists_isMaxOn (sideLo_one_nonempty H.lt) hg.continuousOn
  obtain ⟨q, hq, hmin⟩ := hhi.exists_isMinOn (sideHi_one_nonempty H.lt) hg.continuousOn
  obtain ⟨v, h1, h2⟩ := exists_between (H.gap p hp q hq)
  exact ⟨v, fun x hx => (hmax hx).trans_lt h1, fun x hx => h2.trans_le (hmin hx)⟩

end Shores

open Shores

/-- **Lemma 10.2**. -/
theorem CarryingContours.proof : CarryingContours.Stmt := by
  intro a b f U A η H
  have hU := continuousOn_carried H
  set W : Set ℝ := {v ∈ shoreValues a b U | ∃ (h : ℝ) (up : Bool) (P M : Set (closedRect a b)),
    Sides a b f U v h up P M} with hW
  set D : Set (closedRect a b × closedRect a b × ℕ × Bool) :=
    ratPoints a b ×ˢ ratPoints a b ×ˢ (univ : Set ℕ) ×ˢ (univ : Set Bool) with hD
  set V : closedRect a b × closedRect a b × ℕ × Bool → Set ℝ :=
    fun d => {v | ∃ h, Good a b f U d.1 d.2.1 d.2.2.1 d.2.2.2 v h} with hV
  have hDc : D.Countable := (countable_ratPoints a b).prod
    ((countable_ratPoints a b).prod (countable_univ.prod countable_univ))
  have hcover : W ⊆ ⋃ d ∈ D, V d := by
    rintro v ⟨hv, h, up, P, M, S⟩
    obtain ⟨p, hp, q, hq, n, hg⟩ := exists_good H hv S
    exact mem_biUnion (x := (p, q, n, up)) ⟨hp, hq, mem_univ _, mem_univ _⟩ ⟨h, hg⟩
  have hWpos : volume W ≠ 0 := by
    intro h0
    have h1 : shoreValues a b U ⊆ W ∪ {v ∈ shoreValues a b U |
        ¬ ∃ (h : ℝ) (up : Bool) (P M : Set (closedRect a b)), Sides a b f U v h up P M} := by
      intro v hv
      by_cases hc : ∃ (h : ℝ) (up : Bool) (P M : Set (closedRect a b)), Sides a b f U v h up P M
      exacts [Or.inl ⟨hv, hc⟩, Or.inr ⟨hv, hc⟩]
    have h2 := measure_mono_null h1 (measure_union_null h0 ((exists_sides H).measure_zero volume))
    exact ((isOpen_shoreValues H.lt hU).measure_pos volume (shoreValues_nonempty H)).ne' h2
  obtain ⟨⟨p, q, n, up⟩, hdD, hpos⟩ : ∃ d ∈ D, volume (V d) ≠ 0 := by
    by_contra h
    push Not at h
    exact hWpos (measure_mono_null hcover ((measure_biUnion_null_iff hDc).2 h))
  set 𝒱 := V (p, q, n, up) with h𝒱
  have hex : ∀ v, ∃ h, v ∈ 𝒱 → Good a b f U p q n up v h := by
    intro v
    by_cases hv : v ∈ 𝒱
    · exact ⟨hv.choose, fun _ => hv.choose_spec⟩
    · exact ⟨0, fun c => absurd c hv⟩
  choose h hgood using hex
  refine ⟨p.1, q.1, 1 / (n + 1), 𝒱, h, fun v => Subtype.val '' rectShore a b U v,
    fun i => ?_, by positivity, pos_iff_ne_zero.2 hpos, fun v hv => ?_, ?_, fun v hv w hw => ?_⟩
  · obtain ⟨s, hs1, hs2⟩ := hdD.1 i
    obtain ⟨t, ht1, ht2⟩ := hdD.2.1 i
    exact ⟨s, t, hs1, hs2, ht1, ht2⟩
  · have G := hgood v hv
    have F := shoreFacts H.lt hU G.value
    obtain ⟨P, M, S, hp, hq⟩ := G.sides
    refine ⟨Subtype.coe_image_subset _ _, F.shore_compact.image continuous_subtype_val,
      F.shore_conn.image _ continuous_subtype_val.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨S.level x hx, F.shore_eq x hx⟩
    · obtain ⟨x, hx, hx0⟩ := F.left
      exact ⟨x.1, mem_image_of_mem _ hx, hx0⟩
    · obtain ⟨x, hx, hx0⟩ := F.right
      exact ⟨x.1, mem_image_of_mem _ hx, hx0⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact G.away x hx
    · intro T hTB hT hpT hqT
      have hT' : IsPreconnected (Subtype.val ⁻¹' T : Set (closedRect a b)) := by
        refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rwa [Subtype.image_preimage_coe, inter_eq_right.2 hTB]
      obtain ⟨_, hz1, hz2⟩ := hpT
      obtain ⟨_, hw1, hw2⟩ := hqT
      rw [mem_singleton_iff] at hz2 hw2
      have hpT' : p ∈ Subtype.val ⁻¹' T := by rw [mem_preimage, ← hz2]; exact hz1
      have hqT' : q ∈ Subtype.val ⁻¹' T := by rw [mem_preimage, ← hw2]; exact hw1
      have key : ∀ r s : closedRect a b, r ∈ Subtype.val ⁻¹' T → s ∈ Subtype.val ⁻¹' T →
          r ∈ highRegion a b U v → s ∈ (closure (highRegion a b U v))ᶜ →
          (T ∩ Subtype.val '' rectShore a b U v).Nonempty := by
        intro r s hr hs hrG hsG
        obtain ⟨z, hz, hzT⟩ := meets_shore hT' ⟨r, hr, hrG⟩ fun c => hsG (subset_closure (c hs))
        exact ⟨z.1, hzT, mem_image_of_mem _ hz⟩
      cases up with
      | true =>
        have sP : P ⊆ highRegion a b U v := by simpa using S.sideP
        have sM : M ⊆ (closure (highRegion a b U v))ᶜ := by simpa using S.sideM
        exact key p q hpT' hqT' (sP hp) (sM hq)
      | false =>
        have sP : P ⊆ (closure (highRegion a b U v))ᶜ := by simpa using S.sideP
        have sM : M ⊆ highRegion a b U v := by simpa using S.sideM
        exact key q p hqT' hpT' (sM hq) (sP hp)
    · rintro _ ⟨x, hx, rfl⟩ Δ hΔ
      have hΔ' : Subtype.val ⁻¹' Δ ∈ 𝓝 x := continuous_subtype_val.continuousAt.preimage_mem_nhds hΔ
      have join : ∀ (O : Set (closedRect a b)) (r : closedRect a b) (K : Set Plane), IsOpen O →
          IsPreconnected O → r ∈ O → x ∈ closure O → (∀ z ∈ O, z.1 ∈ K) →
          ∃ y ∈ Δ, JoinedIn (closedRect a b ∩ K) y r.1 := by
        intro O r K hOo hOc hr hxO hK
        obtain ⟨y, hyΔ, hyO⟩ := mem_closure_iff_nhds.1 hxO _ hΔ'
        have hpc : IsPathConnected O := hOo.isConnected_iff_isPathConnected.1 ⟨⟨r, hr⟩, hOc⟩
        refine ⟨y.1, hyΔ, ((hpc.joinedIn y hyO r hr).map
          continuous_subtype_val.continuousOn).mono ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z.2, hK z hz⟩
      exact ⟨join P p _ S.openP S.connP hp (S.clP hx) S.above,
        join M q _ S.openM S.connM hq (S.clM hx) S.below⟩
  · cases up with
    | true =>
      refine Or.inl fun v hv w hw hvw => ?_
      simpa using (height_compare H (hgood v hv) (hgood w hw) hvw).1
    | false =>
      refine Or.inr fun v hv w hw hvw => ?_
      simpa using (height_compare H (hgood v hv) (hgood w hw) hvw).1
  · rcases lt_trichotomy v w with hvw | rfl | hvw
    · exact (height_compare H (hgood v hv) (hgood w hw) hvw).2
    · rw [sub_self, abs_zero]
      exact mul_nonneg H.pos_const.le (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [abs_sub_comm v w, abs_sub_comm (h v) (h w)]
      exact (height_compare H (hgood w hw) (hgood v hv) hvw).2

end PlanarASD
