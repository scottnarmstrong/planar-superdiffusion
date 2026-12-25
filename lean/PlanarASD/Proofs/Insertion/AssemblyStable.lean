module

public import PlanarASD.Statements.Background.Topology.Paths
public import PlanarASD.Statements.Background.Topology.Separation
public import PlanarASD.Statements.Insertion.Stable
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Assembly of Lemma 10.3 (`ChangeOutside.Stmt`) from three topological facts:
components of relatively open sets are connected by paths, first and last visits, and thresholds.
-/

@[expose] public section

open Set

namespace PlanarASD

/-- Two points of one component of `B ∩ {c < f}` are joined in this set, if `B` is a region. -/
theorem joinedIn_of_mem_component (h : RegionSpaces.Stmt) {B : Set Plane} (hB : IsRegion B)
    {f : Plane → ℝ} (hf : ContinuousOn f B) {c : ℝ} {x u v : Plane}
    (hu : u ∈ connectedComponentIn (B ∩ {y | c < f y}) x)
    (hv : v ∈ connectedComponentIn (B ∩ {y | c < f y}) x) :
    JoinedIn (B ∩ {y | c < f y}) u v := by
  set C := connectedComponentIn (B ∩ {y | c < f y}) x with hC
  have hCs : C ⊆ B ∩ {y | c < f y} := connectedComponentIn_subset _ _
  have himg : (Subtype.val : B → Plane) '' (Subtype.val ⁻¹' C) = C := by
    rw [Subtype.image_preimage_coe, inter_eq_right]
    exact fun y hy => (hCs hy).1
  have hpre : IsPreconnected (Subtype.val ⁻¹' C : Set B) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact isPreconnected_connectedComponentIn
  have hO : IsOpen {y : B | c < f y.1} :=
    isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.1 hf)
  have hmem : (⟨v, (hCs hv).1⟩ : B) ∈
      connectedComponentIn {y : B | c < f y.1} ⟨u, (hCs hu).1⟩ :=
    hpre.subset_connectedComponentIn (x := ⟨u, (hCs hu).1⟩) hu (fun y hy => (hCs hy).2) hv
  have hj := ((h.1 B hB).2 _ hO _ _ hmem).map (f := Subtype.val) continuous_subtype_val.continuousOn
  refine hj.mono ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy' : y ∈ {y : B | c < f y.1} := connectedComponentIn_subset _ _ hy
  exact ⟨y.2, hy'⟩

private theorem dist_le_of_mem_square {z x : Plane} {l : ℝ} (hx : x ∈ closedSquare z l) :
    dist x z ≤ l := by
  have h0 := hx 0
  have h1 := hx 1
  have hl : 0 ≤ l := by linarith [abs_nonneg (x 0 - z 0)]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨hl, ?_⟩
  have h0' := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h1' := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

private theorem coord_le_dist (x z : Plane) (i : Fin 2) : |x i - z i| ≤ dist x z := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (x - z) i

private theorem ball_subset_square {z : Plane} {L : ℝ} (hL : 0 < L) :
    Metric.closedBall z (5 * L) ⊆ closedSquare z (20 * L) := fun x hx i => by
  linarith [coord_le_dist x z i, Metric.mem_closedBall.1 hx]

private theorem isCompact_closedSquare (z : Plane) (l : ℝ) : IsCompact (closedSquare z l) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [closedSquare, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · exact Metric.isBounded_closedBall.subset fun x hx =>
      Metric.mem_closedBall.2 (dist_le_of_mem_square hx)

/-- One end of the new path, proof of Lemma 10.3. -/
private theorem one_end (hR : RegionSpaces.Stmt) (hE : EntranceCut.Stmt) {B Λ F D : Set Plane}
    {z : Plane} {L τ b w : ℝ} {f g : Plane → ℝ} (hL : 0 < L) (hS : closedSquare z (20 * L) ⊆ B)
    (hnet : NetMeetsCrossings Λ z L f) (hf : ContinuousOn f B) (hF : F ⊆ B) (hDc : IsClosed D)
    (hD : ∀ x ∈ D, dist x z < 3 * L) (hfg : ∀ x ∈ B, x ∉ D → g x = f x)
    (hfD : ∀ x ∈ D, b - τ / 4 ≤ f x) (hw : 0 ≤ w) (hτ : 0 ≤ τ) {p q : Plane}
    (hp : p ∉ closedSquare z (20 * L)) (hq : q ∈ D) (hpq : JoinedIn (F ∩ {x | b + w < g x}) p q) :
    ∃ y, ∃ l ∈ Λ, ∃ d ∈ D, JoinedIn ((F ∩ {x | b + w < g x}) \ D) p y ∧
      JoinedIn (siteAnnulus z L ∩ {x | b + w < f x}) y l ∧
      JoinedIn (closedSquare z (20 * L) ∩ {x | b - τ / 4 ≤ f x}) l d := by
  have hpz : 5 * L < dist p z := by
    by_contra h
    exact hp (ball_subset_square hL (Metric.mem_closedBall.2 (not_lt.1 h)))
  obtain ⟨y, x, d, hy, hx, hd, h1, h2, h3⟩ := hE _ D z p q (3 * L) (5 * L) (by linarith)
    (by linarith) hDc (fun x hx => Metric.mem_closedBall.2 (hD x hx).le) hpz hq hpq
  have hAB : siteAnnulus z L ⊆ closedSquare z (20 * L) := fun x hx =>
    ball_subset_square hL (Metric.mem_closedBall.2 hx.2)
  have h2' : JoinedIn (siteAnnulus z L ∩ {x | b + w < f x}) y x := by
    refine h2.mono fun u hu => ⟨hu.2, ?_⟩
    have huD : u ∉ D := fun h => by linarith [hD u h, hu.2.1]
    have : b + w < g u := hu.1.2
    rwa [hfg u (hF hu.1.1) huD] at this
  have hreg : IsRegion (siteAnnulus z L) :=
    Or.inr (Or.inr ⟨z, 3 * L, 5 * L, by linarith, by linarith, rfl⟩)
  have hyx : y ∈ connectedComponentIn (siteAnnulus z L ∩ {x | b + w < f x}) x := by
    have hpc : IsPreconnected (range h2'.somePath) := isPreconnected_range h2'.somePath.continuous
    refine hpc.subset_connectedComponentIn ⟨1, h2'.somePath.target⟩ ?_ ⟨0, h2'.somePath.source⟩
    rintro _ ⟨t, rfl⟩
    exact h2'.somePath_mem t
  obtain ⟨l, hl, hlΛ⟩ := hnet (b + w) x h2'.target_mem y h2'.source_mem hx hy hyx
  have hyl := joinedIn_of_mem_component hR hreg (hf.mono (hAB.trans hS)) hyx hl
  have low : siteAnnulus z L ∩ {x | b + w < f x} ⊆
      closedSquare z (20 * L) ∩ {x | b - τ / 4 ≤ f x} := fun u hu =>
    ⟨hAB hu.1, by have : b + w < f u := hu.2; show b - τ / 4 ≤ f u; linarith⟩
  refine ⟨y, l, hlΛ, d, hd, h1, hyl, ((hyl.symm.mono low).trans (h2'.mono low)).trans ?_⟩
  refine h3.mono fun u hu => ⟨ball_subset_square hL hu.2, ?_⟩
  by_cases huD : u ∈ D
  · exact hfD u huD
  · have : b + w < g u := hu.1.2
    rw [hfg u (hF hu.1.1) huD] at this
    show b - τ / 4 ≤ f u
    linarith

/-- The new path, proof of Lemma 10.3, for the sets above the height `b`. It avoids the disk `D`. -/
private theorem above (hR : RegionSpaces.Stmt) (hE : EntranceCut.Stmt) (hT : Thresholds.Stmt)
    {B Λ F D : Set Plane} {z : Plane} {L τ b w : ℝ} {f g : Plane → ℝ} (hL : 0 < L)
    (hS : closedSquare z (20 * L) ⊆ B) (hnet : NetMeetsCrossings Λ z L f)
    (hsad : ∀ x ∈ Λ, ∀ y ∈ Λ, τ < |threshold (closedSquare z (20 * L)) {x} {y} f - b|)
    (hf : ContinuousOn f B) (hF : F ⊆ B) (hDc : IsCompact D) (hDconv : Convex ℝ D)
    (hD : ∀ x ∈ D, dist x z < 3 * L) (hfg : ∀ x ∈ B, x ∉ D → g x = f x)
    (hfD : ∀ x ∈ D, |f x - b| ≤ τ / 4) (hw : 0 ≤ w) (hwτ : w ≤ τ / 4) {p p' : Plane}
    (hp : p ∉ closedSquare z (20 * L)) (hp' : p' ∉ closedSquare z (20 * L))
    (hpp : JoinedIn (F ∩ {x | b + w < g x}) p p') :
    JoinedIn (((F ∪ closedSquare z (20 * L)) ∩ {x | b + w < f x}) \ D) p p' := by
  have hτ : 0 ≤ τ := by linarith
  have off : (F ∩ {x | b + w < g x}) \ D ⊆
      ((F ∪ closedSquare z (20 * L)) ∩ {x | b + w < f x}) \ D := fun u hu => by
    have : b + w < g u := hu.1.2
    rw [hfg u (hF hu.1.1) hu.2] at this
    exact ⟨⟨Or.inl hu.1.1, this⟩, hu.2⟩
  by_cases hmeet : ∃ t, hpp.somePath t ∈ D
  swap
  · have h : JoinedIn ((F ∩ {x | b + w < g x}) \ D) p p' :=
      ⟨hpp.somePath, fun t => ⟨hpp.somePath_mem t, fun h => hmeet ⟨t, h⟩⟩⟩
    exact h.mono off
  obtain ⟨t, ht⟩ := hmeet
  have hrange : range hpp.somePath ⊆ F ∩ {x | b + w < g x} := by
    rintro _ ⟨s, rfl⟩
    exact hpp.somePath_mem s
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hpc : IsPathConnected (range hpp.somePath) :=
    isPathConnected_range hpp.somePath.continuous
  have hq : JoinedIn (F ∩ {x | b + w < g x}) p (hpp.somePath t) :=
    (hpc.joinedIn _ ⟨0, hpp.somePath.source⟩ _ ⟨t, rfl⟩).mono hrange
  have hq' : JoinedIn (F ∩ {x | b + w < g x}) p' (hpp.somePath t) :=
    (hpc.joinedIn _ ⟨1, hpp.somePath.target⟩ _ ⟨t, rfl⟩).mono hrange
  have hlow : ∀ x ∈ D, b - τ / 4 ≤ f x := fun x hx => by linarith [(abs_le.1 (hfD x hx)).1]
  obtain ⟨y, l, hl, d, hd, h1, h2, h3⟩ :=
    one_end hR hE hL hS hnet hf hF hDc.isClosed hD hfg hlow hw hτ hp ht hq
  obtain ⟨y', l', hl', d', hd', h1', h2', h3'⟩ :=
    one_end hR hE hL hS hnet hf hF hDc.isClosed hD hfg hlow hw hτ hp' ht hq'
  have hball : ∀ x, dist x z < 3 * L → x ∈ closedSquare z (20 * L) := fun x hx =>
    ball_subset_square hL (Metric.mem_closedBall.2 (by linarith))
  have hdd : JoinedIn (closedSquare z (20 * L) ∩ {x | b - τ / 4 ≤ f x}) d d' :=
    ((hDconv.isPathConnected ⟨d, hd⟩).joinedIn d hd d' hd').mono fun u hu =>
      ⟨hball u (hD u hu), hlow u hu⟩
  have hll := (h3.trans hdd).trans h3'.symm
  obtain ⟨hchar, -, -⟩ := hT Plane (closedSquare z (20 * L)) {l} {l'} f
    (isCompact_closedSquare _ _) (hf.mono hS)
    ⟨l, rfl, l', rfl, hll.mono inter_subset_left⟩
  have hge : b - τ / 4 ≤ threshold (closedSquare z (20 * L)) {l} {l'} f := by
    refine le_of_forall_lt fun a ha => (hchar a).2 ⟨l, rfl, l', rfl, hll.mono fun u hu => ?_⟩
    exact ⟨hu.1, lt_of_lt_of_le ha hu.2⟩
  have hgt : b + τ < threshold (closedSquare z (20 * L)) {l} {l'} f := by
    rcases lt_abs.1 (hsad l hl l' hl') with h | h <;> linarith
  obtain ⟨u, hu, u', hu', huu⟩ := (hchar _).1 hgt
  rw [mem_singleton_iff] at hu hu'
  subst hu hu'
  have hmid : JoinedIn (((F ∪ closedSquare z (20 * L)) ∩ {x | b + w < f x}) \ D) u u' :=
    huu.mono fun x hx => by
      have h : b + τ < f x := hx.2
      refine ⟨⟨Or.inr hx.1, show b + w < f x by linarith⟩, fun hxD => ?_⟩
      linarith [(abs_le.1 (hfD x hxD)).2]
  have hann : siteAnnulus z L ∩ {x | b + w < f x} ⊆
      ((F ∪ closedSquare z (20 * L)) ∩ {x | b + w < f x}) \ D := fun x hx =>
    ⟨⟨Or.inr (ball_subset_square hL (Metric.mem_closedBall.2 hx.1.2)), hx.2⟩, fun hxD => by
      linarith [hD x hxD, hx.1.1]⟩
  exact ((((h1.mono off).trans (h2.mono hann)).trans hmid).trans (h2'.mono hann).symm).trans
    (h1'.mono off).symm

/-- **Assembly of Lemma 10.3**. -/
theorem ChangeOutside.proof_of (hR : RegionSpaces.Stmt) (hE : EntranceCut.Stmt)
    (hT : Thresholds.Stmt) : ChangeOutside.Stmt := by
  intro B Λ z y L R τ b w f f' hS hst hy hRL hf hf' heq hsmall hw hwτ p hp p' hp' F hF
  have hL := hst.scale_pos
  set D := Metric.closedBall y (2 * R) with hDdef
  have hD : ∀ x ∈ D, dist x z < 3 * L := fun x hx => by
    linarith [dist_triangle x y z, Metric.mem_closedBall.1 hx, dist_le_of_mem_square hy]
  have hDc : IsCompact D := isCompact_closedBall _ _
  have hDv : Convex ℝ D := convex_closedBall _ _
  have hSB : F ∪ closedSquare z (20 * L) ⊆ B := union_subset hF hS
  have hsad' : ∀ x ∈ Λ, ∀ y ∈ Λ,
      τ < |threshold (closedSquare z (20 * L)) {x} {y} (fun x => -f x) - -b| := fun x hx y hy => by
    have h := hst.saddle_below x hx y hy
    rw [thresholdBelow_eq, ← abs_neg] at h
    convert h using 2
    ring
  have hsmall' : ∀ x ∈ D, |-f x - -b| ≤ τ / 4 := fun x hx => by
    have h := (hsmall x hx).1
    rw [← abs_neg] at h
    convert h using 2
    ring
  have setf : ∀ h : Plane → ℝ, {x | h x < b - w} = {x | -b + w < -h x} := fun h => by
    ext x
    constructor <;> intro hx <;> simp only [mem_ofPred_eq] at hx ⊢ <;> linarith
  have up : ∀ g : Plane → ℝ, (∀ x ∈ B, x ∉ D → g x = f x) →
      JoinedIn (F ∩ {x | b + w < g x}) p p' →
      JoinedIn (((F ∪ closedSquare z (20 * L)) ∩ {x | b + w < f x}) \ D) p p' := fun g hg h =>
    above hR hE hT hL hS hst.net_above hst.saddle_above hf hF hDc hDv hD hg
      (fun x hx => (hsmall x hx).1) hw hwτ hp.2 hp'.2 h
  have down : ∀ g : Plane → ℝ, (∀ x ∈ B, x ∉ D → g x = f x) →
      JoinedIn (F ∩ {x | g x < b - w}) p p' →
      JoinedIn (((F ∪ closedSquare z (20 * L)) ∩ {x | f x < b - w}) \ D) p p' := fun g hg h => by
    rw [setf] at h ⊢
    exact above hR hE hT (g := fun x => -g x) hL hS hst.net_below hsad' hf.neg hF hDc hDv hD
      (fun x hx hxD => by rw [hg x hx hxD]) hsmall' hw hwτ hp.2 hp'.2 h
  refine ⟨fun h => (up f (fun _ _ _ => rfl) h).mono ?_, fun h => (up f' heq h).mono sdiff_subset,
    fun h => (down f (fun _ _ _ => rfl) h).mono ?_, fun h => (down f' heq h).mono sdiff_subset⟩
  all_goals
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    simp only [mem_ofPred_eq]
    rw [heq x (hSB hx.1.1) hx.2]
    exact hx.1.2

end PlanarASD
