module

public import PlanarASD.Statements.Insertion.Shores
public import PlanarASD.Proofs.Topology.SeparationProofs
import PlanarASD.Proofs.Topology.ContourDistance
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The closed rectangle as a space, and the carried function

Tools for §10.1, §10.2 and the proof of Lemma 10.2: the space `↥(closedRect a b)` is compact, simply
connected and locally connected by paths; its sides and balls are connected; the points of the
interior with rational coordinates are dense; a function carried by the contours of a continuous
stream is continuous and constant on connected parts of level sets.
-/

public section

open Set Filter Topology

namespace PlanarASD.Shores

variable {a b : Plane}

/-- The point with the coordinates `s`, `t`. -/
@[expose] noncomputable def point (s t : ℝ) : Plane := !₂[s, t]

theorem point_mem {s t : ℝ} (hs : s ∈ Icc (a 0) (b 0)) (ht : t ∈ Icc (a 1) (b 1)) :
    point s t ∈ closedRect a b := by
  intro i
  fin_cases i
  · exact hs
  · exact ht

theorem isCompact_rect (a b : Plane) : IsCompact (closedRect a b) := by
  have h : closedRect a b = (WithLp.toLp 2) '' (univ.pi fun i => Icc (a i) (b i)) := by
    ext x
    constructor
    · exact fun hx => ⟨WithLp.ofLp x, fun i _ => ⟨(hx i).1, (hx i).2⟩, WithLp.toLp_ofLp 2 x⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨(hy i trivial).1, (hy i trivial).2⟩
  rw [h]
  exact (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

instance compactSpace_rect (a b : Plane) : CompactSpace (closedRect a b) :=
  isCompact_iff_compactSpace.1 (isCompact_rect a b)

theorem convex_rect (a b : Plane) : Convex ℝ (closedRect a b) := by
  intro x hx y hy s t hs ht hst i
  have e : (s • x + t • y) i = s * x i + t * y i := by simp
  rw [e]
  constructor
  · calc a i = s * a i + t * a i := by rw [← add_mul, hst, one_mul]
      _ ≤ s * x i + t * y i := add_le_add (mul_le_mul_of_nonneg_left (hx i).1 hs)
        (mul_le_mul_of_nonneg_left (hy i).1 ht)
  · calc s * x i + t * y i ≤ s * b i + t * b i := add_le_add
          (mul_le_mul_of_nonneg_left (hx i).2 hs) (mul_le_mul_of_nonneg_left (hy i).2 ht)
      _ = b i := by rw [← add_mul, hst, one_mul]

instance locallyPathConnectedSpace_rect (a b : Plane) :
    LocallyPathConnectedSpace (closedRect a b) :=
  (convex_rect a b).locallyPathConnectedSpace

theorem simplyConnectedSpace_rect (hab : ∀ i, a i < b i) :
    SimplyConnectedSpace (closedRect a b) :=
  RegionSpaces.proof.2 a b fun i => (hab i).le

/-- A subset of the rectangle whose image in the plane is convex is connected. -/
theorem isPreconnected_of_convex_image {S : Set (closedRect a b)}
    (h : Convex ℝ (Subtype.val '' S)) : IsPreconnected S :=
  IsInducing.subtypeVal.isPreconnected_image.1 h.isPreconnected

private theorem convex_line (i : Fin 2) (c : ℝ) : Convex ℝ {x : Plane | x i = c} := by
  intro x hx y hy s t _ _ hst
  change (s • x + t • y) i = c
  have e : (s • x + t • y) i = s * x i + t * y i := by simp
  rw [e, show x i = c from hx, show y i = c from hy, ← add_mul, hst, one_mul]

private theorem isPreconnected_line (i : Fin 2) (c : ℝ) :
    IsPreconnected {x : closedRect a b | x.1 i = c} := by
  refine isPreconnected_of_convex_image ?_
  have h : Subtype.val '' {x : closedRect a b | x.1 i = c} =
      closedRect a b ∩ {x : Plane | x i = c} :=
    Subtype.image_preimage_coe (closedRect a b) {x : Plane | x i = c}
  rw [h]
  exact (convex_rect a b).inter (convex_line i c)

theorem isPreconnected_sideLo (i : Fin 2) : IsPreconnected (sideLo a b i) :=
  isPreconnected_line i (a i)

theorem isPreconnected_sideHi (i : Fin 2) : IsPreconnected (sideHi a b i) :=
  isPreconnected_line i (b i)

theorem isClosed_sideLo (i : Fin 2) : IsClosed (sideLo a b i) :=
  isClosed_eq ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val) continuous_const

theorem isClosed_sideHi (i : Fin 2) : IsClosed (sideHi a b i) :=
  isClosed_eq ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val) continuous_const

/-- The corner `(s, t)` of the rectangle as a point of the space. -/
theorem exists_point (hab : ∀ i, a i < b i) {s t : ℝ} (hs : s = a 0 ∨ s = b 0)
    (ht : t = a 1 ∨ t = b 1) : ∃ x : closedRect a b, x.1 0 = s ∧ x.1 1 = t := by
  refine ⟨⟨point s t, point_mem ?_ ?_⟩, rfl, rfl⟩
  · rcases hs with rfl | rfl
    exacts [left_mem_Icc.2 (hab 0).le, right_mem_Icc.2 (hab 0).le]
  · rcases ht with rfl | rfl
    exacts [left_mem_Icc.2 (hab 1).le, right_mem_Icc.2 (hab 1).le]

theorem sideLo_one_nonempty (hab : ∀ i, a i < b i) : (sideLo a b 1).Nonempty := by
  obtain ⟨x, -, hx⟩ := exists_point hab (.inl rfl) (.inl rfl)
  exact ⟨x, hx⟩

theorem sideHi_one_nonempty (hab : ∀ i, a i < b i) : (sideHi a b 1).Nonempty := by
  obtain ⟨x, -, hx⟩ := exists_point hab (.inl rfl) (.inr rfl)
  exact ⟨x, hx⟩

theorem isPreconnected_ball (x : closedRect a b) (r : ℝ) :
    IsPreconnected (Metric.ball x r) := by
  refine isPreconnected_of_convex_image ?_
  have h : Subtype.val '' Metric.ball x r = closedRect a b ∩ Metric.ball x.1 r :=
    Subtype.image_preimage_coe (closedRect a b) (Metric.ball x.1 r)
  rw [h]
  exact (convex_rect a b).inter (convex_ball _ _)

/-- Two points of the rectangle are joined by the segment between them. -/
theorem exists_segment (x y : closedRect a b) : ∃ S : Set (closedRect a b),
    IsPreconnected S ∧ x ∈ S ∧ y ∈ S ∧ Subtype.val '' S = segment ℝ x.1 y.1 := by
  have h : Subtype.val '' (Subtype.val ⁻¹' segment ℝ x.1 y.1 : Set (closedRect a b)) =
      segment ℝ x.1 y.1 := by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 ((convex_rect a b).segment_subset x.2 y.2)
  refine ⟨_, isPreconnected_of_convex_image ?_, left_mem_segment ℝ x.1 y.1,
    right_mem_segment ℝ x.1 y.1, h⟩
  rw [h]
  exact convex_segment _ _

/-- The points of the interior of the rectangle with rational coordinates. -/
@[expose] def ratPoints (a b : Plane) : Set (closedRect a b) :=
  {x | ∀ i, (∃ s : ℚ, x.1 i = s) ∧ a i < x.1 i ∧ x.1 i < b i}

theorem countable_ratPoints (a b : Plane) : (ratPoints a b).Countable := by
  have h : (range fun s : Fin 2 → ℚ => WithLp.toLp 2 fun i => (s i : ℝ)).Countable :=
    countable_range _
  refine (h.preimage (f := (Subtype.val : closedRect a b → Plane))
    Subtype.val_injective).mono fun x hx => ?_
  choose s hs using fun i => (hx i).1
  refine ⟨s, ?_⟩
  ext i
  exact (hs i).symm

theorem ratPoints_inter_nonempty (hab : ∀ i, a i < b i) {O : Set (closedRect a b)}
    (hO : IsOpen O) (hne : O.Nonempty) : (ratPoints a b ∩ O).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx
  have h : ∀ i, ∃ s : ℚ, max (a i) (x.1 i - ε / 3) < s ∧ (s : ℝ) < min (b i) (x.1 i + ε / 3) := by
    intro i
    refine exists_rat_btwn (max_lt (lt_min (hab i) ?_) (lt_min ?_ ?_))
    · linarith [(x.2 i).1]
    · linarith [(x.2 i).2]
    · linarith
  choose s hs1 hs2 using h
  have h1 : ∀ i, a i < s i ∧ (s i : ℝ) < b i := fun i =>
    ⟨(le_max_left _ _).trans_lt (hs1 i), (hs2 i).trans_le (min_le_left _ _)⟩
  have h2 : ∀ i, |(s i : ℝ) - x.1 i| ≤ ε / 3 := by
    intro i
    have e1 := (le_max_right _ _).trans_lt (hs1 i)
    have e2 := (hs2 i).trans_le (min_le_right _ _)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hmem : WithLp.toLp 2 (fun i => (s i : ℝ)) ∈ closedRect a b := fun i =>
    ⟨(h1 i).1.le, (h1 i).2.le⟩
  refine ⟨⟨_, hmem⟩, fun i => ⟨⟨s i, rfl⟩, h1 i⟩, hball ?_⟩
  change dist (WithLp.toLp 2 fun i => (s i : ℝ)) x.1 < ε
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine (Real.sqrt_lt' hε).2 ?_
  have key : ∀ i, dist ((s i : ℝ)) (x.1 i) ^ 2 ≤ (ε / 3) ^ 2 := fun i => by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (h2 i) 2
  refine (add_le_add (key 0) (key 1)).trans_lt ?_
  nlinarith [mul_pos hε hε]

theorem continuous_restrict_rect {g : Plane → ℝ} (hg : ContinuousOn g (closedRect a b)) :
    Continuous fun x : closedRect a b => g x.1 :=
  continuousOn_iff_continuous_domRestrict.1 hg

section Carried

variable {f U : Plane → ℝ} {A η : ℝ}

/-- The carried function is continuous, proof of Lemma 10.2. -/
theorem continuousOn_carried (H : CarriedData a b f U A η) : ContinuousOn U (closedRect a b) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro e he
  have hle : ∀ i, a i ≤ b i := fun i => (H.lt i).le
  have hA := H.pos_const
  have hη := H.pos_exp
  set c : ℝ := (e / (2 * A)) ^ η⁻¹ with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos he (by linarith)) _
  have hcη : c ^ η = e / (2 * A) := by
    rw [hc, Real.rpow_inv_rpow (div_pos he (by linarith)).le hη.ne']
  obtain ⟨δ, hδ, hf⟩ :=
    Metric.continuousWithinAt_iff.1 (H.continuousOn x hx) (c / 2) (by linarith)
  refine ⟨δ, hδ, fun {y} hy hxy => ?_⟩
  have hseg : segment ℝ x y ⊆ closedRect a b := (convex_rect a b).segment_subset hx hy
  have hball : segment ℝ x y ⊆ Metric.ball x δ :=
    (convex_ball x δ).segment_subset (Metric.mem_ball_self hδ) hxy
  have hosc : osc f (segment ℝ x y) ≤ c := by
    have h : f '' segment ℝ x y ⊆ Metric.closedBall (f x) (c / 2) := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hf (hseg hz) (hball hz)).le
    calc osc f (segment ℝ x y) ≤ Metric.diam (Metric.closedBall (f x) (c / 2)) :=
          Metric.diam_mono h Metric.isBounded_closedBall
      _ ≤ 2 * (c / 2) := Metric.diam_closedBall (by linarith)
      _ = c := by ring
  have hd := ((ContourDistance.proof a b f hle H.continuousOn).2.1 x hx y hy)
  have hcomp : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  have h1 : contourDist f (closedRect a b) x y ≤ c :=
    (hd.2.2.1 _ hseg hcomp ⟨⟨x, left_mem_segment ℝ x y⟩, (convex_segment x y).isPreconnected⟩
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)).trans hosc
  have h0 : 0 ≤ contourDist f (closedRect a b) x y := (abs_nonneg _).trans hd.2.1
  have h2 : |U x - U y| ≤ A * c ^ η :=
    (H.carried x hx y hy).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h1 hη.le) hA.le)
  have h3 : A * c ^ η = e / 2 := by rw [hcη]; field_simp
  rw [Real.dist_eq, abs_sub_comm]
  linarith

/-- `U` is constant on every connected set on which the stream is constant, proof of Lemma 10.2. -/
theorem carried_eq_of_level (H : CarriedData a b f U A η) {S : Set (closedRect a b)}
    (hS : IsPreconnected S) {h : ℝ} (hf : ∀ z ∈ S, f z.1 = h) {p q : closedRect a b}
    (hp : p ∈ S) (hq : q ∈ S) : U p.1 = U q.1 := by
  have hle : ∀ i, a i ≤ b i := fun i => (H.lt i).le
  have hE : IsConnected (Subtype.val '' S) :=
    ⟨⟨p.1, p, hp, rfl⟩, hS.image _ continuous_subtype_val.continuousOn⟩
  have h0 : contourDist f (closedRect a b) p.1 q.1 = 0 := by
    refine ((ContourDistance.proof a b f hle H.continuousOn).2.1 p.1 p.2 q.1 q.2).2.2.2.1
      _ (Subtype.coe_image_subset _ _) hE ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hf z hz, hf p hp]
  have h1 := H.carried p.1 p.2 q.1 q.2
  rw [h0, Real.zero_rpow H.pos_exp.ne', mul_zero] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

end Carried

end PlanarASD.Shores
