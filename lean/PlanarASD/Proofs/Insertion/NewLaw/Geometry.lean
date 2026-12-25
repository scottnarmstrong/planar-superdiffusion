module

public import PlanarASD.Defs.Sites
public import PlanarASD.Statements.Insertion.Stable
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PlanarASD.Proofs.Closing.Close1
import PlanarASD.Proofs.Topology.Continua

/-! # Changes in several stable squares

Deterministic tools for the proofs of Lemma 10.8 and Proposition 10.1: the squares of the sites
lie in `V⁺`, and `V⁺` lies in `B` and does not contain the points `p₊`, `p₋` (§10.6);
Lemma 10.3 is applied in one square after the other. -/

public section

open Set

namespace PlanarASD.NewLaw

theorem norm_le_two_mul {x : Plane} {t : ℝ} (h : ∀ i, |x i| ≤ t) : ‖x‖ ≤ 2 * t := by
  have ht : 0 ≤ t := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  simp only [Real.norm_eq_abs]
  nlinarith

theorem abs_coord_le (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

/-- A disk with centre in `S` is contained in a multiple of `S`. -/
theorem closedBall_subset_square {y z : Plane} {L r t : ℝ} (hy : y ∈ closedSquare z L)
    (ht : L + 2 * r ≤ t) : Metric.closedBall y r ⊆ closedSquare z t := by
  intro x hx i
  have h1 := (abs_coord_le (x - y) i).trans (by simpa [dist_eq_norm] using hx)
  have h2 := hy i
  rw [PiLp.sub_apply] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem square_mono {z : Plane} {s t : ℝ} (h : s ≤ t) : closedSquare z s ⊆ closedSquare z t :=
  fun _ hx i => (hx i).trans (by linarith)

theorem joinedIn_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {F : Set X}
    {G : Set Y} {T : X → Y} {x y : X} (h : JoinedIn F x y) (hT : Continuous T)
    (hFG : MapsTo T F G) : JoinedIn G (T x) (T y) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c.map hT, fun t => hFG (hc t)⟩

/-- `V⁺ ⊆ B`, and the points `p₊`, `p₋` do not belong to `V⁺`, proof of Lemma 10.8. -/
theorem Vp_subset {D : RareData} (hD : D.Valid) : D.Vp ⊆ D.B ∧ D.p ∉ D.Vp ∧ D.q ∉ D.Vp := by
  have key : ∀ x ∈ D.Vp, ∃ v ∈ D.V, dist x v ≤ D.c := fun x hx => by
    rw [RareData.Vp, hD.isCompact.cthickening_eq_biUnion_closedBall hD.c_pos.le] at hx
    simpa using hx
  have hc := hD.c_pos
  refine ⟨fun x hx => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, hv, hxv⟩ := key x hx
    by_contra hxB
    obtain ⟨z, hz, hzf⟩ := inter_frontier_nonempty
      (convex_segment (𝕜 := ℝ) v x).isPreconnected
      ⟨v, left_mem_segment ℝ v x, hD.subset hv⟩ ⟨x, right_mem_segment ℝ v x, hxB⟩
    have h1 := hD.far v hv z (Or.inl hzf)
    have h2 := (convex_closedBall v D.c).segment_subset (Metric.mem_closedBall_self hc.le)
      (Metric.mem_closedBall.2 hxv) hz
    rw [Metric.mem_closedBall, dist_comm] at h2
    linarith
  · obtain ⟨v, hv, hxv⟩ := key _ h
    have h1 := hD.far v hv D.p (Or.inr (by simp))
    rw [dist_comm] at h1
    linarith
  · obtain ⟨v, hv, hxv⟩ := key _ h
    have h1 := hD.far v hv D.q (Or.inr (by simp))
    rw [dist_comm] at h1
    linarith

/-- `20 S ⊆ V⁺` for a small mesh square `S` that meets `V`, §10.6. -/
theorem bigSite_subset_Vp {D : RareData} {L t : ℝ} {k : Fin 2 → ℤ} (hL0 : 0 < L)
    (hL : 30 * L ≤ D.c) (hk : (meshSquare L k ∩ D.V).Nonempty) (ht : t ≤ 20) :
    bigSite L t k ⊆ D.Vp := by
  intro x hx
  obtain ⟨v, hv, hvV⟩ := hk
  refine Metric.mem_cthickening_of_dist_le x v _ _ hvV ?_
  rw [dist_eq_norm]
  refine (norm_le_two_mul (t := 11 * L) fun i => ?_).trans (by linarith)
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hv i)
  have h3 : t * L ≤ 20 * L := mul_le_mul_of_nonneg_right ht hL0.le
  rw [PiLp.sub_apply, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem threshold_congr {X : Type*} [TopologicalSpace X] {K E E' : Set X} {g g' : X → ℝ}
    (h : EqOn g g' K) : threshold K E E' g = threshold K E E' g' := by
  unfold threshold thresholdValues
  congr 1
  ext m
  refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hc => ?_
  have e : (fun t => g (c t)) = fun t => g' (c t) := funext fun t => h (hc t)
  rw [e]

private theorem annulus_subset {z : Plane} {L : ℝ} (hL : 0 < L) :
    siteAnnulus z L ⊆ closedSquare z (20 * L) := by
  intro x hx i
  have h1 := (abs_coord_le (x - z) i).trans (by simpa [dist_eq_norm] using hx.2)
  rw [PiLp.sub_apply] at h1
  linarith

private theorem net_congr {Λ : Set Plane} {z : Plane} {L : ℝ} {f g : Plane → ℝ}
    (h : EqOn f g (siteAnnulus z L)) (hf : NetMeetsCrossings Λ z L f) :
    NetMeetsCrossings Λ z L g := by
  intro b'
  have e : siteAnnulus z L ∩ {y | b' < g y} = siteAnnulus z L ∩ {y | b' < f y} := by
    ext y
    refine and_congr_right fun hy => ?_
    change b' < g y ↔ b' < f y
    rw [h hy]
  rw [e]
  exact hf b'

/-- "Stable" depends only on the values in `20 S`, §10.3. -/
theorem stable_congr {Λ : Set Plane} {z : Plane} {L τ b : ℝ} {f g : Plane → ℝ}
    (h : EqOn f g (closedSquare z (20 * L))) (hf : IsStableAt Λ z L τ b f) :
    IsStableAt Λ z L τ b g := by
  have hA := h.mono (annulus_subset hf.scale_pos)
  have hn : EqOn (fun x => -f x) (fun x => -g x) (closedSquare z (20 * L)) :=
    fun x hx => congrArg Neg.neg (h hx)
  refine ⟨hf.scale_pos, hf.net_subset, hf.continuousOn.congr h.symm, net_congr hA hf.net_above,
    net_congr (hn.mono (annulus_subset hf.scale_pos)) hf.net_below, fun x hx y hy => ?_,
    fun x hx y hy => ?_⟩
  · rw [← threshold_congr h]
    exact hf.saddle_above x hx y hy
  · rw [thresholdBelow_eq, ← threshold_congr hn, ← thresholdBelow_eq]
    exact hf.saddle_below x hx y hy

/-- Lemma 10.3 in one square after the other, proof of Lemma 10.8: the changes `u j`, `j ∈ s`, in
disjoint stable squares have no effect on the connections in a set `G` that contains these
squares. -/
theorem change_all {B : Set Plane} {L τ b w : ℝ} {k : ℕ} {Λ : Fin k → Set Plane}
    {z y : Fin k → Plane} {R : Fin k → ℝ} {f : C(Plane, ℝ)} {u : Fin k → C(Plane, ℝ)}
    (hB : ∀ j, closedSquare (z j) (20 * L) ⊆ B) (hst : ∀ j, IsStableAt (Λ j) (z j) L τ b f)
    (hy : ∀ j, y j ∈ closedSquare (z j) L) (hR : ∀ j, 2 * R j ≤ L)
    (hdis : Pairwise fun j l =>
      Disjoint (closedSquare (z j) (20 * L)) (closedSquare (z l) (20 * L)))
    (hu : ∀ j x, 2 * R j ≤ dist x (y j) → u j x = 0)
    (hf : ∀ j, ∀ x ∈ Metric.closedBall (y j) (2 * R j),
      |f x - b| ≤ τ / 4 ∧ |f x + u j x - b| ≤ τ / 4)
    (hw : 0 ≤ w) (hwτ : w ≤ τ / 4) {G : Set Plane} (hG : G ⊆ B) {p p' : Plane} (hp : p ∈ B)
    (hp' : p' ∈ B) (s : Finset (Fin k)) (hGs : ∀ l ∈ s, closedSquare (z l) (20 * L) ⊆ G)
    (hps : ∀ l ∈ s, p ∉ closedSquare (z l) (20 * L) ∧ p' ∉ closedSquare (z l) (20 * L)) :
    (JoinedIn (G ∩ {x | b + w < f x}) p p' ↔
      JoinedIn (G ∩ {x | b + w < (f + ∑ j ∈ s, u j) x}) p p') ∧
    (JoinedIn (G ∩ {x | f x < b - w}) p p' ↔
      JoinedIn (G ∩ {x | (f + ∑ j ∈ s, u j) x < b - w}) p p') := by
  classical
  have hball : ∀ j, Metric.closedBall (y j) (2 * R j) ⊆ closedSquare (z j) (20 * L) := fun j =>
    closedBall_subset_square (hy j) (by linarith [hR j, (hst j).scale_pos])
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => hGs j (Finset.mem_insert_of_mem hj))
      fun j hj => hps j (Finset.mem_insert_of_mem hj)
    have hz : ∀ x ∈ closedSquare (z l) (20 * L), (f + ∑ j ∈ s, u j) x = f x := fun x hx => by
      rw [ContinuousMap.add_apply, ContinuousMap.sum_apply, Finset.sum_eq_zero, add_zero]
      intro j hj
      refine hu j x (le_of_not_ge fun h => ?_)
      exact disjoint_left.1 (hdis (fun e : j = l => hl (e ▸ hj))) (hball j h) hx
    have hins : ∀ x, (f + ∑ j ∈ insert l s, u j) x = (f + ∑ j ∈ s, u j) x + u l x := fun x => by
      rw [Finset.sum_insert hl]
      simp only [ContinuousMap.add_apply]
      ring
    have hGl : G ∪ closedSquare (z l) (20 * L) = G :=
      union_eq_left.2 (hGs l (Finset.mem_insert_self _ _))
    have hpl := hps l (Finset.mem_insert_self _ _)
    have h := ChangeOutside.proof B (Λ l) (z l) (y l) L (R l) τ b w (f + ∑ j ∈ s, u j : C(Plane, ℝ))
      (f + ∑ j ∈ insert l s, u j : C(Plane, ℝ)) (hB l)
      (stable_congr (fun x hx => (hz x hx).symm) (hst l)) (hy l) (hR l)
      (ContinuousMap.continuous _).continuousOn (ContinuousMap.continuous _).continuousOn
      (fun x _ hx => by
        rw [hins, hu l x (not_le.1 hx).le, add_zero])
      (fun x hx => by
        rw [hins, hz x (hball l hx)]
        exact hf l x hx) hw hwτ p ⟨hp, hpl.1⟩ p' ⟨hp', hpl.2⟩ G hG
    rw [hGl] at h
    exact ⟨ih1.trans ⟨h.1, h.2.1⟩, ih2.trans ⟨h.2.2.1, h.2.2.2⟩⟩

end PlanarASD.NewLaw
