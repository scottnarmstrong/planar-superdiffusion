module

public import PlanarASD.Statements.Background.Topology.Paths
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.Interval.Finset.Box

/-!
# Short paths and finite nets in rectangles, disks and annuli

Proofs of `ShortPaths.Stmt` (proof of Proposition 6.2) and `PathNets.Stmt` (proof of Lemma 6.5,
§10.3, proof of Lemma 10.5).
-/

public section

open Set

namespace PlanarASD

/-- In a convex set the segment is a short path. -/
private theorem joinedIn_inter_closedBall_of_convex {B : Set Plane} (hB : Convex ℝ B) {x y : Plane}
    (hx : x ∈ B) (hy : y ∈ B) {C : ℝ} (hC : 1 ≤ C) :
    JoinedIn (B ∩ Metric.closedBall x (C * dist x y)) x y := by
  refine JoinedIn.of_segment_subset (subset_inter (hB.segment_subset hx hy) ?_)
  refine (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self ?_) ?_
  · exact mul_nonneg (zero_le_one.trans hC) dist_nonneg
  · rw [Metric.mem_closedBall, dist_comm]
    exact le_mul_of_one_le_left dist_nonneg hC

/-- The radial retraction of the punctured plane onto the annulus `r ≤ |w - z| ≤ R`. -/
private noncomputable def annulusProj (z : Plane) (r R : ℝ) (w : Plane) : Plane :=
  z + (max r (min R ‖w - z‖) * ‖w - z‖⁻¹) • (w - z)

private theorem continuousOn_annulusProj (z : Plane) (r R : ℝ) :
    ContinuousOn (annulusProj z r R) {z}ᶜ := by
  have h : Continuous fun w : Plane => ‖w - z‖ := (continuous_id.sub continuous_const).norm
  have h1 : ContinuousOn (fun w : Plane => max r (min R ‖w - z‖) * ‖w - z‖⁻¹) {z}ᶜ :=
    (continuous_const.max (continuous_const.min h)).continuousOn.mul
      (h.continuousOn.inv₀ fun w hw => norm_ne_zero_iff.2 (sub_ne_zero.2 hw))
  exact continuousOn_const.add (h1.smul (continuous_id.sub continuous_const).continuousOn)

private theorem dist_annulusProj {z w : Plane} {r R : ℝ} (hr : 0 < r) (hw : w ≠ z) :
    dist (annulusProj z r R w) z = max r (min R ‖w - z‖) := by
  have h0 : ‖w - z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hw)
  have h1 : 0 < max r (min R ‖w - z‖) := lt_max_of_lt_left hr
  rw [annulusProj, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos h1, abs_inv, abs_norm, mul_assoc, inv_mul_cancel₀ h0, mul_one]

private theorem annulusProj_of_mem {z w : Plane} {r R : ℝ} (hr : 0 < r) (h1 : r ≤ dist w z)
    (h2 : dist w z ≤ R) : annulusProj z r R w = w := by
  rw [dist_eq_norm] at h1 h2
  have h0 : ‖w - z‖ ≠ 0 := by linarith
  rw [annulusProj, min_eq_right h2, max_eq_right h1, mul_inv_cancel₀ h0, one_smul,
    add_sub_cancel]

/-- An annulus is path connected. -/
private theorem joinedIn_annulus {z x y : Plane} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hx : r ≤ dist x z ∧ dist x z ≤ R) (hy : r ≤ dist y z ∧ dist y z ≤ R) :
    JoinedIn {w | r ≤ dist w z ∧ dist w z ≤ R} x y := by
  have hc : IsPathConnected ({z}ᶜ : Set Plane) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank]; simp) z
  have hne : ∀ w : Plane, r ≤ dist w z → w ≠ z := by
    rintro w hw rfl
    rw [dist_self] at hw
    linarith
  obtain ⟨γ, hγ⟩ := hc.joinedIn x (hne x hx.1) y (hne y hy.1)
  have hcont : Continuous fun t => annulusProj z r R (γ t) :=
    (continuousOn_annulusProj z r R).comp_continuous γ.continuous hγ
  refine ⟨⟨⟨fun t => annulusProj z r R (γ t), hcont⟩, ?_, ?_⟩, fun t => ?_⟩
  · change annulusProj z r R (γ 0) = x
    rw [γ.source, annulusProj_of_mem hr hx.1 hx.2]
  · change annulusProj z r R (γ 1) = y
    rw [γ.target, annulusProj_of_mem hr hy.1 hy.2]
  · change r ≤ dist (annulusProj z r R (γ t)) z ∧ dist (annulusProj z r R (γ t)) z ≤ R
    rw [dist_annulusProj hr (hγ t)]
    exact ⟨le_max_left _ _, max_le hrR (min_le_left _ _)⟩

/-- Short paths in an annulus: the radial projection of the segment if the segment stays away from
the centre, and any path if the two points are far apart. -/
private theorem joinedIn_annulus_inter_closedBall {z x y : Plane} {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hx : r ≤ dist x z ∧ dist x z ≤ R) (hy : r ≤ dist y z ∧ dist y z ≤ R) :
    JoinedIn ({w | r ≤ dist w z ∧ dist w z ≤ R} ∩
      Metric.closedBall x (max 2 (4 * R / r) * dist x y)) x y := by
  by_cases hfar : ∀ w ∈ segment ℝ x y, r / 2 ≤ dist w z
  · have hne : ∀ w ∈ segment ℝ x y, w ≠ z := by
      rintro w hw rfl
      have := hfar w hw
      rw [dist_self] at this
      linarith
    have hcont : ContinuousOn (annulusProj z r R) (segment ℝ x y) :=
      (continuousOn_annulusProj z r R).mono hne
    have hs : IsPathConnected (segment ℝ x y) :=
      (convex_segment x y).isPathConnected ⟨x, left_mem_segment _ _ _⟩
    have h := (hs.image' hcont).joinedIn _
      ⟨x, left_mem_segment _ _ _, annulusProj_of_mem hr hx.1 hx.2⟩ _
      ⟨y, right_mem_segment _ _ _, annulusProj_of_mem hr hy.1 hy.2⟩
    refine h.mono ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, Metric.mem_closedBall.2 ?_⟩
    · change r ≤ dist (annulusProj z r R w) z ∧ dist (annulusProj z r R w) z ≤ R
      rw [dist_annulusProj hr (hne w hw)]
      exact ⟨le_max_left _ _, max_le hrR (min_le_left _ _)⟩
    have hwx : dist w x ≤ dist x y := by
      have := (convex_closedBall x (dist x y)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.2 (dist_comm y x).le) hw
      exact Metric.mem_closedBall.1 this
    have hwR : ‖w - z‖ ≤ R := by
      have := (convex_closedBall z R).segment_subset (Metric.mem_closedBall.2 hx.2)
        (Metric.mem_closedBall.2 hy.2) hw
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 this
    have h0 : ‖w - z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne w hw))
    -- the projection moves `w` by `(r - |w - z|)⁺`
    have hmove : dist (annulusProj z r R w) w ≤ dist x y := by
      have e : annulusProj z r R w - w = (max r ‖w - z‖ * ‖w - z‖⁻¹ - 1) • (w - z) := by
        rw [annulusProj, min_eq_right hwR, sub_smul, one_smul]
        abel
      have hge : 1 ≤ max r ‖w - z‖ * ‖w - z‖⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (lt_of_le_of_ne (norm_nonneg _) h0.symm)]
        exact le_max_right _ _
      have e2 : (max r ‖w - z‖ * ‖w - z‖⁻¹ - 1) * ‖w - z‖ = max r ‖w - z‖ - ‖w - z‖ := by
        rw [sub_mul, mul_assoc, inv_mul_cancel₀ h0, mul_one, one_mul]
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by linarith), e2]
      rcases le_total r ‖w - z‖ with h | h
      · rw [max_eq_right h, sub_self]; exact dist_nonneg
      · rw [max_eq_left h]
        have htri := dist_triangle x w z
        rw [dist_comm x w, dist_eq_norm w z] at htri
        linarith [hx.1]
    calc dist (annulusProj z r R w) x
        ≤ dist (annulusProj z r R w) w + dist w x := dist_triangle _ _ _
      _ ≤ 2 * dist x y := by linarith
      _ ≤ max 2 (4 * R / r) * dist x y :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · push Not at hfar
    obtain ⟨w, hw, hwz⟩ := hfar
    have hwx : dist w x ≤ dist x y := by
      have := (convex_closedBall x (dist x y)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.2 (dist_comm y x).le) hw
      exact Metric.mem_closedBall.1 this
    have hxy : r / 2 ≤ dist x y := by
      have htri := dist_triangle x w z
      rw [dist_comm x w] at htri
      linarith [hx.1]
    have hbig : 2 * R ≤ max 2 (4 * R / r) * dist x y := by
      refine le_trans ?_ (mul_le_mul (le_max_right _ _) hxy (by positivity)
        (zero_le_two.trans (le_max_left _ _)))
      have : 4 * R / r * (r / 2) = 2 * R := by field_simp; ring
      rw [this]
    refine (joinedIn_annulus hr hrR hx hy).mono (subset_inter Subset.rfl fun v hv => ?_)
    have htri := dist_triangle v z x
    rw [dist_comm z x] at htri
    exact Metric.mem_closedBall.2 (by linarith [hv.2, hx.2])

private theorem isBounded_of_isRegion {B : Set Plane} (hB : IsRegion B) :
    Bornology.IsBounded B := by
  rcases hB with ⟨a, b, -, rfl⟩ | ⟨z, r, -, rfl⟩ | ⟨z, r, R, -, -, rfl⟩
  · refine (Metric.isBounded_closedBall (x := (0 : Plane))
      (r := ‖a‖ + ‖b‖ + (‖a‖ + ‖b‖))).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    have hc : ∀ i, |x i| ≤ ‖a‖ + ‖b‖ := fun i => by
      have h1 := PiLp.norm_apply_le a i
      have h2 := PiLp.norm_apply_le b i
      rw [Real.norm_eq_abs] at h1 h2
      have h3 := neg_abs_le (a i)
      have h4 := le_abs_self (b i)
      exact abs_le.2 ⟨by linarith [(hx i).1, abs_nonneg (b i)], by
        linarith [(hx i).2, abs_nonneg (a i)]⟩
    have h0 : 0 ≤ ‖a‖ + ‖b‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by linarith)]
    have s0 : ‖x 0‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc 0) 2
    have s1 : ‖x 1‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc 1) 2
    nlinarith
  · exact Metric.isBounded_closedBall
  · exact (Metric.isBounded_closedBall (x := z) (r := R)).subset
      fun x hx => Metric.mem_closedBall.2 hx.2

/-- Two points of `B` at the distance `s` are joined in `B` by a path that stays within the distance
`C s` of the first one (proof of Proposition 6.2). -/
theorem ShortPaths.proof : ShortPaths.Stmt := by
  rintro B (⟨a, b, -, rfl⟩ | ⟨z, r, -, rfl⟩ | ⟨z, r, R, hr, hrR, rfl⟩)
  · refine ⟨1, one_pos, fun x hx y hy => joinedIn_inter_closedBall_of_convex ?_ hx hy le_rfl⟩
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
  · exact ⟨1, one_pos, fun x hx y hy =>
      joinedIn_inter_closedBall_of_convex (convex_closedBall z r) hx hy le_rfl⟩
  · exact ⟨max 2 (4 * R / r), lt_of_lt_of_le two_pos (le_max_left _ _), fun x hx y hy =>
      joinedIn_annulus_inter_closedBall hr hrR.le hx hy⟩

/-- A bounded set of the plane has finite nets with at most `C δ⁻²` points, for `δ ≤ 1`. -/
private theorem exists_net {B : Set Plane} (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∃ N : Finset Plane, (N : Set Plane) ⊆ B ∧
      (N.card : ℝ) ≤ C * δ⁻¹ ^ 2 ∧ ∀ x ∈ B, ∃ y ∈ N, dist x y ≤ 2 * δ := by
  classical
  obtain ⟨M, hM0, hM⟩ := hB.exists_pos_norm_le
  refine ⟨(2 * M + 3) ^ 2, by positivity, fun δ hδ => ?_⟩
  let idx : Plane → ℤ × ℤ := fun x => (⌊x 0 / δ⌋, ⌊x 1 / δ⌋)
  let m : ℤ := ⌊M / δ⌋ + 1
  let I : Finset (ℤ × ℤ) := Finset.Icc (-m) m ×ˢ Finset.Icc (-m) m
  have hI : ∀ x ∈ B, idx x ∈ I := by
    intro x hx
    have h : ∀ i, ⌊x i / δ⌋ ∈ Finset.Icc (-m) m := by
      intro i
      have h1 : |x i| ≤ M := by
        have := PiLp.norm_apply_le x i
        rw [Real.norm_eq_abs] at this
        exact this.trans (hM x hx)
      have h2 := abs_le.1 h1
      have h3 : x i / δ ≤ M / δ := div_le_div_of_nonneg_right h2.2 hδ.1.le
      have h4 : -(M / δ) ≤ x i / δ := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right h2.1 hδ.1.le
      rw [Finset.mem_Icc]
      refine ⟨Int.le_floor.2 ?_, (Int.floor_le_floor h3).trans (Int.le_add_one le_rfl)⟩
      have h5 := Int.lt_floor_add_one (M / δ)
      simp only [m]; push_cast; linarith
    exact Finset.mem_product.2 ⟨h 0, h 1⟩
  have hrep : ∀ k ∈ I.filter (fun k => ∃ x ∈ B, idx x = k), ∃ x ∈ B, idx x = k :=
    fun k hk => (Finset.mem_filter.1 hk).2
  choose! rep hrepB hrepi using hrep
  refine ⟨(I.filter fun k => ∃ x ∈ B, idx x = k).image rep, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    exact hrepB k hk
  · have hm0 : 0 ≤ m := by
      have : 0 ≤ ⌊M / δ⌋ := Int.floor_nonneg.2 (div_nonneg hM0.le hδ.1.le)
      omega
    have hcard : (((I.filter fun k => ∃ x ∈ B, idx x = k).image rep).card : ℝ) ≤
        (2 * m + 1) ^ 2 := by
      have h1 : ((I.filter fun k => ∃ x ∈ B, idx x = k).image rep).card ≤ I.card :=
        Finset.card_image_le.trans (Finset.card_filter_le _ _)
      have h2 : (I.card : ℤ) = (2 * m + 1) ^ 2 := by
        simp only [I, Finset.card_product, Int.card_Icc]
        push_cast
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      calc _ ≤ (I.card : ℝ) := by exact_mod_cast h1
        _ = (2 * m + 1) ^ 2 := by exact_mod_cast h2
    refine hcard.trans ?_
    rw [← mul_pow]
    have h0 : (0 : ℝ) ≤ 2 * m + 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * m + 1)
    refine pow_le_pow_left₀ h0 ?_ 2
    have hm : (m : ℝ) ≤ M / δ + 1 := by
      simp only [m]; push_cast; linarith [Int.floor_le (M / δ)]
    have h1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ.1).2 hδ.2
    rw [div_eq_mul_inv] at hm
    linarith
  · intro x hx
    have hk : idx x ∈ I.filter (fun k => ∃ x ∈ B, idx x = k) :=
      Finset.mem_filter.2 ⟨hI x hx, x, hx, rfl⟩
    refine ⟨rep (idx x), Finset.mem_image_of_mem _ hk, ?_⟩
    have hsame : ∀ i : Fin 2, ⌊x i / δ⌋ = ⌊rep (idx x) i / δ⌋ := by
      intro i
      have h := hrepi _ hk
      fin_cases i
      · exact (congrArg Prod.fst h).symm
      · exact (congrArg Prod.snd h).symm
    have hc : ∀ i, |(x - rep (idx x)) i| ≤ δ := by
      intro i
      have h := Int.abs_sub_lt_one_of_floor_eq_floor (hsame i)
      rw [← sub_div, abs_div, abs_of_pos hδ.1, div_lt_one hδ.1] at h
      simpa using h.le
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by linarith [hδ.1])]
    have s0 : ‖(x - rep (idx x)) 0‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc 0) 2
    have s1 : ‖(x - rep (idx x)) 1‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc 1) 2
    nlinarith

/-- Finite nets reached by short paths (proof of Proposition 6.2, proof of Lemma 6.5, §10.3, proof
of Lemma 10.5). -/
theorem PathNets.proof : PathNets.Stmt := by
  intro B hB
  obtain ⟨C₀, hC₀, hpath⟩ := ShortPaths.proof B hB
  obtain ⟨C₁, hC₁, hnet⟩ := exists_net (isBounded_of_isRegion hB)
  set A : ℝ := 2 * max C₀ 1 with hA
  have hA2 : 2 ≤ A := by rw [hA]; linarith [le_max_right C₀ 1]
  have hA0 : 0 < A := by linarith
  refine ⟨C₁ * A ^ 2, by positivity, fun ρ hρ => ?_⟩
  have hδ : ρ / A ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hρ.1 hA0, (div_le_one hA0).2 (hρ.2.trans (by linarith))⟩
  obtain ⟨N, hN, hcard, hcov⟩ := hnet _ hδ
  refine ⟨N, hN, ?_, fun x hx => ?_⟩
  · refine hcard.trans (le_of_eq ?_)
    rw [inv_div, div_eq_mul_inv, mul_pow, mul_assoc]
  · obtain ⟨y, hy, hxy⟩ := hcov x hx
    refine ⟨y, hy, (hpath x hx y (hN hy)).mono
      (inter_subset_inter_right _ (Metric.closedBall_subset_closedBall ?_))⟩
    calc C₀ * dist x y ≤ max C₀ 1 * (2 * (ρ / A)) :=
          mul_le_mul (le_max_left _ _) hxy dist_nonneg (zero_le_one.trans (le_max_right _ _))
      _ = ρ := by
          rw [show max C₀ 1 * (2 * (ρ / A)) = A * (ρ / A) by rw [hA]; ring]
          exact mul_div_cancel₀ ρ hA0.ne'

end PlanarASD
