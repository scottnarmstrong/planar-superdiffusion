module

public import PlanarASD.Statements.Insertion.Conclusion
public import PlanarASD.Statements.Insertion.Shores
import PlanarASD.Proofs.Insertion.Shores.Carrying
import PlanarASD.Proofs.Insertion.Stability.Squares
import PlanarASD.Proofs.Topology.Continua

/-!
# The contours in the interior of the rectangle

Proof of `InnerContours.Stmt` (step `u.inner.contours`, proof of Proposition 3.5). Lemma 10.2 is
used directly if `U` separates the lower and the upper side, and after the reflection that
interchanges the coordinates if it separates the left and the right side.
-/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarASD

open Stability

/-- The conclusion of Lemma 10.2 when `U` separates the two sides with `x i` constant: the sets
`Γ v` cross the rectangle in the direction `j` and keep the distance `ρ` from the sides `i`. -/
private def Carry (a b : Plane) (f U : Plane → ℝ) (A η : ℝ) (i j : Fin 2) : Prop :=
  ∃ (p q : Plane) (ρ : ℝ) (𝒱 : Set ℝ) (h : ℝ → ℝ) (Γ : ℝ → Set Plane),
    (∀ k, (∃ s : ℚ, p k = s) ∧ (∃ s : ℚ, q k = s) ∧
      a k < p k ∧ p k < b k ∧ a k < q k ∧ q k < b k) ∧
    0 < ρ ∧ 0 < volume 𝒱 ∧
    (∀ v ∈ 𝒱, Γ v ⊆ closedRect a b ∧ IsCompact (Γ v) ∧ IsConnected (Γ v) ∧
      (∀ x ∈ Γ v, f x = h v ∧ U x = v) ∧
      (∃ x ∈ Γ v, x j = a j) ∧ (∃ x ∈ Γ v, x j = b j) ∧
      (∀ x ∈ Γ v, ρ ≤ dist x p ∧ ρ ≤ dist x q ∧ a i + ρ ≤ x i ∧ x i ≤ b i - ρ) ∧
      Separates (closedRect a b) (Γ v) {p} {q} ∧
      ∀ x ∈ Γ v, ∀ Δ ∈ 𝓝 x,
        (∃ y ∈ Δ, JoinedIn (closedRect a b ∩ {z | h v < f z}) y p) ∧
        ∃ y ∈ Δ, JoinedIn (closedRect a b ∩ {z | f z < h v}) y q) ∧
    (StrictMonoOn h 𝒱 ∨ StrictAntiOn h 𝒱) ∧
    ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, |v - v'| ≤ A * |h v - h v'| ^ η

/-! ## The reflection -/

private noncomputable def swapPt (x : Plane) : Plane :=
  WithLp.toLp 2 fun k => x (Equiv.swap (0 : Fin 2) 1 k)

private theorem swapPt_apply (x : Plane) (k : Fin 2) :
    swapPt x k = x (Equiv.swap (0 : Fin 2) 1 k) := rfl

private theorem swapPt_swapPt (x : Plane) : swapPt (swapPt x) = x := by
  ext k
  rw [swapPt_apply, swapPt_apply, Equiv.swap_apply_self]

private theorem swapPt_zero (x : Plane) : swapPt x 0 = x 1 := by
  rw [swapPt_apply, Equiv.swap_apply_left]

private theorem swapPt_one (x : Plane) : swapPt x 1 = x 0 := by
  rw [swapPt_apply, Equiv.swap_apply_right]

private noncomputable def swapIso : Plane ≃ᵢ Plane where
  toEquiv := ⟨swapPt, swapPt, swapPt_swapPt, swapPt_swapPt⟩
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change dist (swapPt x) (swapPt y) = dist x y
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      swapPt_zero, swapPt_zero, swapPt_one, swapPt_one, add_comm]

private theorem mem_rect_swap {a b x : Plane} :
    x ∈ closedRect (swapPt a) (swapPt b) ↔ swapPt x ∈ closedRect a b := by
  change (∀ k, _) ↔ ∀ k, _
  rw [Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [swapPt_zero, swapPt_one]
  exact and_comm

private theorem contourDist_swap (f : Plane → ℝ) {B B' : Set Plane}
    (hB : ∀ z, z ∈ B' ↔ swapPt z ∈ B) (x y : Plane) :
    contourDist (fun z => f (swapPt z)) B' x y = contourDist f B (swapPt x) (swapPt y) := by
  unfold contourDist
  congr 1
  have hc : Continuous swapPt := swapIso.continuous
  ext m
  constructor
  · rintro ⟨E, hE, hk, hcon, hx, hy, rfl⟩
    refine ⟨swapPt '' E, ?_, hk.image hc, hcon.image _ hc.continuousOn,
      mem_image_of_mem _ hx, mem_image_of_mem _ hy, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hB z).1 (hE hz)
    · unfold osc
      rw [image_image]
  · rintro ⟨E, hE, hk, hcon, hx, hy, rfl⟩
    refine ⟨swapPt '' E, ?_, hk.image hc, hcon.image _ hc.continuousOn,
      ⟨_, hx, swapPt_swapPt x⟩, ⟨_, hy, swapPt_swapPt y⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hB, swapPt_swapPt]
      exact hE hz
    · unfold osc
      rw [image_image]
      simp only [swapPt_swapPt]

private theorem encard_large_comp {X Y : Type*} [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y)
    (g : Y → ℝ) (h : ℝ) {d : ℝ} (hd : 0 < d) :
    (largeComponents (fun x => g (e x)) h d).encard ≤ (largeComponents g h d).encard := by
  refine encard_le_encard_of_injOn (f := fun C => e '' C) ?_
    (e.injective.image_injective.injOn)
  rintro C ⟨⟨x, rfl⟩, hdiam⟩
  have hx : x ∈ {y | g (e y) ≠ h} := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx, diam_empty] at hdiam
    exact absurd hdiam (not_le.2 hd)
  refine ⟨⟨e x, ?_⟩, by rwa [e.diam_image]⟩
  have himg : e '' {y | g (e y) ≠ h} = {y | g y ≠ h} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      change g (e (e.symm z)) ≠ h
      rwa [e.apply_symm_apply]
  have key := e.toHomeomorph.image_connectedComponentIn (s := {y | g (e y) ≠ h}) hx
  rw [e.coe_toHomeomorph, himg] at key
  exact key

/-! ## Lemma 10.2 in the two directions -/

private theorem carry_one {a b : Plane} {f U : Plane → ℝ} {A η : ℝ}
    (H : CarriedData a b f U A η) : Carry a b f U A η 1 0 :=
  CarryingContours.proof a b f U A η H

private theorem carry_zero {a b : Plane} {f U : Plane → ℝ} {A η : ℝ} (hab : ∀ k, a k < b k)
    (hf : Continuous f) (hA : 0 < A) (hη : 0 < η)
    (hcar : ∀ x ∈ closedRect a b, ∀ y ∈ closedRect a b,
      |U x - U y| ≤ A * contourDist f (closedRect a b) x y ^ η)
    (hcomp : ∀ d : ℝ, 0 < d → ∃ n : ℕ, ∀ h : ℝ,
      (largeComponents (fun x : closedRect a b => f x.1) h d).encard ≤ n)
    (hgap : ∀ x ∈ closedRect a b, ∀ y ∈ closedRect a b, x 0 = a 0 → y 0 = b 0 → U x < U y) :
    Carry a b f U A η 0 1 := by
  have hsc : Continuous swapPt := swapIso.continuous
  set a' := swapPt a with ha'
  set b' := swapPt b with hb'
  have hmem : ∀ z, z ∈ closedRect a' b' ↔ swapPt z ∈ closedRect a b := fun z => mem_rect_swap
  have hmem' : ∀ z, swapPt z ∈ closedRect a' b' ↔ z ∈ closedRect a b := fun z => by
    rw [hmem, swapPt_swapPt]
  let e : closedRect a' b' ≃ᵢ closedRect a b :=
    { toFun := fun z => ⟨swapPt z.1, (hmem _).1 z.2⟩
      invFun := fun z => ⟨swapPt z.1, (hmem' _).2 z.2⟩
      left_inv := fun z => Subtype.ext (swapPt_swapPt _)
      right_inv := fun z => Subtype.ext (swapPt_swapPt _)
      isometry_toFun := Isometry.of_dist_eq fun x y => swapIso.dist_eq x.1 y.1 }
  have H : CarriedData a' b' (fun z => f (swapPt z)) (fun z => U (swapPt z)) A η := by
    refine ⟨fun k => hab _, (hf.comp hsc).continuousOn, hA, hη, fun x hx y hy => ?_,
      fun d hd => ?_, fun x hx y hy => ?_⟩
    · rw [contourDist_swap f hmem]
      exact hcar _ ((hmem x).1 hx) _ ((hmem y).1 hy)
    · obtain ⟨n, hn⟩ := hcomp d hd
      exact ⟨n, fun h => (encard_large_comp e (fun x => f x.1) h hd).trans (hn h)⟩
    · refine hgap _ ((hmem _).1 x.2) _ ((hmem _).1 y.2) ?_ ?_
      · have h1 : x.1 1 = a' 1 := hx
        rw [swapPt_zero, h1, ha', swapPt_one]
      · have h1 : y.1 1 = b' 1 := hy
        rw [swapPt_zero, h1, hb', swapPt_one]
  obtain ⟨p, q, ρ, 𝒱, h, Γ, hpq, hρ, hvol, hΓ, hmono, hhold⟩ := carry_one H
  refine ⟨swapPt p, swapPt q, ρ, 𝒱, h, fun v => swapPt '' Γ v, fun k => ?_, hρ, hvol,
    fun v hv => ?_, hmono, hhold⟩
  · have h1 := hpq (Equiv.swap (0 : Fin 2) 1 k)
    have e1 : a' (Equiv.swap (0 : Fin 2) 1 k) = a k := by
      rw [ha', swapPt_apply, Equiv.swap_apply_self]
    have e2 : b' (Equiv.swap (0 : Fin 2) 1 k) = b k := by
      rw [hb', swapPt_apply, Equiv.swap_apply_self]
    rwa [e1, e2] at h1
  obtain ⟨hsub, hk, hcon, hval, ⟨x₀, hx₀, hx₀a⟩, ⟨x₁, hx₁, hx₁b⟩, hfar, hsep, hacc⟩ := hΓ v hv
  refine ⟨?_, hk.image hsc, hcon.image _ hsc.continuousOn, ?_, ⟨_, mem_image_of_mem _ hx₀, ?_⟩,
    ⟨_, mem_image_of_mem _ hx₁, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hmem z).1 (hsub hz)
  · rintro _ ⟨z, hz, rfl⟩
    exact hval z hz
  · rw [swapPt_one, hx₀a, ha', swapPt_zero]
  · rw [swapPt_one, hx₁b, hb', swapPt_zero]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hfar z hz
    have e1 : a' 1 = a 0 := by rw [ha', swapPt_one]
    have e2 : b' 1 = b 0 := by rw [hb', swapPt_one]
    refine ⟨(swapIso.dist_eq z p).symm ▸ h1, (swapIso.dist_eq z q).symm ▸ h2, ?_, ?_⟩
    · rwa [swapPt_zero, ← e1]
    · rwa [swapPt_zero, ← e2]
  · intro S hS hSc hSp hSq
    obtain ⟨y, hyS, hyp⟩ := hSp
    obtain ⟨y', hy'S, hy'q⟩ := hSq
    rw [mem_singleton_iff] at hyp hy'q
    obtain ⟨z, ⟨w, hwS, rfl⟩, hzΓ⟩ := hsep (swapPt '' S)
      (by rintro _ ⟨w, hw, rfl⟩; exact (hmem' w).2 (hS hw)) (hSc.image _ hsc.continuousOn)
      ⟨p, ⟨y, hyS, by rw [hyp, swapPt_swapPt]⟩, rfl⟩
      ⟨q, ⟨y', hy'S, by rw [hy'q, swapPt_swapPt]⟩, rfl⟩
    exact ⟨w, hwS, ⟨_, hzΓ, swapPt_swapPt w⟩⟩
  · rintro _ ⟨x, hx, rfl⟩ Δ hΔ
    obtain ⟨⟨y, hy, hyp⟩, y', hy', hy'q⟩ := hacc x hx (swapPt ⁻¹' Δ) (hsc.continuousAt hΔ)
    refine ⟨⟨swapPt y, hy, (hyp.map hsc.continuousOn).mono ?_⟩,
      swapPt y', hy', (hy'q.map hsc.continuousOn).mono ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(hmem z).1 hz.1, hz.2⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(hmem z).1 hz.1, hz.2⟩

/-! ## The pieces in the middle third and the set `V` -/

/-- Step `u.inner.contours`, proof of Proposition 3.5. -/
theorem InnerContours.proof : InnerContours.Stmt := by
  intro f a b U A η i hab hA hη hcar hcomp hgap
  obtain ⟨j, hij, H⟩ : ∃ j : Fin 2, i ≠ j ∧ Carry a b f U A η i j := by
    fin_cases i
    · exact ⟨1, by decide, carry_zero hab f.continuous hA hη hcar hcomp hgap⟩
    · refine ⟨0, by decide, carry_one ⟨hab, f.continuous.continuousOn, hA, hη, hcar, hcomp,
        fun x hx y hy => hgap _ x.2 _ y.2 hx hy⟩⟩
  obtain ⟨p, q, ρ, 𝒱, h, Γ, hpq, hρ, hvol, hΓ, hmono, hhold⟩ := H
  have hk : ∀ k : Fin 2, k = i ∨ k = j := fun k => by omega
  set d := b j - a j with hd
  have hd0 : 0 < d := sub_pos.2 (hab j)
  have hcj : Continuous fun x : Plane => x j := PiLp.continuous_apply 2 _ j
  set F : Set Plane := {x | a j + d / 3 ≤ x j ∧ x j ≤ b j - d / 3} with hF
  have hFc : IsClosed F := (isClosed_le continuous_const hcj).inter
    (isClosed_le hcj continuous_const)
  set mid := (a j + b j) / 2 with hmid
  have hz : ∀ v, ∃ z : Plane, v ∈ 𝒱 → z ∈ Γ v ∧ z j = mid := by
    intro v
    by_cases hv : v ∈ 𝒱
    · obtain ⟨-, -, hcon, -, ⟨x₀, hx₀, hx₀a⟩, ⟨x₁, hx₁, hx₁b⟩, -⟩ := hΓ v hv
      have hmem : mid ∈ Icc (x₀ j) (x₁ j) := by
        rw [hx₀a, hx₁b, hmid]
        constructor <;> linarith [hab j]
      obtain ⟨z, hz, hzm⟩ := hcon.isPreconnected.intermediate_value hx₀ hx₁ hcj.continuousOn hmem
      exact ⟨z, fun _ => ⟨hz, hzm⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose z hz using hz
  set Γ' : ℝ → Set Plane := fun v => connectedComponentIn (Γ v ∩ F) (z v) with hΓ'
  have hzF : ∀ v ∈ 𝒱, z v ∈ Γ v ∩ F := by
    intro v hv
    refine ⟨(hz v hv).1, ?_⟩
    change a j + d / 3 ≤ z v j ∧ z v j ≤ b j - d / 3
    rw [(hz v hv).2, hmid, hd]
    constructor <;> linarith [hab j]
  have hΓ'sub : ∀ v, Γ' v ⊆ Γ v ∩ F := fun v => connectedComponentIn_subset _ _
  -- the compact set that contains all pieces
  set K : Set Plane := closedRect a b ∩ F ∩ {x | a i + ρ ≤ x i ∧ x i ≤ b i - ρ} ∩
    {x | ρ ≤ dist x p ∧ ρ ≤ dist x q} with hK
  have hΓ'K : ∀ v ∈ 𝒱, Γ' v ⊆ K := by
    intro v hv x hx
    obtain ⟨hxΓ, hxF⟩ := hΓ'sub v hx
    obtain ⟨hsub, -, -, -, -, -, hfar, -⟩ := hΓ v hv
    obtain ⟨h1, h2, h3, h4⟩ := hfar x hxΓ
    exact ⟨⟨⟨hsub hxΓ, hxF⟩, h3, h4⟩, h1, h2⟩
  set δ := min (d / 3) ρ with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) hρ
  have hδd : δ ≤ d / 3 := min_le_left _ _
  have hδρ : δ ≤ ρ := min_le_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min (by positivity : 0 < δ / 4) one_pos)
    (by norm_num : (3 : ℝ)⁻¹ < 1)
  set s : ℝ := (3 : ℝ) ^ (-(n : ℤ)) with hs
  have hsn : s = (3 : ℝ)⁻¹ ^ n := by rw [hs, zpow_neg, zpow_natCast, inv_pow]
  have hs0 : 0 < s := zpow_pos (by norm_num) _
  have hsδ : s ≤ δ / 4 := by rw [hsn]; exact (hn.trans_le (min_le_left _ _)).le
  have hs1 : s ≤ 1 := by rw [hsn]; exact (hn.trans_le (min_le_right _ _)).le
  have hBb : Bornology.IsBounded (closedRect a b) := by
    refine (isBounded_closedBall (x := a) (r := (b 0 - a 0) + (b 1 - a 1))).subset fun x hx => ?_
    have h0 := hx 0
    have h1 := hx 1
    have e0 := hab 0
    have e1 := hab 1
    rw [mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have g0 : |x 0 - a 0| ≤ b 0 - a 0 := abs_le.2 ⟨by linarith, by linarith⟩
    have g1 : |x 1 - a 1| ≤ b 1 - a 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := pow_le_pow_left₀ (abs_nonneg _) g0 2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) g1 2
    nlinarith [mul_nonneg (sub_pos.2 e0).le (sub_pos.2 e1).le]
  obtain ⟨R, hR, hBR⟩ := exists_radius hBb
  obtain ⟨S, hS, -⟩ := exists_index_finset hR hs0 hs1
  classical
  set T := S.filter fun k => (meshSquare s k ∩ K).Nonempty with hT
  set V := ⋃ k ∈ T, meshSquare s k with hV
  have hKV : K ⊆ V := by
    intro x hx
    have h1 : x ∈ meshSquare s fun k => ⌊x k / s⌋ := by
      refine mem_meshSquare.2 fun k => ⟨?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (x k / s)) hs0.le
        rwa [mul_div_cancel₀ _ hs0.ne'] at h1
      · have h1 := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (x k / s)).le hs0.le
        rwa [mul_div_cancel₀ _ hs0.ne'] at h1
    refine mem_biUnion (Finset.mem_filter.2 ⟨hS _ ⟨x, h1, hBR hx.1.1.1⟩, x, h1, hx⟩) h1
  have hVK : ∀ y ∈ V, ∃ x ∈ K, ∀ k, |y k - x k| ≤ s := by
    intro y hy
    obtain ⟨k, hkT, hyk⟩ := mem_iUnion₂.1 hy
    obtain ⟨x, hxk, hxK⟩ := (Finset.mem_filter.1 hkT).2
    refine ⟨x, hxK, fun l => ?_⟩
    have h1 := (mem_meshSquare.1 hyk) l
    have h2 := (mem_meshSquare.1 hxk) l
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  -- the points of `V` are far from the boundary
  have hVco : ∀ y ∈ V, ∀ k, a k + (δ - s) ≤ y k ∧ y k ≤ b k - (δ - s) := by
    intro y hy k
    obtain ⟨x, hx, hxy⟩ := hVK y hy
    have h1 := abs_le.1 (hxy k)
    rcases hk k with rfl | rfl
    · have h2 := hx.1.2
      constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]
    · have h2 := hx.1.1.2
      constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]
  have hVB : V ⊆ closedRect a b := fun y hy k => by
    have h1 := hVco y hy k
    constructor <;> linarith [h1.1, h1.2]
  have hBclosed : IsClosed (closedRect a b) := by
    have e : closedRect a b = ⋂ k, {x : Plane | a k ≤ x k} ∩ {x | x k ≤ b k} := by
      ext x; simp [closedRect]
    rw [e]
    have hc : ∀ k : Fin 2, Continuous fun x : Plane => x k := fun k => PiLp.continuous_apply 2 _ k
    exact isClosed_iInter fun k => (isClosed_le continuous_const (hc k)).inter
      (isClosed_le (hc k) continuous_const)
  obtain ⟨c, hc0, hcδ⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 4 by positivity)
  obtain ⟨d₀, hd₀0, hd₀1⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (d / 6) from
    lt_min one_pos (by positivity))
  have hfar : ∀ y ∈ V, ∀ w ∈ frontier (closedRect a b) ∪ {p, q}, 2 * (c : ℝ) ≤ dist y w := by
    intro y hy w hw
    have h2c : 2 * (c : ℝ) ≤ δ - 2 * s := by linarith
    rcases hw with hw | hw
    · have hwB : w ∈ closedRect a b := hBclosed.frontier_subset hw
      obtain ⟨k, hwk⟩ : ∃ k, w k = a k ∨ w k = b k := by
        by_contra hcon
        push Not at hcon
        refine hw.2 (mem_interior_iff_mem_nhds.2 ?_)
        have h1 : ∀ᶠ x : Plane in 𝓝 w, ∀ k, x k ∈ Ioo (a k) (b k) := by
          refine eventually_all.2 fun k => ?_
          have hc : Continuous fun x : Plane => x k := PiLp.continuous_apply 2 _ k
          exact (hc.tendsto w).eventually (Ioo_mem_nhds
            (lt_of_le_of_ne (hwB k).1 (hcon k).1.symm) (lt_of_le_of_ne (hwB k).2 (hcon k).2))
        exact h1.mono fun x hx k => ⟨(hx k).1.le, (hx k).2.le⟩
      have h1 : |y k - w k| ≤ dist y w := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (y - w) k
      have h2 := hVco y hy k
      rcases hwk with hwk | hwk
      · rw [hwk] at h1
        linarith [le_abs_self (y k - a k), h2.1]
      · rw [hwk] at h1
        linarith [neg_le_abs (y k - b k), h2.2]
    · obtain ⟨x, hx, hxy⟩ := hVK y hy
      have h1 : dist x y ≤ 2 * s := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
          abs_sub_comm (x 0), abs_sub_comm (x 1)]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (hxy 0) 2
        have h3 := pow_le_pow_left₀ (abs_nonneg _) (hxy 1) 2
        nlinarith
      have h2 : ρ ≤ dist x w := by
        rcases hw with rfl | rfl
        · exact hx.2.1
        · exact hx.2.2
      linarith [dist_triangle x y w]
  refine ⟨p, q, n, T, c, d₀, 𝒱, h, Γ, Γ', fun k => ⟨(hpq k).1, (hpq k).2.1⟩, ?_,
    ⟨hd₀0, hd₀1.trans_le (min_le_left _ _)⟩, ?_⟩
  · refine ⟨hab, fun k => ?_, fun k => ?_, hVB,
      T.finite_toSet.isCompact_biUnion fun k _ => isCompact_closedSquare _ _, hc0, hfar⟩
    · exact ⟨(hpq k).2.2.1.le, (hpq k).2.2.2.1.le⟩
    · exact ⟨(hpq k).2.2.2.2.1.le, (hpq k).2.2.2.2.2.le⟩
  refine ⟨hvol, hmono, hhold, fun v hv => (hΓ v hv).1, fun v hv => (hΓ v hv).2.2.2.1,
    fun v hv => (hΓ v hv).2.2.2.2.2.2.2.1, fun v hv => ?_⟩
  obtain ⟨-, hcpt, hcon, hval, ⟨x₀, hx₀, hx₀a⟩, -, -, -, hacc⟩ := hΓ v hv
  have hsubΓ : Γ' v ⊆ Γ v := fun x hx => (hΓ'sub v hx).1
  have hcpt' : IsCompact (Γ' v) := hcpt.of_isClosed_subset
    (isClosed_connectedComponentIn_of_isClosed (hcpt.isClosed.inter hFc) _) hsubΓ
  refine ⟨hsubΓ, ⟨hcpt', isConnected_connectedComponentIn_iff.2 (hzF v hv),
    (hΓ'K v hv).trans hKV, fun x hx => (hval x (hsubΓ hx)).1,
    fun x hx Δ hΔ => hacc x (hsubΓ hx) Δ hΔ⟩, ?_⟩
  have hnot : ¬ Γ v ⊆ F := fun hF' => by
    have h1 := (hF' hx₀).1
    rw [hx₀a] at h1
    linarith
  obtain ⟨w, hw, hwf⟩ := component_meets_frontier hcpt hcon.isPreconnected hFc hnot (hzF v hv)
  have hwF : w ∈ F := hFc.frontier_subset hwf
  have hwj : w j = a j + d / 3 ∨ w j = b j - d / 3 := by
    by_contra hcon
    rw [not_or] at hcon
    refine hwf.2 (mem_interior_iff_mem_nhds.2 ?_)
    have h1 : ∀ᶠ x : Plane in 𝓝 w, x j ∈ Ioo (a j + d / 3) (b j - d / 3) :=
      (hcj.tendsto w).eventually (Ioo_mem_nhds (lt_of_le_of_ne hwF.1 (Ne.symm hcon.1))
        (lt_of_le_of_ne hwF.2 hcon.2))
    exact h1.mono fun x hx => ⟨hx.1.le, hx.2.le⟩
  have h1 : |z v j - w j| ≤ dist (z v) w := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (z v - w) j
  have h2 : d / 6 ≤ |z v j - w j| := by
    rw [(hz v hv).2, hmid]
    rcases hwj with hwj | hwj <;> rw [hwj]
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  have hzΓ' : z v ∈ Γ' v := mem_connectedComponentIn (hzF v hv)
  exact (hd₀1.le.trans (min_le_right _ _)).trans
    (h2.trans (h1.trans (dist_le_diam_of_mem hcpt'.isBounded hzΓ' hw)))

end PlanarASD
