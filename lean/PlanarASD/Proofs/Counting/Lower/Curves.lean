module

public import PlanarASD.Statements.Counting.Lower
import PlanarASD.Proofs.Counting.Lower.Arcs
import PlanarASD.Proofs.Gauss.Decay.Sobolev
import PlanarASD.Proofs.Gauss.Shift.Duality
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.Convex

/-! # Curves to the two points

Proof of `CurvesToPoints.Stmt`, proof of Proposition 3.2. The paper takes curves for the centre `0`
and moves them by a diffeomorphism. Here curves and a function are built for every centre `z₀`; they
serve all centres near `z₀`, and finitely many of them serve the disk `|z| ≤ 1/9`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal Manifold

namespace PlanarASD

namespace CountLowerCurves

/-- A smooth function with values in `[0,1]`, equal to `1` near a compact set and to `0` near a
disjoint closed set. -/
private theorem exists_separating {K D : Set Plane} (hK : IsCompact K) (hD : IsClosed D)
    (h : Disjoint K D) : ∃ δ : ℝ, 0 < δ ∧ ∃ f : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x ∈ cthickening δ D, f x = 0) ∧ (∀ x ∈ K, f x = 1) ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, hd⟩ := h.exists_cthickenings hK hD
  obtain ⟨f, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (I := 𝓘(ℝ, Plane))
    (n := (⊤ : ℕ∞)) isClosed_cthickening isClosed_cthickening hd.symm
  refine ⟨δ, hδ, f, contMDiff_iff_contDiff.1 f.contMDiff, fun x hx => h0 hx,
    fun x hx => h1 (self_subset_cthickening K hx), h01⟩

private theorem closedBall_subset_square : closedBall (0 : Plane) 1 ⊆ closedSquare 0 2 := by
  intro w hw i
  have h := (PiLp.norm_apply_le w i).trans (mem_closedBall_zero_iff.1 hw)
  rw [Real.norm_eq_abs] at h
  simpa using h

/-- The function and the paths for all centres near `z₀`. -/
private theorem exists_near {γ κ : ℝ} (hγ : 0 < γ) (hκ : κ ∈ Ioo (0 : ℝ) 1) (ζ : ℤˣ → Plane)
    (hζ : ∀ σ, ‖ζ σ‖ = 1) (hne : ζ 1 ≠ ζ (-1)) (z₀ : Plane) (hz₀ : ‖z₀‖ ≤ 1 / 9) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : C(Plane, ℝ), ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧
      (∀ x, ‖x - z₀‖ ≤ 1 / 3 + δ → G x = 0) ∧ ∀ z : Plane, ‖z - z₀‖ < δ → ‖z‖ ≤ 1 / 9 →
      ∀ f : C(Plane, ℝ), (∀ x ∈ annulus z (1 / 9) (4 / 3), |f x| ≤ κ⁻¹ ∧
          ∀ y ∈ annulus z (1 / 9) (4 / 3), |f x - f y| ≤ κ⁻¹ * ‖x - y‖ ^ (γ / 2)) →
        (∀ σ : ℤˣ, κ / 3 < ((σ : ℤ) : ℝ) * f (z + (1 / 3 : ℝ) • ζ σ)) →
        ∀ σ : ℤˣ, JoinedIn (closedSquare 0 2 ∩ {x | κ / 6 ≤ ((σ : ℤ) : ℝ) * (f x + G x)})
          (z + (1 / 3 : ℝ) • ζ σ) (EuclideanSpace.single 0 ((σ : ℤ) : ℝ)) := by
  have hκ0 := hκ.1
  obtain ⟨Γ, hΓc, hΓp, hΓd, hstart, hend, hΓ⟩ := CountLowerArcs.exists_arcs z₀ hz₀ ζ hζ hne
  set s : ℤˣ → Plane := fun σ => z₀ + (1 / 3 : ℝ) • ζ σ with hs
  set σ₀ : ℝ := (κ ^ 2 / 6) ^ (2 / γ) with hσ₀
  have hσ₀0 : 0 < σ₀ := Real.rpow_pos_of_pos (by positivity) _
  have hσ₀γ : σ₀ ^ (γ / 2) = κ ^ 2 / 6 := by
    rw [hσ₀, ← Real.rpow_mul (by positivity), show 2 / γ * (γ / 2) = 1 by field_simp,
      Real.rpow_one]
  have hneg : ∀ σ : ℤˣ, Disjoint (Γ σ) (Γ (-σ)) := by
    intro σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact hΓd
    · rw [neg_neg]
      exact hΓd.symm
  -- the two cutoff functions
  have hsep : ∀ σ : ℤˣ, ∃ δ : ℝ, 0 < δ ∧ ∃ f : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x ∈ cthickening δ (closedBall z₀ (1 / 3) ∪ Γ (-σ)), f x = 0) ∧
      (∀ x ∈ Γ σ \ ball (s σ) (σ₀ / 2), f x = 1) ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    intro σ
    refine exists_separating ((hΓc σ).diff isOpen_ball)
      (isClosed_closedBall.union (hΓc (-σ)).isClosed) (disjoint_left.2 fun x hx h => ?_)
    rcases h with h | h
    · have h1 := (hΓ σ x hx.1).2.2.2 (by rwa [mem_closedBall, dist_eq_norm] at h)
      exact hx.2 (by
        rw [h1]
        exact mem_ball_self (half_pos hσ₀0))
    · exact disjoint_left.1 (hneg σ) hx.1 h
  choose δc hδc χ hχs hχ0 hχ1 hχ01 using hsep
  set δ : ℝ := min (min (δc 1) (δc (-1))) (min (σ₀ / 2) (1 / 9)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (hδc 1) (hδc (-1))) (lt_min (half_pos hσ₀0) (by norm_num))
  have hδσ : ∀ σ : ℤˣ, δ ≤ δc σ := fun σ => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hδσ₀ : δ ≤ σ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ9 : δ ≤ 1 / 9 := (min_le_right _ _).trans (min_le_right _ _)
  set B : ContDiffBump (0 : Plane) := ⟨2, 3, by norm_num, by norm_num⟩ with hB
  set c : ℝ := κ⁻¹ + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) fun x => B x * (c * (χ 1 x - χ (-1) x)) :=
    B.contDiff.mul (contDiff_const.mul ((hχs 1).sub (hχs (-1))))
  set G : C(Plane, ℝ) := ⟨fun x => B x * (c * (χ 1 x - χ (-1) x)), hsmooth.continuous⟩ with hG
  have hGx : ∀ x, G x = B x * (c * (χ 1 x - χ (-1) x)) := fun _ => rfl
  have hthick : ∀ (σ : ℤˣ) (x : Plane), x ∈ cthickening δ (Γ σ) → χ (-σ) x = 0 := by
    intro σ x hx
    refine hχ0 (-σ) x (cthickening_mono (hδσ _) _ (cthickening_subset_of_subset _ ?_ hx))
    rw [neg_neg]
    exact subset_union_right
  -- the sign of `G` near the arcs
  have hsign : ∀ (σ : ℤˣ) (x : Plane), x ∈ cthickening δ (Γ σ) → 0 ≤ ((σ : ℤ) : ℝ) * G x := by
    intro σ x hx
    have h0 := hthick σ x hx
    have h1 := (hχ01 σ x).1
    rw [hGx]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [h0, sub_zero]
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact mul_nonneg B.nonneg (mul_nonneg hc0 h1)
    · rw [neg_neg] at h0
      rw [h0, zero_sub]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg,
        neg_neg]
      exact mul_nonneg B.nonneg (mul_nonneg hc0 h1)
  refine ⟨δ, hδ0, G, hsmooth, B.hasCompactSupport.mul_right, fun x hx => ?_,
    fun z hz hz9 f hf hstartf σ => ?_⟩
  · have hmem : ∀ σ : ℤˣ, χ σ x = 0 := fun σ => by
      refine hχ0 σ x (cthickening_mono (hδσ σ) _ (cthickening_subset_of_subset _
        subset_union_left ?_))
      rw [cthickening_closedBall hδ0.le (by norm_num), mem_closedBall, dist_eq_norm, add_comm]
      exact hx
    rw [hGx, hmem, hmem, sub_self, mul_zero, mul_zero]
  set a : Plane := z + (1 / 3 : ℝ) • ζ σ with ha
  have has : a - s σ = z - z₀ := by
    rw [ha, hs]
    exact add_sub_add_right_eq_sub _ _ _
  have haz : ‖a - z‖ = 1 / 3 := by
    rw [ha, add_sub_cancel_left, norm_smul, hζ, mul_one, Real.norm_of_nonneg (by norm_num)]
  have haA : a ∈ annulus z (1 / 9) (4 / 3) := by
    change 1 / 9 ≤ ‖a - z‖ ∧ ‖a - z‖ ≤ 4 / 3
    rw [haz]
    norm_num
  -- near the starting point `f` keeps its sign
  have hnear : ∀ x ∈ annulus z (1 / 9) (4 / 3), ‖x - a‖ ≤ σ₀ →
      κ / 6 ≤ ((σ : ℤ) : ℝ) * f x := by
    intro x hx hxa
    have h1 := (hf x hx).2 a haA
    have h2 : |f x - f a| ≤ κ / 6 := by
      refine h1.trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxa
        (by positivity)) (by positivity)).trans_eq ?_
      rw [hσ₀γ]
      field_simp
    have h3 : |((σ : ℤ) : ℝ) * (f x - f a)| ≤ κ / 6 := by
      have hu : |((σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      rwa [abs_mul, hu, one_mul]
    have h4 := (abs_le.1 h3).1
    rw [mul_sub] at h4
    have h5 := hstartf σ
    rw [← ha] at h5
    linarith
  set W := closedSquare 0 2 ∩ {x | κ / 6 ≤ ((σ : ℤ) : ℝ) * (f x + G x)} with hW
  have hsn : ‖s σ‖ ≤ 1 := (hΓ σ _ (hstart σ)).1
  have han : ‖a‖ ≤ 1 := by
    have h1 : ‖(1 / 3 : ℝ) • ζ σ‖ = 1 / 3 := by
      rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg (by norm_num)]
    have := norm_add_le z ((1 / 3 : ℝ) • ζ σ)
    rw [h1] at this
    linarith
  -- the segment from `a` to the start of the arc
  have hseg : JoinedIn W a (s σ) := by
    refine (((convex_segment a (s σ)).isPathConnected ⟨a, left_mem_segment _ _ _⟩).joinedIn a
      (left_mem_segment _ _ _) (s σ) (right_mem_segment _ _ _)).mono fun w hw => ?_
    have hwa : ‖w - a‖ ≤ ‖z - z₀‖ := by
      have := norm_sub_le_of_mem_segment hw
      rwa [norm_sub_rev (s σ), has] at this
    have hws : ‖w - s σ‖ ≤ ‖z - z₀‖ := by
      rw [segment_symm] at hw
      have := norm_sub_le_of_mem_segment hw
      rwa [has] at this
    have hwaδ : ‖w - a‖ ≤ δ := hwa.trans hz.le
    have hwA : w ∈ annulus z (1 / 9) (4 / 3) := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub a w z
      have h2 := norm_sub_le_norm_sub_add_norm_sub w a z
      rw [norm_sub_rev a w] at h1
      exact ⟨by linarith, by linarith⟩
    refine ⟨closedBall_subset_square (mem_closedBall_zero_iff.2 ?_), ?_⟩
    · exact mem_closedBall_zero_iff.1 ((convex_closedBall (0 : Plane) 1).segment_subset
        (mem_closedBall_zero_iff.2 han) (mem_closedBall_zero_iff.2 hsn) hw)
    · have h1 := hnear w hwA (hwaδ.trans (hδσ₀.trans (by linarith)))
      have h2 := hsign σ w (mem_cthickening_of_dist_le w (s σ) δ _ (hstart σ) (by
        rw [dist_eq_norm]
        exact hws.trans hz.le))
      change κ / 6 ≤ ((σ : ℤ) : ℝ) * (f w + G w)
      rw [mul_add]
      linarith
  -- the arc
  have harc : JoinedIn W (s σ) (EuclideanSpace.single 0 ((σ : ℤ) : ℝ)) := by
    refine ((hΓp σ).joinedIn _ (hstart σ) _ (hend σ)).mono fun w hw => ?_
    obtain ⟨hw1, hw3, hw10, _⟩ := hΓ σ w hw
    have hwA : w ∈ annulus z (1 / 9) (4 / 3) := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub w z z₀
      have h2 := norm_sub_le_norm_sub_add_norm_sub w z₀ z
      rw [norm_sub_rev z₀ z] at h2
      exact ⟨by linarith [hz.le], by linarith [hz.le]⟩
    refine ⟨closedBall_subset_square (mem_closedBall_zero_iff.2 hw1), ?_⟩
    change κ / 6 ≤ ((σ : ℤ) : ℝ) * (f w + G w)
    rw [mul_add]
    by_cases hws : w ∈ ball (s σ) (σ₀ / 2)
    · have h1 : ‖w - a‖ ≤ σ₀ := by
        have h2 := norm_sub_le_norm_sub_add_norm_sub w (s σ) a
        rw [mem_ball, dist_eq_norm] at hws
        rw [norm_sub_rev (s σ), has] at h2
        linarith [hz.le]
      have h2 := hnear w hwA h1
      have h3 := hsign σ w (self_subset_cthickening _ hw)
      linarith
    have h1 : χ σ w = 1 := hχ1 σ w ⟨hw, hws⟩
    have h2 : χ (-σ) w = 0 := hthick σ w (self_subset_cthickening _ hw)
    have h3 : B w = 1 := B.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      change ‖w‖ ≤ 2
      linarith)
    have h4 : ((σ : ℤ) : ℝ) * G w = c := by
      rw [hGx, h3, one_mul]
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [h1, h2]
        simp
      · rw [neg_neg] at h2
        rw [h1, h2]
        simp
    have h5 : -κ⁻¹ ≤ ((σ : ℤ) : ℝ) * f w := by
      have hu : |((σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      have h6 : |((σ : ℤ) : ℝ) * f w| ≤ κ⁻¹ := by
        rw [abs_mul, hu, one_mul]
        exact (hf w hwA).1
      exact (abs_le.1 h6).1
    rw [h4, hc]
    linarith [hκ.2]
  exact hseg.trans harc

end CountLowerCurves

open CountLowerCurves

/-- The curves to the two points, proof of Proposition 3.2. -/
theorem CurvesToPoints.proof : CurvesToPoints.Stmt := by
  intro γ hγ κ hκ ζ hζ hne
  have h := fun z₀ : closedBall (0 : Plane) (1 / 9) =>
    exists_near hγ.1 hκ ζ hζ hne z₀.1 (mem_closedBall_zero_iff.1 z₀.2)
  choose δ hδ G hGs hGc hG0 hGp using h
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : Plane) (1 / 9)).elim_finite_subcover
    (fun z₀ : closedBall (0 : Plane) (1 / 9) => ball z₀.1 (δ z₀)) (fun _ => isOpen_ball)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hδ _)⟩
  have hfin : ∀ z₀, sobolevSq 2 (G z₀) ≠ ∞ := fun z₀ =>
    Shift.sobolevSq_ne_top le_rfl (hGs z₀) (hGc z₀)
  refine ⟨∑ z₀ ∈ t, (sobolevSq 2 (G z₀)).toNNReal, fun z hz => ?_⟩
  obtain ⟨z₀, hz₀t, hzz⟩ := mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hz))
  rw [mem_ball, dist_eq_norm] at hzz
  refine ⟨G z₀, hGs z₀, hGc z₀, ?_, fun x hx => ?_, fun f hf hstart σ =>
    hGp z₀ z hzz hz f hf hstart σ⟩
  · refine (Decay.homSobolevSq_le_sobolevSq_two hγ.1.le hγ.2.le _).trans ?_
    rw [← ENNReal.coe_toNNReal (hfin z₀), ENNReal.coe_le_coe]
    exact Finset.single_le_sum (f := fun z₀ => (sobolevSq 2 (G z₀)).toNNReal)
      (fun _ _ => zero_le) hz₀t
  · have h1 := norm_sub_le_norm_sub_add_norm_sub x z z₀.1
    exact hG0 z₀ x (by linarith)

end PlanarASD
