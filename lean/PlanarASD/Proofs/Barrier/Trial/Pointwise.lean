module

public import PlanarASD.Proofs.Barrier.Trial.Mollified

/-! `TrialPointwise.Stmt`, (8.5), proof of Proposition 3.3. The constant is `∫ |Dη| + 1`. -/

public section

open MeasureTheory Set
open scoped Gradient

namespace PlanarASD.Trial

theorem norm_sub_meshCentre_lt {r : ℝ} (hr : 0 < r) {k : Fin 2 → ℤ} {x : Plane}
    (hx : x ∈ meshSquare r k) : ‖x - meshCentre r k‖ < r := by
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
  have h : ∀ i, ‖(x - meshCentre r k) i‖ ^ 2 ≤ (r / 2) ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs, PiLp.sub_apply]; exact hx i) 2
  refine (add_le_add (h 0) (h 1)).trans_lt ?_
  nlinarith [mul_pos hr hr]

theorem ball_subset_ball_meshCentre {r : ℝ} (hr : 0 < r) {k : Fin 2 → ℤ} {x : Plane}
    (hx : x ∈ meshSquare r k) : Metric.ball x r ⊆ Metric.ball (meshCentre r k) (2 * r) := by
  refine Metric.ball_subset_ball' ?_
  rw [dist_eq_norm]
  linarith [norm_sub_meshCentre_lt hr hx]

theorem isBounded_image_ball (f : C(Plane, ℝ)) (z : Plane) (ρ : ℝ) :
    Bornology.IsBounded (f '' Metric.ball z ρ) :=
  ((isCompact_closedBall z ρ).image f.continuous).isBounded.subset
    (image_mono Metric.ball_subset_closedBall)

theorem abs_sub_le_osc (f : C(Plane, ℝ)) {z : Plane} {ρ : ℝ} {a b : Plane}
    (ha : a ∈ Metric.ball z ρ) (hb : b ∈ Metric.ball z ρ) :
    |f a - f b| ≤ osc f (Metric.ball z ρ) := by
  rw [← Real.dist_eq]
  exact Metric.dist_le_diam_of_mem (isBounded_image_ball f z ρ) (mem_image_of_mem _ ha)
    (mem_image_of_mem _ hb)

theorem isBounded_image_height (f : C(Plane, ℝ)) (S : Set Plane) :
    Bornology.IsBounded (height f '' S) :=
  (Metric.isBounded_Icc (-(1 / 2) : ℝ) (1 / 2)).subset
    (by rintro _ ⟨x, -, rfl⟩; exact height_mem f x)

theorem abs_height_sub_le_osc (f : C(Plane, ℝ)) {S : Set Plane} {a b : Plane} (ha : a ∈ S)
    (hb : b ∈ S) : |height f a - height f b| ≤ osc (height f) S := by
  rw [← Real.dist_eq]
  exact Metric.dist_le_diam_of_mem (isBounded_image_height f S) (mem_image_of_mem _ ha)
    (mem_image_of_mem _ hb)

variable {η : Plane → ℝ} {r : ℝ}

/-- The first bound of (8.5). -/
theorem norm_gradient_le_osc (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)}
    (hf : f ∈ ringEvent) {k : Fin 2 → ℤ} {x : Plane} (hx : x ∈ meshSquare r k) :
    ‖∇ (trialHeight η r f) x‖ ≤
      r⁻¹ * slope η * osc (height f) (Metric.ball (meshCentre r k) (2 * r)) :=
  norm_gradient_trialHeight_le hη hr hf x (c := height f x) fun _ hy =>
    abs_height_sub_le_osc f (ball_subset_ball_meshCentre hr hx hy)
      (ball_subset_ball_meshCentre hr hx (Metric.mem_ball_self hr))

/-- The second bound of (8.5). -/
theorem abs_trialHeight_sub_stream_le (hη : IsMollifier η) (hr : 0 < r) {f : C(Plane, ℝ)}
    (hf : f ∈ ringEvent) {k : Fin 2 → ℤ} {x : Plane} (hx : x ∈ meshSquare r k)
    (hg : ∇ (trialHeight η r f) x ≠ 0) :
    |trialHeight η r f x - (f x - ringLevel f)| ≤
      2 * osc f (Metric.ball (meshCentre r k) (2 * r)) := by
  have hL := BarrierAsm.isLowHigh_sub hf
  have hsub := ball_subset_ball_meshCentre hr hx
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  obtain ⟨w, hwb, -, hw⟩ := exists_shore_point hη hr hf hg
  -- the oscillation of `P` on the small disk is at most that of `f` on the large one
  have hosc : ∀ a ∈ Metric.ball x r,
      |height f a - height f w| ≤ osc f (Metric.ball (meshCentre r k) (2 * r)) := by
    intro a ha
    obtain ⟨y, hy, hne⟩ := exists_height_ne hη hr hf hg
    refine (abs_height_sub_le_osc f ha hwb).trans
      (((FloodHeightOsc.proof _ hL).2 _ (convex_ball x r).isPreconnected
        ⟨y, hy, x, hxb, hne⟩).trans ?_)
    refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
    rintro _ ⟨c, ⟨hc, -⟩, rfl⟩ _ ⟨d, ⟨hd, -⟩, rfl⟩
    rw [Real.dist_eq, sub_sub_sub_cancel_right]
    exact abs_sub_le_osc f (hsub hc) (hsub hd)
  have h1 := abs_trialHeight_sub_le hη hr hf x hosc
  have h2 := abs_sub_le_osc f (hsub hwb) (hsub hxb)
  have h3 := abs_sub_le (trialHeight η r f x) (height f w) (f x - ringLevel f)
  rw [hw, sub_sub_sub_cancel_right] at h3
  rw [hw] at h1
  linarith

end PlanarASD.Trial

namespace PlanarASD

open PlanarASD.Trial

/-- The two bounds (8.5) on a mesh square: `|∇P_r|`, and `|P_r - (f - m)|` where `∇P_r ≠ 0`. -/
theorem TrialPointwise.proof : TrialPointwise.Stmt := by
  intro η hη
  have hs := slope_nonneg η
  refine ⟨slope η + 1, by linarith, fun r hr _ f hf k x hx => ⟨?_, fun hg => ?_⟩⟩
  · refine (norm_gradient_le_osc hη hr hf hx).trans ?_
    rw [mul_comm (slope η + 1)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr.le)) Metric.diam_nonneg
  · exact abs_trialHeight_sub_stream_le hη hr hf hx hg

end PlanarASD
