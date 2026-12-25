module

public import PlanarASD.Statements.Section3.Contours
import PlanarASD.Proofs.Topology.ContourDistance
import Mathlib.Analysis.Convex.PathConnected

/-!
# A carried function is continuous and constant on level sets

Proof of `CarriedConstant.Stmt` (step `u.carried`, §3.1). The distance `d_ψ(x,y)` is at most the
oscillation of the stream on the segment from `x` to `y`, and it vanishes if `x` and `y` lie in a
connected set on which the stream is constant.
-/

public section

open Set Filter Topology Metric

namespace PlanarASD

/-- Step `u.carried`, §3.1: a carried function is continuous, and constant on connected sets on
which the stream is constant. -/
theorem CarriedConstant.proof : CarriedConstant.Stmt := by
  intro f a b U hab ⟨η, C, hη, hbound⟩
  have hle : ∀ i, a i ≤ b i := fun i => (hab i).le
  have hfc : ContinuousOn f (closedRect a b) := f.continuous.continuousOn
  have hD := (ContourDistance.proof a b f hle hfc).2.1
  set C' := max C 1 with hC'
  have hC0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hd0 : ∀ x ∈ closedRect a b, ∀ y ∈ closedRect a b,
      0 ≤ contourDist f (closedRect a b) x y := fun x hx y hy =>
    (abs_nonneg _).trans (hD x hx y hy).2.1
  have hbound' : ∀ x ∈ closedRect a b, ∀ y ∈ closedRect a b,
      |U x - U y| ≤ C' * contourDist f (closedRect a b) x y ^ η := fun x hx y hy =>
    (hbound x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hd0 x hx y hy) _))
  have hcv : Convex ℝ (closedRect a b) := by
    intro x hx y hy s t hs ht hst i
    have e : (s • x + t • y) i = s * x i + t * y i := by simp
    rw [e]
    have ea : a i = s * a i + t * a i := by rw [← add_mul, hst, one_mul]
    have eb : b i = s * b i + t * b i := by rw [← add_mul, hst, one_mul]
    exact ⟨ea.le.trans (add_le_add (mul_le_mul_of_nonneg_left (hx i).1 hs)
        (mul_le_mul_of_nonneg_left (hy i).1 ht)),
      (add_le_add (mul_le_mul_of_nonneg_left (hx i).2 hs)
        (mul_le_mul_of_nonneg_left (hy i).2 ht)).trans eb.ge⟩
  refine ⟨fun x hx => ?_, fun E hE hEc hfE x hx y hy => ?_⟩
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set c : ℝ := (ε / (2 * C')) ^ η⁻¹ with hc
    have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
    have hcη : c ^ η = ε / (2 * C') := by
      rw [hc, Real.rpow_inv_rpow (div_pos hε (by positivity)).le hη.ne']
    obtain ⟨δ, hδ, hf⟩ := Metric.continuousAt_iff.1 (f.continuous.continuousAt (x := x)) (c / 2)
      (by linarith)
    refine ⟨δ, hδ, fun y hy hxy => ?_⟩
    have hseg : segment ℝ x y ⊆ closedRect a b := hcv.segment_subset hx hy
    have hsegc : IsCompact (segment ℝ x y) := by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hclose : ∀ z ∈ segment ℝ x y, dist (f z) (f x) < c / 2 := by
      intro z hz
      refine hf (lt_of_le_of_lt ?_ hxy)
      have h1 : z ∈ closedBall x (dist y x) :=
        (convex_closedBall x (dist y x)).segment_subset (mem_closedBall_self dist_nonneg)
          (mem_closedBall.2 le_rfl) hz
      exact mem_closedBall.1 h1
    have hosc : osc f (segment ℝ x y) ≤ c := by
      refine diam_le_of_forall_dist_le hc0.le ?_
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
      have h1 := hclose z hz
      have h2 := hclose w hw
      rw [dist_comm] at h2
      linarith [dist_triangle (f z) (f x) (f w)]
    have hcd := ((hD x hx y hy).2.2.1 _ hseg hsegc
      (convex_segment x y |>.isConnected ⟨x, left_mem_segment ℝ x y⟩) (left_mem_segment ℝ x y)
      (right_mem_segment ℝ x y)).trans hosc
    have h1 := (hbound' x hx y hy).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hd0 x hx y hy) hcd hη.le) hC0.le)
    have e : C' * (ε / (2 * C')) = ε / 2 := by field_simp
    rw [hcη, e] at h1
    rw [dist_comm, Real.dist_eq]
    linarith
  · have h0 : contourDist f (closedRect a b) x y = 0 :=
      (hD x (hE hx) y (hE hy)).2.2.2.1 E hE hEc hx hy fun z hz => hfE z hz x hx
    have h1 := hbound' x (hE hx) y (hE hy)
    rw [h0, Real.zero_rpow hη.ne', mul_zero] at h1
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

end PlanarASD
