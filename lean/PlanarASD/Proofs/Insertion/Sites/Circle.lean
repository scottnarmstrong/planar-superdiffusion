module

public import PlanarASD.Statements.Insertion.Typical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # The finite set `𝒵` (§10.4)

Proof of `CircleNet.Stmt`. The points of the circle of radius `2` with the angles `2πk/n`,
`-n ≤ k ≤ n`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Sites

/-- The point of the circle of radius `2` with the angle `θ`. -/
private noncomputable def circlePoint (θ : ℝ) : Plane :=
  WithLp.toLp 2 ![2 * Real.cos θ, 2 * Real.sin θ]

private theorem continuous_circlePoint : Continuous circlePoint := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.mul Real.continuous_cos
  · exact continuous_const.mul Real.continuous_sin

private theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 2 := by
  rw [EuclideanSpace.norm_eq]
  simp only [circlePoint, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  rw [show (2 * Real.cos θ) ^ 2 + (2 * Real.sin θ) ^ 2 = 2 ^ 2 by
    linear_combination 4 * Real.cos_sq_add_sin_sq θ]
  exact Real.sqrt_sq (by norm_num)

private theorem dist_circlePoint_le (a b : ℝ) :
    dist (circlePoint a) (circlePoint b) ≤ 4 * |a - b| := by
  have hc : |Real.cos a - Real.cos b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
  have hs : |Real.sin a - Real.sin b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b
  rw [EuclideanSpace.dist_eq]
  simp only [circlePoint, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := sq_le_sq' (abs_le.1 hc).1 (abs_le.1 hc).2
  have h2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  nlinarith [sq_abs (a - b)]

private theorem exists_angle (q : Plane) (hq : ‖q‖ = 2) :
    ∃ θ ∈ Ioc (-Real.pi) Real.pi, circlePoint θ = q := by
  set z : ℂ := ⟨q 0, q 1⟩ with hz
  have hn : ‖z‖ = 2 := by
    rw [← hq, EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [hz, Fin.sum_univ_two, Real.norm_eq_abs, sq, abs_mul_abs_self]
  refine ⟨z.arg, Complex.arg_mem_Ioc z, ?_⟩
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  rw [hn] at h1 h2
  ext i
  fin_cases i
  · exact h1
  · exact h2

end PlanarASD.Sites

namespace PlanarASD

open Sites in
/-- The finite set `𝒵`, §10.4. -/
theorem CircleNet.proof : CircleNet.Stmt := by
  intro ρ₀ hρ
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * Real.pi / ρ₀)
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos (by positivity) hρ) hn
  set s : ℝ := Real.pi / n with hs
  have hs0 : 0 < s := div_pos Real.pi_pos hn0
  have hsρ : 4 * s ≤ ρ₀ := by
    rw [div_lt_iff₀ hρ] at hn
    rw [hs, ← mul_div_assoc, div_le_iff₀ hn0]
    linarith
  classical
  refine ⟨(Finset.Icc (-(n : ℤ)) n).image fun k : ℤ => circlePoint (k * s), ?_, ?_⟩
  · intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    exact norm_circlePoint _
  · intro q hq
    obtain ⟨θ, hθ, rfl⟩ := exists_angle q hq
    set k : ℤ := ⌊θ / s⌋ with hk
    have hk1 : (k : ℝ) * s ≤ θ := by
      rw [← le_div_iff₀ hs0]; exact Int.floor_le _
    have hk2 : θ < (k + 1) * s := by
      rw [← div_lt_iff₀ hs0]; exact Int.lt_floor_add_one _
    have hπ : Real.pi = n * s := by rw [hs]; field_simp
    have hkI : k ∈ Finset.Icc (-(n : ℤ)) n := by
      rw [Finset.mem_Icc]
      constructor
      · rw [hk, Int.le_floor, le_div_iff₀ hs0]
        push_cast
        linarith [hθ.1]
      · rw [hk]
        refine Int.floor_le_iff.2 ?_
        rw [div_lt_iff₀ hs0]
        push_cast
        nlinarith [hθ.2]
    refine ⟨_, Finset.mem_image_of_mem _ hkI, ?_⟩
    have hp : IsPathConnected (circlePoint '' Icc (k * s) θ) :=
      ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 hk1)).image continuous_circlePoint
    refine (hp.joinedIn _ (mem_image_of_mem _ (right_mem_Icc.2 hk1)) _
      (mem_image_of_mem _ (left_mem_Icc.2 hk1))).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.2 (norm_circlePoint _), ?_⟩
    rw [Metric.mem_closedBall]
    refine (dist_circlePoint_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith [ht.1])]
    have := ht.2
    nlinarith

end PlanarASD
