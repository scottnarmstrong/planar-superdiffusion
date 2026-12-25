module

public import PlanarASD.Defs.Segments
public import PlanarASD.Proofs.Topology.CutOffs
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The boundary of a square described by the angle seen from the centre, its division into equal
segments, and the homeomorphism of the plane which takes the square to the unit disk without
changing angles. Used for Lemma 9.4 and the groups of curves (§9.3, proof of Proposition 9.2). -/

@[expose] public section

open Set Topology Metric Real

namespace PlanarASD.CurveLines

/-- The larger of the two coordinates of `w - z`. -/
noncomputable def supDist (z w : Plane) : ℝ := max |w 0 - z 0| |w 1 - z 1|

variable {z : Plane} {l : ℝ}

lemma mem_closedSquare_iff {w : Plane} : w ∈ closedSquare z l ↔ supDist z w ≤ l / 2 := by
  simp only [closedSquare, mem_ofPred_eq, Fin.forall_fin_two, supDist, max_le_iff]

lemma mem_openSquare_iff {w : Plane} : w ∈ openSquare z l ↔ supDist z w < l / 2 := by
  simp only [openSquare, mem_ofPred_eq, Fin.forall_fin_two, supDist, max_lt_iff]

lemma continuous_supDist (z : Plane) : Continuous (supDist z) := by
  unfold supDist
  fun_prop

lemma isClosed_closedSquare (z : Plane) (l : ℝ) : IsClosed (closedSquare z l) := by
  have e : closedSquare z l = {w | supDist z w ≤ l / 2} := by
    ext w
    exact mem_closedSquare_iff
  rw [e]
  exact isClosed_le (continuous_supDist z) continuous_const

lemma isOpen_openSquare (z : Plane) (l : ℝ) : IsOpen (openSquare z l) := by
  have e : openSquare z l = {w | supDist z w < l / 2} := by
    ext w
    exact mem_openSquare_iff
  rw [e]
  exact isOpen_lt (continuous_supDist z) continuous_const

lemma interior_closedSquare (z : Plane) (l : ℝ) : interior (closedSquare z l) = openSquare z l := by
  refine Subset.antisymm (fun w hw => ?_)
      (interior_maximal (fun w hw => ?_) (isOpen_openSquare z l))
  swap
  · exact mem_closedSquare_iff.2 (mem_openSquare_iff.1 hw).le
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
  refine fun i => lt_of_not_ge fun hi => ?_
  set σ : ℝ := if 0 ≤ w i - z i then 1 else -1 with hσ
  set v : Plane := w + EuclideanSpace.single i (σ * (ε / 2)) with hv
  have hσ1 : |σ| = 1 := by
    rw [hσ]
    split <;> simp
  have hvw : v ∈ ball w ε := by
    rw [Metric.mem_ball, dist_eq_norm, hv, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_eq_abs, abs_mul, hσ1, one_mul, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h2 := interior_subset (h hvw) i
  have e : v i - z i = (w i - z i) + σ * (ε / 2) := by
    simp [hv]
    ring
  have e2 : |v i - z i| = |w i - z i| + ε / 2 := by
    rw [e, hσ]
    split
    · rename_i h0
      rw [one_mul, abs_of_nonneg h0, abs_of_nonneg (add_nonneg h0 (half_pos hε).le)]
    · rename_i h0
      rw [not_le] at h0
      rw [abs_of_neg h0, abs_of_neg (by linarith)]
      ring
  rw [e2] at h2
  linarith

lemma mem_frontier_closedSquare_iff {w : Plane} :
    w ∈ frontier (closedSquare z l) ↔ supDist z w = l / 2 := by
  rw [(isClosed_closedSquare z l).frontier_eq, interior_closedSquare, mem_sdiff,
    mem_closedSquare_iff, mem_openSquare_iff, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### The boundary point with a given angle -/

/-- The larger of `|cos α|` and `|sin α|`. -/
noncomputable def supCos (α : ℝ) : ℝ := max |cos α| |sin α|

lemma supCos_pos (α : ℝ) : 0 < supCos α := by
  refine lt_of_le_of_ne ((abs_nonneg _).trans (le_max_left _ _)) fun h => ?_
  have h1 : |cos α| ≤ 0 := h ▸ le_max_left _ _
  have h2 : |sin α| ≤ 0 := h ▸ le_max_right _ _
  have := sin_sq_add_cos_sq α
  rw [abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2] at this
  norm_num at this

/-- The point of the boundary of the square which is seen from the centre under the angle `α`. -/
noncomputable def bd (z : Plane) (l α : ℝ) : Plane := z + (l / 2 / supCos α) • circlePoint α

lemma bd_apply_zero (z : Plane) (l α : ℝ) : bd z l α 0 = z 0 + l / 2 / supCos α * cos α := by
  simp [bd, circlePoint]

lemma bd_apply_one (z : Plane) (l α : ℝ) : bd z l α 1 = z 1 + l / 2 / supCos α * sin α := by
  simp [bd, circlePoint]

lemma supDist_add_smul (z : Plane) {r : ℝ} (hr : 0 ≤ r) (α : ℝ) :
    supDist z (z + r • circlePoint α) = r * supCos α := by
  have h0 : (z + r • circlePoint α) 0 - z 0 = r * cos α := by simp [circlePoint]
  have h1 : (z + r • circlePoint α) 1 - z 1 = r * sin α := by simp [circlePoint]
  rw [supDist, supCos, h0, h1, abs_mul, abs_mul, abs_of_nonneg hr, mul_max_of_nonneg _ _ hr]

lemma bd_mem_frontier (hl : 0 < l) (α : ℝ) : bd z l α ∈ frontier (closedSquare z l) := by
  have h := supCos_pos α
  rw [mem_frontier_closedSquare_iff, bd,
    supDist_add_smul z (div_nonneg (half_pos hl).le h.le), div_mul_cancel₀ _ h.ne']

/-- Every point of the boundary is one of these. -/
lemma exists_bd_eq {w : Plane} (hw : w ∈ frontier (closedSquare z l)) :
    ∃ α, w = bd z l α := by
  set c : ℂ := ⟨w 0 - z 0, w 1 - z 1⟩ with hc
  refine ⟨c.arg, ?_⟩
  have e : w = z + ‖c‖ • circlePoint c.arg := by
    ext i
    fin_cases i
    · have := Complex.norm_mul_cos_arg c
      simp only [hc] at this
      simp [circlePoint, hc, this]
    · have := Complex.norm_mul_sin_arg c
      simp only [hc] at this
      simp [circlePoint, hc, this]
  have h2 : ‖c‖ * supCos c.arg = l / 2 := by
    rw [← supDist_add_smul z (norm_nonneg c), ← e]
    exact mem_frontier_closedSquare_iff.1 hw
  have h3 : ‖c‖ = l / 2 / supCos c.arg := by
    rw [eq_div_iff (supCos_pos _).ne', h2]
  rw [bd, ← h3]
  exact e

/-- The angle of a boundary point is determined up to multiples of `2π`. -/
lemma bd_eq_bd (hl : 0 < l) {α α' : ℝ} (h : bd z l α = bd z l α') :
    ∃ k : ℤ, α - α' = 2 * π * k := by
  have p : ∀ α, 0 < l / 2 / supCos α := fun α => div_pos (half_pos hl) (supCos_pos α)
  have h1 : (l / 2 / supCos α) • circlePoint α = (l / 2 / supCos α') • circlePoint α' :=
    add_left_cancel h
  have h2 : l / 2 / supCos α = l / 2 / supCos α' := by
    have := congrArg norm h1
    rwa [norm_smul, norm_smul, norm_circlePoint, norm_circlePoint, mul_one, mul_one,
      Real.norm_of_nonneg (p α).le, Real.norm_of_nonneg (p α').le] at this
  rw [h2] at h1
  have h3 := smul_right_injective Plane (p α').ne' h1
  have hc : cos α = cos α' := by simpa [circlePoint] using congrArg (fun v : Plane => v 0) h3
  have hs : sin α = sin α' := by simpa [circlePoint] using congrArg (fun v : Plane => v 1) h3
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)

/-- Two angles in one period give different points. -/
lemma bd_injOn (hl : 0 < l) (θ : ℝ) : InjOn (bd z l) (Ico θ (θ + 2 * π)) := by
  intro α hα α' hα' h
  obtain ⟨k, hk⟩ := bd_eq_bd hl h
  have h1 : (-1 : ℝ) < k := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) two_pi_pos.le
    linarith [hα.1, hα'.2]
  have h2 : (k : ℝ) < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) two_pi_pos.le
    linarith [hα.2, hα'.1]
  have h3 : k = 0 := by
    have a : (-1 : ℤ) < k := by exact_mod_cast h1
    have b : k < 1 := by exact_mod_cast h2
    omega
  rw [h3] at hk
  simp at hk
  linarith

/-! ### The division angles -/

/-- The angles of the points which divide each side into `N` equal segments. -/
noncomputable def divAngle (N : ℕ) (m : ℤ) : ℝ :=
  ((m / (N : ℤ) : ℤ) : ℝ) * (π / 2) + arctan (-1 + 2 * ((m % (N : ℤ) : ℤ) : ℝ) / N)

variable {N : ℕ}

lemma divAngle_succ (hN : 0 < N) (m : ℤ) : divAngle N (m + 1) =
    ((m / (N : ℤ) : ℤ) : ℝ) * (π / 2) +
      arctan (-1 + 2 * (((m % (N : ℤ) : ℤ) : ℝ) + 1) / N) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hNr : (N : ℝ) ≠ 0 := by positivity
  set q := m / (N : ℤ) with hq
  set k := m % (N : ℤ) with hk
  have hm : m = k + q * N := by
    rw [hk, hq, mul_comm]
    exact (Int.emod_add_mul_ediv m N).symm
  have k0 : 0 ≤ k := Int.emod_nonneg _ hN'.ne'
  have k1 : k < N := Int.emod_lt_of_pos _ hN'
  rcases (show k + 1 < N ∨ k + 1 = (N : ℤ) by omega) with h | h
  · have e : m + 1 = (k + 1) + q * N := by omega
    have d : (m + 1) / (N : ℤ) = q := by
      rw [e, Int.add_mul_ediv_right _ _ hN'.ne', Int.ediv_eq_zero_of_lt (by omega) h, zero_add]
    have r : (m + 1) % (N : ℤ) = k + 1 := by
      rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) h]
    rw [divAngle, d, r]
    push_cast
    ring
  · have e : m + 1 = 0 + (q + 1) * N := by
      rw [add_one_mul]
      omega
    have d : (m + 1) / (N : ℤ) = q + 1 := by
      rw [e, Int.add_mul_ediv_right _ _ hN'.ne', Int.zero_ediv, zero_add]
    have r : (m + 1) % (N : ℤ) = 0 := by
      rw [e, Int.add_mul_emod_self_right, Int.zero_emod]
    have hk' : (k : ℝ) + 1 = N := by exact_mod_cast h
    have e1 : (-1 : ℝ) + 2 * ((k : ℝ) + 1) / N = 1 := by
      rw [hk', mul_div_assoc, div_self hNr]
      ring
    rw [divAngle, d, r, e1, arctan_one]
    push_cast
    rw [mul_zero, zero_div, add_zero, arctan_neg, arctan_one]
    ring

lemma divAngle_add_mul (hN : 0 < N) (m t : ℤ) :
    divAngle N (m + t * N) = divAngle N m + t * (π / 2) := by
  have hN' : (N : ℤ) ≠ 0 := by positivity
  rw [divAngle, divAngle, Int.add_mul_ediv_right _ _ hN', Int.add_mul_emod_self_right]
  push_cast
  ring

/-- Every angle lies between two consecutive division angles. -/
lemma exists_divAngle (hN : 0 < N) (α : ℝ) :
    ∃ m : ℤ, divAngle N m ≤ α ∧ α < divAngle N (m + 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  set q : ℤ := ⌊(α + π / 4) / (π / 2)⌋ with hq
  set β := α - q * (π / 2) with hβ
  have hp : 0 < π / 2 := by positivity
  have b1 : -(π / 4) ≤ β := by
    have := (le_div_iff₀ hp).1 (Int.floor_le ((α + π / 4) / (π / 2)))
    rw [← hq] at this
    linarith
  have b2 : β < π / 4 := by
    have := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one ((α + π / 4) / (π / 2)))
    rw [← hq] at this
    linarith
  have c1 : -(π / 2) < β := by linarith [pi_pos]
  have c2 : β < π / 2 := by linarith [pi_pos]
  have t1 : -1 ≤ tan β := by
    have := (strictMonoOn_tan.le_iff_le (a := -(π / 4)) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨c1, c2⟩).2 b1
    rwa [tan_neg, tan_pi_div_four] at this
  have t2 : tan β < 1 := by
    have := strictMonoOn_tan (a := β) ⟨c1, c2⟩ (b := π / 4)
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ b2
    rwa [tan_pi_div_four] at this
  set k : ℤ := ⌊(tan β + 1) * N / 2⌋ with hk
  have k0 : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg (mul_nonneg (by linarith) hNr.le) two_pos.le)
  have k1 : k < N := by
    rw [hk, Int.floor_lt]
    push_cast
    rw [div_lt_iff₀ two_pos]
    nlinarith [mul_lt_mul_of_pos_right (show tan β + 1 < 2 by linarith) hNr]
  have d : (k + q * N) / (N : ℤ) = q := by
    rw [Int.add_mul_ediv_right _ _ hN'.ne', Int.ediv_eq_zero_of_lt k0 k1, zero_add]
  have r : (k + q * N) % (N : ℤ) = k := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt k0 k1]
  have hα : α = q * (π / 2) + arctan (tan β) := by
    rw [arctan_tan c1 c2, hβ]
    ring
  have f1 := Int.floor_le ((tan β + 1) * N / 2)
  have f2 := Int.lt_floor_add_one ((tan β + 1) * N / 2)
  rw [← hk] at f1 f2
  refine ⟨k + q * N, ?_, ?_⟩
  · rw [divAngle, d, r]
    conv_rhs => rw [hα]
    refine add_le_add_right (arctan_strictMono.monotone ?_) _
    have : 2 * (k : ℝ) / N ≤ tan β + 1 := by
      rw [div_le_iff₀ hNr]
      linarith
    linarith
  · rw [divAngle_succ hN, d, r]
    conv_lhs => rw [hα]
    refine add_lt_add_right (arctan_strictMono ?_) _
    have : tan β + 1 < 2 * ((k : ℝ) + 1) / N := by
      rw [lt_div_iff₀ hNr]
      linarith
    linarith

/-! ### The segments between two division points -/

lemma image_affine_tan {a c β₁ β₂ : ℝ} (ha : a ≠ 0) (h1 : -(π / 2) < β₁) (h : β₁ ≤ β₂)
    (h2 : β₂ < π / 2) :
    (fun β => c + a * tan β) '' Icc β₁ β₂ =
        uIcc (c + a * tan β₁) (c + a * tan β₂) ∧
      (fun β => c + a * tan β) '' Ioo β₁ β₂ =
        Ioo (min (c + a * tan β₁) (c + a * tan β₂)) (max (c + a * tan β₁) (c + a * tan β₂)) := by
  have hsub : Icc β₁ β₂ ⊆ Ioo (-(π / 2)) (π / 2) := fun x hx =>
    ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩
  have hm : StrictMonoOn tan (Icc β₁ β₂) := strictMonoOn_tan.mono hsub
  have hc : ContinuousOn tan (Icc β₁ β₂) := continuousOn_tan_Ioo.mono hsub
  have htan : tan '' Icc β₁ β₂ = Icc (tan β₁) (tan β₂) :=
    hc.image_Icc_of_monotoneOn h hm.monotoneOn
  have hle : tan β₁ ≤ tan β₂ :=
    hm.monotoneOn (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  set f := fun β => c + a * tan β with hf
  have hI : f '' Icc β₁ β₂ = uIcc (f β₁) (f β₂) := by
    have e : f '' Icc β₁ β₂ = (fun x => c + x) '' ((fun x => a * x) '' (tan '' Icc β₁ β₂)) := by
      rw [image_image, image_image]
    rw [e, htan, ← uIcc_of_le hle, image_const_mul_uIcc, image_const_add_uIcc]
  refine ⟨hI, ?_⟩
  have hinj : InjOn f (Icc β₁ β₂) := by
    intro x hx y hy hxy
    exact hm.injOn hx hy (mul_left_cancel₀ ha (add_left_cancel hxy))
  have e : Ioo β₁ β₂ = Icc β₁ β₂ \ {β₁, β₂} := (Icc_sdiff_both).symm
  rw [e, hinj.image_sdiff_subset (insert_subset (left_mem_Icc.2 h)
    (singleton_subset_iff.2 (right_mem_Icc.2 h))), hI, image_pair]
  have key : ∀ x y : ℝ, uIcc x y \ {x, y} = Ioo (min x y) (max x y) := by
    intro x y
    rcases le_total x y with hxy | hxy
    · rw [uIcc_of_le hxy, min_eq_left hxy, max_eq_right hxy, Icc_sdiff_both]
    · rw [uIcc_of_ge hxy, min_eq_right hxy, max_eq_left hxy, pair_comm, Icc_sdiff_both]
  exact key _ _

/-- The boundary points with angles near `q π / 2`. -/
lemma bd_eq_of_abs_le {β : ℝ} (hβ : |β| ≤ π / 4) (q : ℤ) :
    (q % 4 = 0 → bd z l (β + q * (π / 2)) = !₂[z 0 + l / 2, z 1 + l / 2 * tan β]) ∧
    (q % 4 = 1 → bd z l (β + q * (π / 2)) = !₂[z 0 + -(l / 2) * tan β, z 1 + l / 2]) ∧
    (q % 4 = 2 → bd z l (β + q * (π / 2)) = !₂[z 0 - l / 2, z 1 + -(l / 2) * tan β]) ∧
    (q % 4 = 3 → bd z l (β + q * (π / 2)) = !₂[z 0 + l / 2 * tan β, z 1 - l / 2]) := by
  have hb := abs_le.1 hβ
  have c0 : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], by linarith [hb.2, pi_pos]⟩
  have sc : |sin β| ≤ cos β := by
    refine abs_le_of_sq_le_sq ?_ c0.le
    have h2 : 0 ≤ cos (2 * β) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rw [cos_two_mul] at h2
    nlinarith [sin_sq_add_cos_sq β]
  have m1 : max (cos β) |sin β| = cos β := max_eq_left sc
  have m2 : max |sin β| (cos β) = cos β := max_eq_right sc
  have ht : tan β = sin β / cos β := tan_eq_sin_div_cos β
  have red : ∀ r : ℤ, q % 4 = r →
      cos (β + q * (π / 2)) = cos (β + r * (π / 2)) ∧
        sin (β + q * (π / 2)) = sin (β + r * (π / 2)) := by
    intro r hr
    have e : β + q * (π / 2) = (β + r * (π / 2)) + (q / 4 : ℤ) * (2 * π) := by
      have : (q : ℝ) = r + 4 * (q / 4 : ℤ) := by
        rw [← hr]
        exact_mod_cast (Int.emod_add_mul_ediv q 4).symm
      rw [this]
      ring
    rw [e]
    exact ⟨cos_add_int_mul_two_pi _ _, sin_add_int_mul_two_pi _ _⟩
  have fin : ∀ (α x y : ℝ), supCos α = cos β → x = l / 2 / cos β * cos α + z 0 →
      y = l / 2 / cos β * sin α + z 1 → bd z l α = !₂[x, y] := by
    intro α x y hs hx hy
    ext i
    fin_cases i
    · change bd z l α 0 = x
      rw [bd_apply_zero, hs, hx, add_comm]
    · change bd z l α 1 = y
      rw [bd_apply_one, hs, hy, add_comm]
  have c' : cos β ≠ 0 := c0.ne'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨hc, hs⟩ := red 0 h
    simp only [Int.cast_zero, zero_mul, add_zero] at hc hs
    refine fin _ _ _ ?_ ?_ ?_
    · rw [supCos, hc, hs, abs_of_pos c0, m1]
    · rw [hc]
      field_simp
      ring
    · rw [hs, ht]
      field_simp
      ring
  · obtain ⟨hc, hs⟩ := red 1 h
    simp only [Int.cast_one, one_mul, cos_add_pi_div_two, sin_add_pi_div_two] at hc hs
    refine fin _ _ _ ?_ ?_ ?_
    · rw [supCos, hc, hs, abs_neg, abs_of_pos c0, m2]
    · rw [hc, ht]
      field_simp
      ring
    · rw [hs]
      field_simp
      ring
  · obtain ⟨hc, hs⟩ := red 2 h
    have e : β + ((2 : ℤ) : ℝ) * (π / 2) = β + π := by
      push_cast
      ring
    rw [e, cos_add_pi] at hc
    rw [e, sin_add_pi] at hs
    refine fin _ _ _ ?_ ?_ ?_
    · rw [supCos, hc, hs, abs_neg, abs_neg, abs_of_pos c0, m1]
    · rw [hc]
      field_simp
      ring
    · rw [hs, ht]
      field_simp
      ring
  · obtain ⟨hc, hs⟩ := red 3 h
    have e : β + ((3 : ℤ) : ℝ) * (π / 2) = (β + π / 2) + π := by
      push_cast
      ring
    rw [e, cos_add_pi, cos_add_pi_div_two, neg_neg] at hc
    rw [e, sin_add_pi, sin_add_pi_div_two] at hs
    refine fin _ _ _ ?_ ?_ ?_
    · rw [supCos, hc, hs, abs_neg, abs_of_pos c0, m2]
    · rw [hc, ht]
      field_simp
      ring
    · rw [hs]
      field_simp
      ring

/-- The boundary points with angles between two consecutive division angles are a segment. -/
lemma exists_segment (hl : 0 < l) (hN : 0 < N) {m : ℤ} {A B : ℝ} (hA : divAngle N m ≤ A)
    (hAB : A ≤ B) (hB : B ≤ divAngle N (m + 1)) :
    ∃ I : AxisSegment, I.lo ≤ I.hi ∧ I.hi - I.lo ≤ l / N ∧ I.carrier = bd z l '' Icc A B ∧
      I.inner = bd z l '' Ioo A B := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  set q := m / (N : ℤ) with hq
  set k := m % (N : ℤ) with hk
  have k0 : (0 : ℝ) ≤ k := by exact_mod_cast Int.emod_nonneg _ hN'.ne'
  have k1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast Int.emod_lt_of_pos m hN'
  set t₁ : ℝ := -1 + 2 * (k : ℝ) / N with ht₁
  set t₂ : ℝ := -1 + 2 * ((k : ℝ) + 1) / N with ht₂
  have u1 : -1 ≤ t₁ := by
    have : 0 ≤ 2 * (k : ℝ) / N := div_nonneg (by linarith) hNr.le
    linarith
  have u2 : t₂ ≤ 1 := by
    have : 2 * ((k : ℝ) + 1) / N ≤ 2 := by
      rw [div_le_iff₀ hNr]
      linarith
    linarith
  have ut : t₂ - t₁ = 2 / N := by
    rw [ht₁, ht₂]
    ring
  set β₁ := A - q * (π / 2) with hβ₁
  set β₂ := B - q * (π / 2) with hβ₂
  have a1 : arctan t₁ ≤ β₁ := by
    have : divAngle N m = q * (π / 2) + arctan t₁ := rfl
    rw [this] at hA
    linarith
  have a2 : β₂ ≤ arctan t₂ := by
    have : divAngle N (m + 1) = q * (π / 2) + arctan t₂ := divAngle_succ hN m
    rw [this] at hB
    linarith
  have a12 : β₁ ≤ β₂ := by linarith
  have q1 : -(π / 4) ≤ arctan t₁ := by
    have := arctan_strictMono.monotone u1
    rwa [arctan_neg, arctan_one] at this
  have q2 : arctan t₂ ≤ π / 4 := (arctan_strictMono.monotone u2).trans_eq arctan_one
  have r1 : -(π / 2) < β₁ := by linarith [pi_pos]
  have r2 : β₂ < π / 2 := by linarith [pi_pos]
  have tan1 : t₁ ≤ tan β₁ := by
    have h := (strictMonoOn_tan.le_iff_le (a := arctan t₁) (b := β₁)
      ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩ ⟨r1, a12.trans_lt r2⟩).2 a1
    rwa [tan_arctan] at h
  have tan2 : tan β₂ ≤ t₂ := by
    have h := (strictMonoOn_tan.le_iff_le (a := β₂) (b := arctan t₂) ⟨r1.trans_le a12, r2⟩
      ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩).2 a2
    rwa [tan_arctan] at h
  have tan12 : tan β₁ ≤ tan β₂ :=
    strictMonoOn_tan.monotoneOn ⟨r1, a12.trans_lt r2⟩ ⟨r1.trans_le a12, r2⟩ a12
  -- the construction, for a coordinate `c + a tan β`
  have build : ∀ (ax : Fin 2) (level a c : ℝ), a ≠ 0 → |a| = l / 2 →
      (∀ β : ℝ, |β| ≤ π / 4 → bd z l (β + q * (π / 2)) =
        (AxisSegment.mk ax level 0 0).point (c + a * tan β)) →
      ∃ I : AxisSegment, I.lo ≤ I.hi ∧ I.hi - I.lo ≤ l / N ∧ I.carrier = bd z l '' Icc A B ∧
        I.inner = bd z l '' Ioo A B := by
    intro ax level a c ha habs hpt
    set f := fun β => c + a * tan β with hf
    obtain ⟨hI, hO⟩ := image_affine_tan (c := c) ha r1 a12 r2
    refine ⟨⟨ax, level, min (f β₁) (f β₂), max (f β₁) (f β₂)⟩, min_le_max, ?_, ?_⟩
    · change max (f β₁) (f β₂) - min (f β₁) (f β₂) ≤ l / N
      rw [max_sub_min_eq_abs, show f β₂ - f β₁ = a * (tan β₂ - tan β₁) by simp only [hf]; ring,
        abs_mul, habs, abs_of_nonneg (sub_nonneg.2 tan12)]
      have : tan β₂ - tan β₁ ≤ 2 / N := by linarith
      refine (mul_le_mul_of_nonneg_left this (half_pos hl).le).trans_eq ?_
      ring
    · have hbd : ∀ α ∈ Icc A B, bd z l α =
          (AxisSegment.mk ax level 0 0).point (f (α - q * (π / 2))) := by
        intro α hα
        have h1 : |α - q * (π / 2)| ≤ π / 4 := by
          rw [abs_le]
          constructor <;> linarith [hα.1, hα.2]
        have := hpt _ h1
        rwa [sub_add_cancel] at this
      have sub : ∀ (S : Set ℝ) , S ⊆ Icc A B → bd z l '' S =
          (AxisSegment.mk ax level 0 0).point '' (f '' ((fun α => α - q * (π / 2)) '' S)) := by
        intro S hS
        rw [image_image, image_image]
        exact image_congr fun α hα => hbd α (hS hα)
      constructor
      · change (AxisSegment.mk ax level 0 0).point '' Icc (min (f β₁) (f β₂)) (max (f β₁) (f β₂)) =
          bd z l '' Icc A B
        rw [sub _ Subset.rfl, image_sub_const_Icc, ← hβ₁, ← hβ₂, hI]
        rfl
      · change (AxisSegment.mk ax level 0 0).point '' Ioo (min (f β₁) (f β₂)) (max (f β₁) (f β₂)) =
          bd z l '' Ioo A B
        rw [sub _ Ioo_subset_Icc_self, image_sub_const_Ioo, ← hβ₁, ← hβ₂, hO]
  have l2 : l / 2 ≠ 0 := (half_pos hl).ne'
  have al : |l / 2| = l / 2 := abs_of_pos (half_pos hl)
  have pt0 : ∀ (level x y : ℝ), x = level → (AxisSegment.mk 0 level 0 0).point y = !₂[y, x] := by
    intro level x y h
    ext i
    fin_cases i <;> simp [AxisSegment.point, h]
  have pt1 : ∀ (level x y : ℝ), x = level → (AxisSegment.mk 1 level 0 0).point y = !₂[x, y] := by
    intro level x y h
    ext i
    fin_cases i <;> simp [AxisSegment.point, h]
  rcases (show q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 by omega) with h | h | h | h
  · exact build 1 (z 0 + l / 2) (l / 2) (z 1) l2 al fun β hβ =>
      ((bd_eq_of_abs_le hβ q).1 h).trans (pt1 _ _ _ rfl).symm
  · exact build 0 (z 1 + l / 2) (-(l / 2)) (z 0) (neg_ne_zero.2 l2) (by rw [abs_neg, al])
      fun β hβ => ((bd_eq_of_abs_le hβ q).2.1 h).trans (pt0 _ _ _ rfl).symm
  · exact build 1 (z 0 - l / 2) (-(l / 2)) (z 1) (neg_ne_zero.2 l2) (by rw [abs_neg, al])
      fun β hβ => ((bd_eq_of_abs_le hβ q).2.2.1 h).trans (pt1 _ _ _ rfl).symm
  · exact build 0 (z 1 - l / 2) (l / 2) (z 0) l2 al fun β hβ =>
      ((bd_eq_of_abs_le hβ q).2.2.2 h).trans (pt0 _ _ _ rfl).symm

/-! ### The square as a disk -/

/-- A homeomorphism of the plane which takes the square to the unit disk and keeps the angles of
the boundary points. -/
lemma exists_disk_chart (hl : 0 < l) (z : Plane) : ∃ Ψ : Plane ≃ₜ Plane,
    (∀ w, ‖Ψ w‖ ≤ 1 ↔ w ∈ closedSquare z l) ∧ (∀ w, ‖Ψ w‖ < 1 ↔ w ∈ openSquare z l) ∧
      ∀ α, Ψ (bd z l α) = circlePoint α := by
  set s : Set Plane := closedSquare 0 l with hs
  have hsc : Convex ℝ s := by
    intro x hx y hy a b ha hb hab i
    have h1 := hx i
    have h2 := hy i
    simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at h1 h2 ⊢
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    refine (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
        (mul_le_mul_of_nonneg_left h2 hb)).trans_eq ?_
    rw [← add_mul, hab, one_mul]
  have hs0 : s ∈ 𝓝 (0 : Plane) := by
    refine Filter.mem_of_superset ((isOpen_openSquare 0 l).mem_nhds ?_) fun w hw => ?_
    · rw [mem_openSquare_iff, supDist]
      simpa using half_pos hl
    · exact mem_closedSquare_iff.2 (mem_openSquare_iff.1 hw).le
  have hsb : Bornology.IsVonNBounded ℝ s := by
    rw [NormedSpace.isVonNBounded_iff]
    refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := l)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 := hw 0
    have h1 := hw 1
    simp only [PiLp.zero_apply, sub_zero] at h0 h1
    rw [Real.sqrt_le_left hl.le, Real.norm_eq_abs, Real.norm_eq_abs]
    have a := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have b := pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  have htc : Convex ℝ (ball (0 : Plane) 1) := convex_ball _ _
  have ht0 : ball (0 : Plane) 1 ∈ 𝓝 (0 : Plane) := ball_mem_nhds _ one_pos
  have htb : Bornology.IsVonNBounded ℝ (ball (0 : Plane) 1) :=
      NormedSpace.isVonNBounded_ball ℝ Plane 1
  set G := gaugeRescaleHomeomorph s (ball 0 1) hsc hs0 hsb htc ht0 htb with hG
  set Ψ := (Homeomorph.addRight (-z)).trans G with hΨ
  have hΨw : ∀ w, Ψ w = G (w - z) := fun w => by
    rw [hΨ, Homeomorph.trans_apply, Homeomorph.coe_addRight, sub_eq_add_neg]
  have himg : ∀ (A B : Set Plane), G '' A = B → ∀ v, G v ∈ B ↔ v ∈ A := by
    intro A B h v
    rw [← h]
    exact G.injective.mem_set_image
  have hcl : G '' closure s = closure (ball 0 1) :=
    image_gaugeRescaleHomeomorph_closure hsc hs0 hsb htc ht0 htb
  have hin : G '' interior s = interior (ball 0 1) :=
    image_gaugeRescaleHomeomorph_interior hsc hs0 hsb htc ht0 htb
  have shift : ∀ w : Plane, supDist 0 (w - z) = supDist z w := by
    intro w
    simp [supDist]
  have c1 : ∀ w, ‖Ψ w‖ ≤ 1 ↔ w ∈ closedSquare z l := by
    intro w
    rw [hΨw, ← mem_closedBall_zero_iff, ← closure_ball (0 : Plane) one_ne_zero,
      himg _ _ hcl, (isClosed_closedSquare 0 l).closure_eq, mem_closedSquare_iff,
      mem_closedSquare_iff, shift]
  have c2 : ∀ w, ‖Ψ w‖ < 1 ↔ w ∈ openSquare z l := by
    intro w
    rw [hΨw, ← mem_ball_zero_iff, ← isOpen_ball.interior_eq, himg _ _ hin,
      interior_closedSquare, mem_openSquare_iff, mem_openSquare_iff, shift]
  refine ⟨Ψ, c1, c2, fun α => ?_⟩
  have h1 : ‖Ψ (bd z l α)‖ = 1 := by
    have hf := mem_frontier_closedSquare_iff.1 (bd_mem_frontier (z := z) hl α)
    refine le_antisymm ((c1 _).2 (mem_closedSquare_iff.2 hf.le)) (not_lt.1 fun h => ?_)
    exact (mem_openSquare_iff.1 ((c2 _).1 h)).ne hf
  set v := bd z l α - z with hv
  have hv' : v = (l / 2 / supCos α) • circlePoint α := by
    rw [hv, bd, add_sub_cancel_left]
  have r0 : 0 < l / 2 / supCos α := div_pos (half_pos hl) (supCos_pos α)
  set c : ℝ := gauge s v / gauge (ball (0 : Plane) 1) v with hc
  have c0 : 0 ≤ c := div_nonneg (gauge_nonneg _) (gauge_nonneg _)
  have hG' : Ψ (bd z l α) = c • v := by
    rw [hΨw, ← hv]
    rfl
  rw [hG', hv', smul_smul] at h1 ⊢
  have h2 : c * (l / 2 / supCos α) = 1 := by
    rwa [norm_smul, norm_circlePoint, mul_one, Real.norm_of_nonneg (mul_nonneg c0 r0.le)] at h1
  rw [h2, one_smul]

end PlanarASD.CurveLines

end
