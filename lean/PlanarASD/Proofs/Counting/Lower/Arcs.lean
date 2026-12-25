module

public import PlanarASD.Defs.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected

/-! # Two disjoint arcs from a circle to the points `(±1, 0)`

The curves `Γ_±` of the proof of Proposition 3.2, for the centre `z_0`: they start at the points
`z_0 + ζ_±/3`, meet the closed disk of radius `1/3` only there, stay in the unit disk, do not meet
each other and end at `(±1, 0)`. -/

public section

open Set
open scoped Real

namespace PlanarASD.CountLowerArcs

/-- The unit vector with the polar angle `θ`. -/
private noncomputable def dir (θ : ℝ) : Plane :=
  Complex.orthonormalBasisOneI.repr (Complex.exp (θ * Complex.I))

private theorem norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  rw [dir, LinearIsometryEquiv.norm_map, Complex.norm_exp_ofReal_mul_I]

private theorem continuous_dir : Continuous dir :=
  Complex.orthonormalBasisOneI.repr.continuous.comp (by fun_prop)

private theorem smul_dir_norm (w : Plane) :
    ‖w‖ • dir (Complex.arg (Complex.orthonormalBasisOneI.repr.symm w)) = w := by
  set Φ := Complex.orthonormalBasisOneI.repr with hΦ
  have h := Complex.norm_mul_exp_arg_mul_I (Φ.symm w)
  rw [Φ.symm.norm_map, ← Complex.real_smul] at h
  rw [dir, ← hΦ, ← map_smul, h, Φ.apply_symm_apply]

private theorem dir_add_two_pi (θ : ℝ) : dir (θ + 2 * π) = dir θ := by
  unfold dir
  congr 1
  rw [show ((θ + 2 * π : ℝ) : ℂ) * Complex.I = θ * Complex.I + 2 * π * Complex.I by
    push_cast
    ring, Complex.exp_periodic]

/-- Two points in polar coordinates whose angles differ by less than a full turn are distinct. -/
private theorem smul_dir_ne {r s a b : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r = s → 0 < b - a)
    (h' : r = s → b - a < 2 * π) : r • dir a ≠ s • dir b := by
  intro he
  have hrs : r = s := by
    have := congrArg norm he
    rwa [norm_smul, norm_smul, norm_dir, norm_dir, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hs] at this
  rw [← hrs] at he
  have h1 := smul_right_injective Plane hr.ne' he
  have h2 := Complex.orthonormalBasisOneI.repr.injective h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h3 : a = b + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h4 := h hrs
  have h5 := h' hrs
  have hπ : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have h6 : (-1 : ℝ) < n := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hπ.le
    linarith
  have h7 : (n : ℝ) < 0 := by
    by_contra hc
    have := mul_nonneg (not_lt.1 hc) hπ.le
    linarith
  have h8 : (-1 : ℤ) < n := by exact_mod_cast h6
  have h9 : n < 0 := by exact_mod_cast h7
  lia

/-- The arc from `z + dir θ / 3` to the point at distance `R` from `z` in the direction `φ`: first
the angle turns from `θ` to `φ` while the radius grows to `1/2`, then the radius grows to `R`. -/
private def arc (z : Plane) (θ φ R : ℝ) : Set Plane :=
  (fun u : ℝ => z + (1 / 3 + u / 6) • dir ((1 - u) * θ + u * φ)) '' Icc 0 1 ∪
    (fun v : ℝ => z + v • dir φ) '' Icc (1 / 2) R

private theorem continuous_spiral (z : Plane) (θ φ : ℝ) :
    Continuous fun u : ℝ => z + (1 / 3 + u / 6) • dir ((1 - u) * θ + u * φ) := by
  have h1 : Continuous fun u : ℝ => (1 - u) * θ + u * φ := by fun_prop
  have h2 : Continuous fun u : ℝ => 1 / 3 + u / 6 := by fun_prop
  exact continuous_const.add (h2.smul (continuous_dir.comp h1))

private theorem continuous_ray (z : Plane) (φ : ℝ) :
    Continuous fun v : ℝ => z + v • dir φ :=
  continuous_const.add (continuous_id.smul continuous_const)

private theorem isCompact_arc (z : Plane) (θ φ R : ℝ) : IsCompact (arc z θ φ R) := by
  exact (isCompact_Icc.image (continuous_spiral z θ φ)).union
    (isCompact_Icc.image (continuous_ray z φ))

private theorem isPathConnected_arc (z : Plane) (θ φ R : ℝ) (hR : 1 / 2 ≤ R) :
    IsPathConnected (arc z θ φ R) := by
  refine (((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image
    (continuous_spiral z θ φ)).union
    (((convex_Icc (1 / 2 : ℝ) R).isPathConnected (nonempty_Icc.2 hR)).image (continuous_ray z φ))
    ⟨z + (1 / 2 : ℝ) • dir φ, ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩,
      1 / 2, left_mem_Icc.2 hR, rfl⟩
  change z + (1 / 3 + 1 / 6 : ℝ) • dir ((1 - 1) * θ + 1 * φ) = z + (1 / 2 : ℝ) • dir φ
  rw [sub_self, zero_mul, zero_add, one_mul]
  norm_num

private theorem mem_arc_cases {z : Plane} {θ φ R : ℝ} {x : Plane} (hx : x ∈ arc z θ φ R) :
    (∃ u ∈ Icc (0 : ℝ) 1, x = z + (1 / 3 + u / 6) • dir ((1 - u) * θ + u * φ)) ∨
      ∃ v ∈ Icc (1 / 2 : ℝ) R, x = z + v • dir φ := by
  rcases hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
  exacts [Or.inl ⟨u, hu, rfl⟩, Or.inr ⟨v, hv, rfl⟩]

private theorem disjoint_arc (z : Plane) {θ θ' φ φ' R R' : ℝ} (hθ : θ' - θ ∈ Ioo 0 (2 * π))
    (hφ : φ' - φ ∈ Ioo 0 (2 * π)) : Disjoint (arc z θ φ R) (arc z θ' φ' R') := by
  refine disjoint_left.2 fun x hx hx' => ?_
  rcases mem_arc_cases hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ <;>
    rcases mem_arc_cases hx' with ⟨u', hu', h⟩ | ⟨v', hv', h⟩ <;>
    have h' := add_left_cancel h
  · have hu0 := hu.1
    have hu'0 := hu'.1
    refine smul_dir_ne (by linarith) (by linarith) (fun e => ?_) (fun e => ?_) h'
    all_goals
      have huu : u' = u := by linarith
      rw [huu]
      have h1 : (1 - u) * θ' + u * φ' - ((1 - u) * θ + u * φ) =
          (1 - u) * (θ' - θ) + u * (φ' - φ) := by ring
      rw [h1]
      have hm := (convex_Ioo (0 : ℝ) (2 * π)) hθ hφ (sub_nonneg.2 hu.2) hu.1
        (sub_add_cancel 1 u)
      first | exact hm.1 | exact hm.2
  · have hu0 := hu.1
    have hv0 := hv'.1
    refine smul_dir_ne (by linarith) (by linarith) (fun e => ?_) (fun e => ?_) h'
    all_goals
      have hu1 : u = 1 := le_antisymm hu.2 (by linarith)
      rw [hu1, sub_self, zero_mul, zero_add, one_mul]
      first | exact hφ.1 | exact hφ.2
  · have hu0 := hu'.1
    have hv0 := hv.1
    refine smul_dir_ne (by linarith) (by linarith) (fun e => ?_) (fun e => ?_) h'
    all_goals
      have hu1 : u' = 1 := le_antisymm hu'.2 (by linarith)
      rw [hu1, sub_self, zero_mul, zero_add, one_mul]
      first | exact hφ.1 | exact hφ.2
  · have hv0 := hv.1
    have hv'0 := hv'.1
    exact smul_dir_ne (by linarith) (by linarith) (fun _ => hφ.1) (fun _ => hφ.2) h'

/-- The two arcs of the proof of Proposition 3.2, for a centre `z` with `‖z‖ ≤ 1/9` and two distinct
directions `ζ 1`, `ζ (-1)`. -/
theorem exists_arcs (z : Plane) (hz : ‖z‖ ≤ 1 / 9) (ζ : ℤˣ → Plane) (hζ : ∀ σ, ‖ζ σ‖ = 1)
    (hne : ζ 1 ≠ ζ (-1)) : ∃ Γ : ℤˣ → Set Plane,
    (∀ σ, IsCompact (Γ σ)) ∧ (∀ σ, IsPathConnected (Γ σ)) ∧ Disjoint (Γ 1) (Γ (-1)) ∧
    (∀ σ, z + (1 / 3 : ℝ) • ζ σ ∈ Γ σ) ∧
    (∀ σ : ℤˣ, EuclideanSpace.single 0 ((σ : ℤ) : ℝ) ∈ Γ σ) ∧
    ∀ σ, ∀ x ∈ Γ σ, ‖x‖ ≤ 1 ∧ 1 / 3 ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 10 / 9 ∧
      (‖x - z‖ ≤ 1 / 3 → x = z + (1 / 3 : ℝ) • ζ σ) := by
  set Φ := Complex.orthonormalBasisOneI.repr with hΦ
  set p : ℤˣ → Plane := fun σ => EuclideanSpace.single 0 ((σ : ℤ) : ℝ) with hp
  have hπ := Real.pi_pos
  -- the angles of the starting points
  set a : ℤˣ → ℝ := fun σ => Complex.arg (Φ.symm (ζ σ)) with ha
  have hζa : ∀ σ, dir (a σ) = ζ σ := fun σ => by
    have := smul_dir_norm (ζ σ)
    rwa [hζ σ, one_smul] at this
  have haI : ∀ σ, a σ ∈ Ioc (-π) π := fun σ => Complex.arg_mem_Ioc _
  have hane : a 1 ≠ a (-1) := fun h => hne (by rw [← hζa 1, ← hζa (-1), h])
  obtain ⟨θ, hθd, hθ⟩ : ∃ θ : ℤˣ → ℝ, θ (-1) - θ 1 ∈ Ioo 0 (2 * π) ∧ ∀ σ, dir (θ σ) = ζ σ := by
    have h1 := haI 1
    have h2 := haI (-1)
    rcases lt_or_gt_of_ne hane with h | h
    · exact ⟨a, ⟨by linarith, by linarith [h1.1, h2.2]⟩, hζa⟩
    · refine ⟨fun σ => if σ = 1 then a 1 else a (-1) + 2 * π, ?_, fun σ => ?_⟩
      · have e : (-1 : ℤˣ) ≠ 1 := by decide
        simp only [ite_eq_right e, ite_true]
        exact ⟨by linarith [h1.2, h2.1], by linarith⟩
      · rcases Int.units_eq_one_or σ with rfl | rfl
        · simpa using hζa 1
        · have e : (-1 : ℤˣ) ≠ 1 := by decide
          simp only [ite_eq_right e, dir_add_two_pi]
          exact hζa (-1)
  -- the directions of the end points
  have hR : ∀ σ : ℤˣ, ‖p σ - z‖ ∈ Icc (8 / 9 : ℝ) (10 / 9) := by
    intro σ
    have h1 : ‖p σ‖ = 1 := by
      have hs : ‖((σ : ℤ) : ℝ)‖ = 1 := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      simp [hp, hs]
    constructor
    · have := norm_sub_norm_le (p σ) z
      linarith
    · have := norm_sub_le (p σ) z
      linarith
  have hre : ∀ σ : ℤˣ, (Φ.symm (p σ - z)).re = ((σ : ℤ) : ℝ) - z 0 := by
    intro σ
    rw [hΦ, Complex.orthonormalBasisOneI_repr_symm_apply]
    simp [hp]
  have hz0 : |z 0| ≤ 1 / 9 := (PiLp.norm_apply_le z 0).trans hz
  set b : ℤˣ → ℝ := fun σ => Complex.arg (Φ.symm (p σ - z)) with hb
  have hb1 : |b 1| < π / 2 := by
    refine Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
    rw [hre]
    have := (abs_le.1 hz0).2
    simp only [Units.val_one, Int.cast_one]
    linarith
  have hb2 : π / 2 < |b (-1)| := by
    refine not_le.1 fun h => ?_
    have h1 := Complex.abs_arg_le_pi_div_two_iff.1 h
    rw [hre] at h1
    have := (abs_le.1 hz0).1
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
    linarith
  have hpb : ∀ σ, ‖p σ - z‖ • dir (b σ) = p σ - z := fun σ => smul_dir_norm (p σ - z)
  obtain ⟨φ, hφd, hφ⟩ : ∃ φ : ℤˣ → ℝ, φ (-1) - φ 1 ∈ Ioo 0 (2 * π) ∧
      ∀ σ, dir (φ σ) = dir (b σ) := by
    have h1 := abs_lt.1 hb1
    have h2 : b (-1) ∈ Ioc (-π) π := Complex.arg_mem_Ioc _
    rcases le_total 0 (b (-1)) with h | h
    · rw [abs_of_nonneg h] at hb2
      exact ⟨b, ⟨by linarith, by linarith [h2.2]⟩, fun _ => rfl⟩
    · rw [abs_of_nonpos h] at hb2
      refine ⟨fun σ => if σ = 1 then b 1 else b (-1) + 2 * π, ?_, fun σ => ?_⟩
      · have e : (-1 : ℤˣ) ≠ 1 := by decide
        simp only [ite_eq_right e, ite_true]
        exact ⟨by linarith [h2.1], by linarith⟩
      · rcases Int.units_eq_one_or σ with rfl | rfl
        · simp
        · have e : (-1 : ℤˣ) ≠ 1 := by decide
          simp only [ite_eq_right e, dir_add_two_pi]
  have hhalf : ∀ σ, (1 / 2 : ℝ) ≤ ‖p σ - z‖ := fun σ => by linarith [(hR σ).1]
  refine ⟨fun σ => arc z (θ σ) (φ σ) ‖p σ - z‖, fun σ => isCompact_arc _ _ _ _,
    fun σ => isPathConnected_arc _ _ _ _ (hhalf σ), disjoint_arc z hθd hφd, fun σ => ?_,
    fun σ => ?_, fun σ x hx => ?_⟩
  · refine Or.inl ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
    change z + (1 / 3 + 0 / 6 : ℝ) • dir ((1 - 0) * θ σ + 0 * φ σ) = z + (1 / 3 : ℝ) • ζ σ
    rw [sub_zero, one_mul, zero_mul, add_zero, hθ, zero_div, add_zero]
  · refine Or.inr ⟨‖p σ - z‖, ⟨hhalf σ, le_rfl⟩, ?_⟩
    change z + ‖p σ - z‖ • dir (φ σ) = p σ
    rw [hφ, hpb, add_sub_cancel]
  rcases mem_arc_cases hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
  · have hu0 := hu.1
    have hu1 := hu.2
    have hn : ‖z + (1 / 3 + u / 6) • dir ((1 - u) * θ σ + u * φ σ) - z‖ = 1 / 3 + u / 6 := by
      rw [add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    refine ⟨?_, by rw [hn]; linarith, by rw [hn]; linarith, fun h => ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    · rw [hn] at h
      have hu00 : u = 0 := by linarith
      rw [hu00, sub_zero, one_mul, zero_mul, add_zero, hθ, zero_div, add_zero]
  · have hv0 := hv.1
    have hv1 := hv.2
    have hR0 : 0 < ‖p σ - z‖ := by linarith [hhalf σ]
    have hn : ‖z + v • dir (φ σ) - z‖ = v := by
      rw [add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    refine ⟨?_, by rw [hn]; linarith, by rw [hn]; linarith [(hR σ).2], fun h => ?_⟩
    swap
    · rw [hn] at h
      linarith
    set t : ℝ := v / ‖p σ - z‖ with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hR0.le
    have ht1 : t ≤ 1 := (div_le_one hR0).2 hv1
    have e : z + v • dir (φ σ) = (1 - t) • z + t • p σ := by
      have h1 : v • dir (φ σ) = t • (p σ - z) := by
        conv_rhs => rw [← hpb σ]
        rw [smul_smul, ht, div_mul_cancel₀ _ hR0.ne', hφ]
      rw [h1]
      module
    rw [e]
    have h1 : ‖p σ‖ = 1 := by
      have hs : ‖((σ : ℤ) : ℝ)‖ = 1 := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      simp [hp, hs]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, h1, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg ht0, mul_one]
    nlinarith

end PlanarASD.CountLowerArcs
