module

public import PlanarASD.Defs.Basic
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Convex.PathConnected

/-! # Finite nets on a circle which are reached by short arcs

For the finite set `Z ⊂ ∂B_1` of Lemma 6.5. -/

public section

open Set
open scoped Real

namespace PlanarASD.Compare

/-- A circle has a finite subset which every point reaches by a short arc. -/
theorem exists_circle_net (ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    ∃ Z : Finset Plane, (∀ z ∈ Z, ‖z‖ = ρ) ∧ ∀ x : Plane, ‖x‖ = ρ → ∃ z ∈ Z,
      JoinedIn {w | ‖w‖ = ρ ∧ ‖w - x‖ ≤ s} x z := by
  classical
  set Φ := Complex.orthonormalBasisOneI.repr with hΦ
  set e : ℝ → Plane := fun θ => ρ • Φ (Complex.exp (Complex.I * θ)) with he
  have hne : ∀ θ, ‖e θ‖ = ρ := fun θ => by
    simp only [he, norm_smul, Φ.norm_map, Complex.norm_exp_I_mul_ofReal, mul_one,
      Real.norm_eq_abs, abs_of_pos hρ]
  have hdist : ∀ t θ, ‖e t - e θ‖ ≤ ρ * |t - θ| := by
    intro t θ
    have h1 : Complex.exp (Complex.I * t) - Complex.exp (Complex.I * θ) =
        Complex.exp (Complex.I * θ) * (Complex.exp (Complex.I * (t - θ : ℝ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp only [he, ← smul_sub, ← map_sub, norm_smul, Φ.norm_map, Real.norm_eq_abs, abs_of_pos hρ]
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    rw [h1, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  obtain ⟨n, hn⟩ := exists_nat_gt (ρ * (2 * π) / s)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  set d : ℝ := 2 * π / n with hd
  have hd0 : 0 < d := by positivity
  have hρd : ρ * d ≤ s := by
    rw [hd, ← mul_div_assoc, div_le_iff₀ hn0]
    rw [div_lt_iff₀ hs] at hn
    linarith
  refine ⟨(Finset.range (n + 1)).image fun k : ℕ => e (k * d - π), fun z hz => ?_, fun x hx => ?_⟩
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hz
    exact hne _
  set θ := Complex.arg (Φ.symm x) with hθ
  have hx' : e θ = x := by
    have h1 : ‖Φ.symm x‖ = ρ := by rw [Φ.symm.norm_map, hx]
    have h2 := Complex.norm_mul_exp_arg_mul_I (Φ.symm x)
    rw [h1, ← hθ, mul_comm (θ : ℂ), ← Complex.real_smul] at h2
    simp only [he]
    rw [← map_smul, h2, Φ.apply_symm_apply]
  have hθ1 : -π < θ := Complex.neg_pi_lt_arg _
  have hθ2 : θ ≤ π := Complex.arg_le_pi _
  set k := ⌊(θ + π) / d⌋₊ with hk
  have hq : 0 ≤ (θ + π) / d := div_nonneg (by linarith) hd0.le
  have hk1 : (k : ℝ) * d ≤ θ + π := (le_div_iff₀ hd0).1 (Nat.floor_le hq)
  have hk2 : θ + π < (k + 1) * d := (div_lt_iff₀ hd0).1 (Nat.lt_floor_add_one _)
  have hkn : k < n + 1 := by
    refine Nat.lt_succ_of_le ((Nat.floor_le_floor ?_).trans_eq (Nat.floor_natCast n))
    rw [div_le_iff₀ hd0, hd, mul_div_cancel₀ _ hn0.ne']
    linarith
  refine ⟨e (k * d - π), Finset.mem_image.2 ⟨k, Finset.mem_range.2 hkn, rfl⟩, ?_⟩
  have hcont : Continuous e := by
    simp only [he]
    exact (Φ.continuous.comp (by fun_prop)).const_smul ρ
  have h := (((convex_uIcc θ (k * d - π)).isPathConnected ⟨θ, left_mem_uIcc⟩).image
    hcont).joinedIn (e θ) ⟨θ, left_mem_uIcc, rfl⟩ (e (k * d - π)) ⟨_, right_mem_uIcc, rfl⟩
  rw [hx'] at h
  refine h.mono ?_
  rintro w ⟨t, ht, rfl⟩
  refine ⟨hne t, ?_⟩
  have htθ : |t - θ| ≤ d := by
    have hle : (k : ℝ) * d - π ≤ θ := by linarith
    rw [uIcc_of_ge hle] at ht
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  calc ‖e t - x‖ = ‖e t - e θ‖ := by rw [hx']
    _ ≤ ρ * |t - θ| := hdist t θ
    _ ≤ s := (mul_le_mul_of_nonneg_left htθ hρ.le).trans hρd

end PlanarASD.Compare
