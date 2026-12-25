module

public import PlanarASD.Statements.Exits.Density
public import PlanarASD.Proofs.PDE.Spaces.Affine
public import PlanarASD.Proofs.PDE.Spaces.Test
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Tools for §13.4 to §13.6: thresholds "for all small `r`" (§13.1), rescaled test
functions and the number of mesh squares. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Gradient

namespace PlanarASD.ExitTests

/-- "For all small `r`". -/
theorem exists_threshold {Q : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Q r) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r, 0 < r → r ≤ r₁ → Q r := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨u, hu, fun r h1 h2 => hsub ⟨h1, h2⟩⟩

theorem eventually_mul_rpow_le {a c : ℝ} (ha : 0 < a) (C : ℝ) (hc : 0 < c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), C * r ^ a ≤ c := by
  have h : Tendsto (fun r : ℝ => C * r ^ a) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at h1
    simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul C
  exact h.eventually (ge_mem_nhds hc)

/-- A stretched exponential is smaller than every power, times every constant. -/
theorem eventually_exp_le {c ζ : ℝ} (hc : 0 < c) (hζ : 0 < ζ) (C a : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), C * Real.exp (-(c * r ^ (-ζ))) ≤ r ^ a := by
  have h1 : Tendsto (fun r : ℝ => r ^ (-ζ)) (𝓝[>] 0) atTop := by
    have h2 := (tendsto_rpow_atTop hζ).comp tendsto_inv_nhdsGT_zero (α := ℝ)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Function.comp_apply, Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  have h3 : Tendsto (fun r : ℝ => C * ((r ^ (-ζ)) ^ (a / ζ) * Real.exp (-c * r ^ (-ζ))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / ζ) c hc).comp h1).const_mul C
  filter_upwards [h3.eventually (ge_mem_nhds one_pos), self_mem_nhdsWithin] with r h4 (hr : 0 < r)
  have e : (r ^ (-ζ)) ^ (a / ζ) = (r ^ a)⁻¹ := by
    rw [← Real.rpow_mul hr.le, neg_mul, mul_div_cancel₀ a hζ.ne', Real.rpow_neg hr.le]
  have hra : 0 < r ^ a := Real.rpow_pos_of_pos hr a
  rw [e, neg_mul, mul_left_comm, inv_mul_le_iff₀ hra, mul_one] at h4
  exact h4

/-- The indices of the mesh squares of side `l` near `[-R,R]²`. -/
noncomputable def meshBox (R l : ℝ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(⌈R / l⌉₊ + 1 : ℤ)) (⌈R / l⌉₊ + 1 : ℤ)

theorem mem_meshBox {R l : ℝ} (hl : 0 < l) {k : Fin 2 → ℤ}
    (h : meshSquare l k ⊆ closedSquare 0 (2 * R)) : k ∈ meshBox R l := by
  have hc : meshCentre l k ∈ meshSquare l k := fun i => by
    rw [sub_self, abs_zero]
    positivity
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h1 := abs_le.1 (h hc i)
  simp only [PiLp.zero_apply, sub_zero, meshCentre] at h1
  have h2 := Nat.le_ceil (R / l)
  rw [div_le_iff₀ hl] at h2
  have hN : (0 : ℝ) ≤ ⌈R / l⌉₊ := Nat.cast_nonneg _
  have h3 : (k i : ℝ) ≤ ⌈R / l⌉₊ + 1 := by
    have : l * (k i + 1 / 2) ≤ l * ⌈R / l⌉₊ := by nlinarith [h1.2]
    have := le_of_mul_le_mul_left this hl
    linarith
  have h4 : -((⌈R / l⌉₊ : ℝ) + 1) ≤ k i := by
    have : l * -(⌈R / l⌉₊ : ℝ) ≤ l * (k i + 1 / 2) := by nlinarith [h1.1]
    have := le_of_mul_le_mul_left this hl
    linarith
  exact ⟨by exact_mod_cast h4, by exact_mod_cast h3⟩

theorem card_meshBox_le {R l : ℝ} (hR : 0 ≤ R) (hl : 0 < l) :
    ((meshBox R l).card : ℝ) ≤ (2 * (R / l) + 5) ^ 2 := by
  have h : (meshBox R l).card = (2 * (⌈R / l⌉₊ + 1) + 1) ^ 2 := by
    rw [meshBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    have e : ((⌈R / l⌉₊ : ℤ) + 1 + 1 - -(⌈R / l⌉₊ + 1)) =
        ((2 * (⌈R / l⌉₊ + 1) + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, Int.toNat_natCast]
  rw [h, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
  push_cast
  have := (Nat.ceil_lt_add_one (div_nonneg hR hl.le)).le
  linarith

/-- The preimage of a square under `y ↦ c + s y`. -/
theorem preimage_affine_openSquare (c : Plane) {s a : ℝ} (hs : 0 < s) :
    (fun y : Plane => c + s • y) ⁻¹' openSquare c (a * s) = openSquare 0 a := by
  ext y
  refine forall_congr' fun i => ?_
  rw [PiLp.add_apply, PiLp.smul_apply, add_sub_cancel_left, PiLp.zero_apply, sub_zero,
    smul_eq_mul, abs_mul, abs_of_pos hs]
  constructor
  · intro h
    have : s * |y i| < s * (a / 2) := by linarith
    exact lt_of_mul_lt_mul_left this hs.le
  · intro h
    have := mul_lt_mul_of_pos_left h hs
    linarith

/-- A test function of the square of side `a`, rescaled into the square of side `a s`. -/
theorem isTest_rescale {g : Plane → ℝ} {a s : ℝ} (hg : IsTest (openSquare 0 a) g) (c : Plane)
    (hs : 0 < s) : IsTest (openSquare c (a * s)) fun x => g (s⁻¹ • (-c + x)) := by
  refine Spaces.isTest_comp_inv_affine ?_ hs.ne'
  rwa [preimage_affine_openSquare c hs]

theorem gradient_rescale {g : Plane → ℝ} (hg : Differentiable ℝ g) (c : Plane) (s : ℝ)
    (x : Plane) : ∇ (fun y => g (s⁻¹ • (-c + y))) x = s⁻¹ • ∇ g (s⁻¹ • (-c + x)) := by
  have h1 : HasFDerivAt (fun y : Plane => s⁻¹ • (-c + y)) (s⁻¹ • ContinuousLinearMap.id ℝ Plane)
      x := ((hasFDerivAt_id x).const_add (-c)).const_smul s⁻¹
  have h2 := ((hg (s⁻¹ • (-c + x))).hasFDerivAt.comp x h1).fderiv
  unfold gradient
  rw [show (fun y => g (s⁻¹ • (-c + y))) = g ∘ fun y : Plane => s⁻¹ • (-c + y) from rfl, h2,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, map_smul]

theorem integral_rescale (g : Plane → ℝ) (c : Plane) {s : ℝ} (hs : 0 < s) :
    ∫ x, g (s⁻¹ • (-c + x)) = s ^ 2 * ∫ y, g y := by
  rw [integral_add_left_eq_self (fun x => g (s⁻¹ • x)),
    Measure.integral_comp_inv_smul_of_nonneg volume g hs.le, finrank_euclideanSpace_fin,
    smul_eq_mul]

theorem exists_bound_gradient {U : Set Plane} {g : Plane → ℝ} (hg : IsTest U g) :
    ∃ M : ℝ, ∀ x, ‖∇ g x‖ ≤ M :=
  hg.hasCompactSupport_gradient.exists_bound_of_continuous hg.continuous_gradient

end PlanarASD.ExitTests
