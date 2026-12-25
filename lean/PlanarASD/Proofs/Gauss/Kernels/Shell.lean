module

public import PlanarASD.Defs.Shells
import PlanarASD.Proofs.Gauss.Kernels.Bump
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Integrals over the noise, shell by shell

The bounds behind (4.6), proof of Lemma 4.2, for the kernels
`λ ^ ρ θ (x / λ - y)`, `λ = l u`, with smooth `θ` of compact support. For `θ = φ`, `ρ = γ` this is
the kernel of (4.1); for a derivative of order `j` of `φ` and `ρ = γ - j` it is the kernel of
that derivative of the field, proof of Lemma 4.1. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Kernels

variable {μ : Measure ℝ}

/-- The integral over the noise is a sum over the shells. -/
theorem lintegral_noise_le [IsFiniteMeasure μ] (hμ : IsScaleMeasure μ) {F : NoisePoint → ℝ≥0∞}
    (hF : Measurable F) {B : ℤ → ℝ≥0∞}
    (h : ∀ n : ℤ, ∀ u ∈ Icc (1 / 3 : ℝ) 1, ∫⁻ y, F (n, u, y) ≤ B n) :
    ∫⁻ p, F p ∂noiseMeasure μ ≤ μ univ * ∑' n, B n := by
  unfold noiseMeasure
  rw [lintegral_prod _ hF.aemeasurable, lintegral_count, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hFn : Measurable fun q : ℝ × Plane => F (n, q) := hF.comp measurable_prodMk_left
  rw [lintegral_prod _ hFn.aemeasurable]
  have hae : ∀ᵐ u ∂μ, u ∈ Icc (1 / 3 : ℝ) 1 := hμ.concentrated
  refine (lintegral_mono_ae (hae.mono fun u hu => h n u hu)).trans ?_
  rw [lintegral_const, mul_comm]

/-- Square integrability and the bound of the integral, from the integral of the square. -/
theorem memLp_and_integral_le {X : Type*} [MeasurableSpace X] {m : Measure X} {f : X → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂m ≤ ENNReal.ofReal B) :
    MemLp f 2 m ∧ ∫ p, f p ^ 2 ∂m ≤ B := by
  have hi : Integrable (fun p => f p ^ 2) m := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p => sq_nonneg _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => sq_nonneg _) hi.1]
  exact ENNReal.toReal_le_of_le_ofReal hB h

theorem measurable_scale : Measurable scale := by
  unfold scale
  exact ((measurable_of_countable fun n : ℤ => (3 : ℝ) ^ n).comp measurable_fst).mul
    (measurable_fst.comp measurable_snd)

/-- The kernel `λ ^ ρ θ (x / λ - y)`. -/
@[expose] noncomputable def bumpKernel (ρ : ℝ) (θ : Plane → ℝ) (x : Plane) (p : NoisePoint) : ℝ :=
  scale p ^ ρ * θ ((scale p)⁻¹ • x - p.2.2)

theorem shellKernel_eq (γ : ℝ) (φ : Plane → ℝ) : shellKernel γ φ = bumpKernel γ φ := rfl

theorem measurable_bumpKernel (ρ : ℝ) {θ : Plane → ℝ} (hθ : Continuous θ) (x : Plane) :
    Measurable (bumpKernel ρ θ x) := by
  unfold bumpKernel
  have h := measurable_scale
  exact (h.pow_const ρ).mul (hθ.measurable.comp
    ((h.inv.smul_const x).sub (measurable_snd.comp measurable_snd)))

theorem scale_mem {n : ℤ} {u : ℝ} (hu : u ∈ Icc (1 / 3 : ℝ) 1) (y : Plane) :
    0 < scale (n, u, y) ∧ (scale (n, u, y))⁻¹ ≤ 3 * (3 : ℝ) ^ (-n) := by
  have hn : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have hu0 : 0 < u := by linarith [hu.1]
  refine ⟨mul_pos hn hu0, ?_⟩
  simp only [scale, mul_inv, zpow_neg]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hn.le)
  rw [inv_le_comm₀ hu0 (by norm_num)]
  linarith [hu.1]

theorem scale_rpow_le {M ρ : ℝ} (hρ : |ρ| ≤ M) {n : ℤ} {u : ℝ} (hu : u ∈ Icc (1 / 3 : ℝ) 1)
    (y : Plane) : (scale (n, u, y) ^ ρ) ^ 2 ≤ (3 : ℝ) ^ (2 * M) * (3 : ℝ) ^ (2 * ρ * n) := by
  have hn : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have hu0 : 0 < u := by linarith [hu.1]
  have h1 : u ^ ρ ≤ (3 : ℝ) ^ M := by
    rcases le_total 0 ρ with h | h
    · exact (Real.rpow_le_one hu0.le hu.2 h).trans
        (Real.one_le_rpow (by norm_num) ((abs_nonneg _).trans hρ))
    · calc u ^ ρ ≤ (1 / 3 : ℝ) ^ ρ := Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1 h
        _ = (3 : ℝ) ^ (-ρ) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
        _ ≤ (3 : ℝ) ^ M := Real.rpow_le_rpow_of_exponent_le (by norm_num) ((neg_le_abs ρ).trans hρ)
  have h2 : ((3 : ℝ) ^ n) ^ ρ = (3 : ℝ) ^ (ρ * n) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), mul_comm]
  simp only [scale]
  rw [Real.mul_rpow hn.le hu0.le, h2, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hu0.le, mul_comm]
  have h3 : u ^ (ρ * (2 : ℕ)) ≤ (3 : ℝ) ^ (2 * M) := by
    rw [Real.rpow_mul hu0.le, mul_comm 2 M, Real.rpow_mul (by norm_num)]
    push_cast
    exact Real.rpow_le_rpow (Real.rpow_nonneg hu0.le _) h1 (by norm_num)
  refine mul_le_mul h3 (le_of_eq ?_) (by positivity) (by positivity)
  congr 1; push_cast; ring

/-- The bounds on one shell: size, increments, and the remainder of the first order. -/
theorem exists_shell_bound {θ : Plane → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) θ) (h2 : HasCompactSupport θ)
    (M : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ρ : ℝ, |ρ| ≤ M → ∀ n : ℤ, ∀ u ∈ Icc (1 / 3 : ℝ) 1, ∀ x y : Plane,
      ∫⁻ w, ENNReal.ofReal (bumpKernel ρ θ x (n, u, w) ^ 2) ≤
        ENNReal.ofReal (A * (3 : ℝ) ^ (2 * ρ * n)) ∧
      ∫⁻ w, ENNReal.ofReal ((bumpKernel ρ θ x (n, u, w) - bumpKernel ρ θ y (n, u, w)) ^ 2) ≤
        ENNReal.ofReal (A * (3 : ℝ) ^ (2 * ρ * n) * min 1 ((3 : ℝ) ^ (-(2 * n)) * ‖x - y‖ ^ 2)) ∧
      ∫⁻ w, ENNReal.ofReal ((bumpKernel ρ θ (x + y) (n, u, w) - bumpKernel ρ θ x (n, u, w) -
          bumpKernel (ρ - 1) (fun z => fderiv ℝ θ z y) x (n, u, w)) ^ 2) ≤
        ENNReal.ofReal (A * (3 : ℝ) ^ (2 * ρ * n) * ((3 : ℝ) ^ (-(4 * n)) * ‖y‖ ^ 4)) := by
  obtain ⟨A, hA, b1, b2, b3⟩ := exists_bump_bound h1 h2
  set K : ℝ := (3 : ℝ) ^ (2 * M) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨81 * K * A, by positivity, fun ρ hρ n u hu x y => ?_⟩
  set s : ℝ := scale (n, u, (0 : Plane)) with hs
  have hsw : ∀ w : Plane, scale (n, u, w) = s := fun w => rfl
  obtain ⟨hs0, hs1⟩ := scale_mem (n := n) hu (0 : Plane)
  rw [← hs] at hs0 hs1
  have hs2 : (s ^ ρ) ^ 2 ≤ K * (3 : ℝ) ^ (2 * ρ * n) := scale_rpow_le hρ hu _
  have hT : (0 : ℝ) < 3 ^ (2 * ρ * n) := by positivity
  have h3 : (0 : ℝ) < 3 ^ (-n) := zpow_pos (by norm_num) _
  have pull : ∀ {G : Plane → ℝ} {B : ℝ}, 0 ≤ B →
      ∫⁻ w, ENNReal.ofReal (G w ^ 2) ≤ ENNReal.ofReal B →
      ∫⁻ w, ENNReal.ofReal ((s ^ ρ * G w) ^ 2) ≤
        ENNReal.ofReal (K * (3 : ℝ) ^ (2 * ρ * n) * B) := by
    intro G B hB h
    simp only [mul_pow, ENNReal.ofReal_mul (sq_nonneg (s ^ ρ))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hs2) h
  have a1 : ∀ z : Plane, ∫⁻ w, ENNReal.ofReal (bumpKernel ρ θ z (n, u, w) ^ 2) ≤
      ENNReal.ofReal (K * (3 : ℝ) ^ (2 * ρ * n) * A) := fun z => by
    simp only [bumpKernel, hsw]
    exact pull hA (b1 _)
  refine ⟨(a1 x).trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_⟩
  · have : 0 ≤ K * (3 : ℝ) ^ (2 * ρ * n) * A := by positivity
    linarith
  · have e : ∀ w, bumpKernel ρ θ x (n, u, w) - bumpKernel ρ θ y (n, u, w) =
        s ^ ρ * (θ (s⁻¹ • x - w) - θ (s⁻¹ • y - w)) := fun w => by
      simp only [bumpKernel, hsw]; ring
    have i1 : ∫⁻ w, ENNReal.ofReal ((θ (s⁻¹ • x - w) - θ (s⁻¹ • y - w)) ^ 2) ≤
        ENNReal.ofReal (81 * A * ((3 : ℝ) ^ (-(2 * n)) * ‖x - y‖ ^ 2)) := by
      refine (b2 _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), mul_pow]
      have : (s⁻¹) ^ 2 ≤ 81 * (3 : ℝ) ^ (-(2 * n)) := by
        calc (s⁻¹) ^ 2 ≤ (3 * (3 : ℝ) ^ (-n)) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hs0.le) hs1 2
          _ = 9 * (3 : ℝ) ^ (-(2 * n)) := by
            rw [mul_pow, show -(2 * n) = -n * 2 by ring, zpow_mul, zpow_ofNat]; norm_num
          _ ≤ _ := by have : (0 : ℝ) < 3 ^ (-(2 * n)) := zpow_pos (by norm_num) _; linarith
      calc A * ((s⁻¹) ^ 2 * ‖x - y‖ ^ 2) ≤ A * (81 * (3 : ℝ) ^ (-(2 * n)) * ‖x - y‖ ^ 2) := by
            gcongr
        _ = _ := by ring
    have i2 : ∫⁻ w, ENNReal.ofReal ((θ (s⁻¹ • x - w) - θ (s⁻¹ • y - w)) ^ 2) ≤
        ENNReal.ofReal (81 * A * 1) := by
      calc _ ≤ ∫⁻ w, (ENNReal.ofReal (2 * θ (s⁻¹ • x - w) ^ 2) +
            ENNReal.ofReal (2 * θ (s⁻¹ • y - w) ^ 2)) := by
            refine lintegral_mono fun w => ?_
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [sq_nonneg (θ (s⁻¹ • x - w) + θ (s⁻¹ • y - w))]
        _ = 2 * (∫⁻ w, ENNReal.ofReal (θ (s⁻¹ • x - w) ^ 2)) +
              2 * (∫⁻ w, ENNReal.ofReal (θ (s⁻¹ • y - w) ^ 2)) := by
            have hm : Measurable fun w => ENNReal.ofReal (2 * θ (s⁻¹ • x - w) ^ 2) := by
              have := h1.continuous; fun_prop
            rw [lintegral_add_left hm]
            have h2' : ∀ t : ℝ, ENNReal.ofReal (2 * t) = 2 * ENNReal.ofReal t := fun t => by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
            simp only [h2']
            rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
        _ ≤ 2 * ENNReal.ofReal A + 2 * ENNReal.ofReal A := 
            add_le_add (mul_le_mul_right (b1 _) _) (mul_le_mul_right (b1 _) _)
        _ = ENNReal.ofReal (4 * A) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    simp only [e]
    have hmin : (0 : ℝ) ≤ min 1 ((3 : ℝ) ^ (-(2 * n)) * ‖x - y‖ ^ 2) := by
      have : (0 : ℝ) < 3 ^ (-(2 * n)) := zpow_pos (by norm_num) _
      exact le_min zero_le_one (by positivity)
    refine (pull (B := 81 * A * min 1 ((3 : ℝ) ^ (-(2 * n)) * ‖x - y‖ ^ 2)) (by positivity)
      ?_).trans (le_of_eq (by congr 1; ring))
    rcases min_cases (1 : ℝ) ((3 : ℝ) ^ (-(2 * n)) * ‖x - y‖ ^ 2) with h | h
    · rw [h.1]; exact i2
    · rw [h.1]; exact i1
  · have e : ∀ w, bumpKernel ρ θ (x + y) (n, u, w) - bumpKernel ρ θ x (n, u, w) -
        bumpKernel (ρ - 1) (fun z => fderiv ℝ θ z y) x (n, u, w) =
        s ^ ρ * (θ (s⁻¹ • x + s⁻¹ • y - w) - θ (s⁻¹ • x - w) -
          fderiv ℝ θ (s⁻¹ • x - w) (s⁻¹ • y)) := fun w => by
      simp only [bumpKernel, hsw, map_smul, smul_eq_mul, smul_add]
      rw [Real.rpow_sub_one hs0.ne']
      ring
    simp only [e]
    refine (pull (B := 81 * A * ((3 : ℝ) ^ (-(4 * n)) * ‖y‖ ^ 4)) ?_ ?_).trans
      (le_of_eq (by congr 1; ring))
    · have : (0 : ℝ) < 3 ^ (-(4 * n)) := zpow_pos (by norm_num) _
      positivity
    refine (b3 _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), mul_pow]
    have : (s⁻¹) ^ 4 ≤ 81 * (3 : ℝ) ^ (-(4 * n)) := by
      calc (s⁻¹) ^ 4 ≤ (3 * (3 : ℝ) ^ (-n)) ^ 4 := pow_le_pow_left₀ (inv_nonneg.2 hs0.le) hs1 4
        _ = 81 * (3 : ℝ) ^ (-(4 * n)) := by
          rw [mul_pow, show -(4 * n) = -n * 4 by ring, zpow_mul, zpow_ofNat]; norm_num
    calc A * ((s⁻¹) ^ 4 * ‖y‖ ^ 4) ≤ A * (81 * (3 : ℝ) ^ (-(4 * n)) * ‖y‖ ^ 4) := by gcongr
      _ = _ := by ring

end PlanarASD.Kernels
