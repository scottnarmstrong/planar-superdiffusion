module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Background.Gauss.Shift
import PlanarASD.Proofs.Gauss.Decay.Centre
import PlanarASD.Proofs.Gauss.Decay.Kernels
import PlanarASD.Proofs.Gauss.Decay.Linear
import PlanarASD.Proofs.Gauss.Decay.LongShells
import PlanarASD.Proofs.Gauss.Shift.BumpSum
import PlanarASD.Proofs.Gauss.Shift.Smooth

/-! # Decay of correlations

Proof of `DecayOfCorrelations.Stmt` (Lemma 4.6), from `KernelIncrement` and `LongShells`. The shells
are separated at a length `3 ^ n` between the radius of the disk and the distance. The long
shells are small in a disk (`longShells_le`). The short shells of the two regions use disjoint parts
of the noise, except for the value at the centre of the second region (`exists_centre`). -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD

namespace Decay

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bound for two nested regions: the long shells `P` and a part of rank one. -/
private theorem sum_sq_le_nested {m n : ℕ} {e : Fin m → H} {e' : Fin n → H}
    (he' : Orthonormal ℝ e') (P : Fin m → H) (q : Fin m → ℝ) (w : H)
    (hdec : ∀ i j, ⟪e i, e' j⟫ = ⟪P i, e' j⟫ - ⟪w, e' j⟫ * q i) {A B : ℝ}
    (hA : ∑ i, ‖P i‖ ^ 2 ≤ A) (hB : ∑ i, q i ^ 2 ≤ B) :
    ∑ i, ∑ j, ⟪e i, e' j⟫ ^ 2 ≤ 2 * A + 2 * (‖w‖ ^ 2 * B) := by
  have bessel : ∀ v : H, ∑ j, ⟪v, e' j⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    intro v
    refine le_trans (le_of_eq ?_) (he'.sum_inner_products_le v (s := Finset.univ))
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hpt : ∀ i j, ⟪e i, e' j⟫ ^ 2 ≤ 2 * ⟪P i, e' j⟫ ^ 2 + 2 * (⟪w, e' j⟫ ^ 2 * q i ^ 2) := by
    intro i j
    rw [hdec]
    nlinarith [sq_nonneg (⟪P i, e' j⟫ + ⟪w, e' j⟫ * q i)]
  calc ∑ i, ∑ j, ⟪e i, e' j⟫ ^ 2
      ≤ ∑ i, ∑ j, (2 * ⟪P i, e' j⟫ ^ 2 + 2 * (⟪w, e' j⟫ ^ 2 * q i ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = 2 * ∑ i, ∑ j, ⟪P i, e' j⟫ ^ 2 + 2 * ((∑ j, ⟪w, e' j⟫ ^ 2) * ∑ i, q i ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
    _ ≤ 2 * A + 2 * (‖w‖ ^ 2 * B) := by
        have h1 : ∑ i, ∑ j, ⟪P i, e' j⟫ ^ 2 ≤ A :=
          (Finset.sum_le_sum fun i _ => bessel (P i)).trans hA
        have h2 : (∑ j, ⟪w, e' j⟫ ^ 2) * ∑ i, q i ^ 2 ≤ ‖w‖ ^ 2 * B :=
          mul_le_mul (bessel w) hB (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
        linarith

/-- The bound for two disks: only the long shells contribute. -/
private theorem sum_sq_le_disks {m n : ℕ} {e : Fin m → H} {e' : Fin n → H} (P : Fin m → H)
    (P' : Fin n → H) (hdec : ∀ i j, ⟪e i, e' j⟫ = ⟪P i, P' j⟫) {A B : ℝ}
    (hA : ∑ i, ‖P i‖ ^ 2 ≤ A) (hB : ∑ j, ‖P' j‖ ^ 2 ≤ B) :
    ∑ i, ∑ j, ⟪e i, e' j⟫ ^ 2 ≤ A * B := by
  have hpt : ∀ i j, ⟪e i, e' j⟫ ^ 2 ≤ ‖P i‖ ^ 2 * ‖P' j‖ ^ 2 := by
    intro i j
    rw [hdec, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  calc ∑ i, ∑ j, ⟪e i, e' j⟫ ^ 2 ≤ ∑ i, ∑ j, ‖P i‖ ^ 2 * ‖P' j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = (∑ i, ‖P i‖ ^ 2) * ∑ j, ‖P' j‖ ^ 2 := (Finset.sum_mul_sum _ _ _ _).symm
    _ ≤ A * B := mul_le_mul hA hB (Finset.sum_nonneg fun j _ => sq_nonneg _)
        ((Finset.sum_nonneg fun i _ => sq_nonneg _).trans hA)

end Abstract

/-- `𝒢_z(K)` is the closed span of the increments of the vectors `gx`. -/
private theorem incSpace_eq {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ} {gx : Plane → NoiseSpace μ}
    (hgx : ∀ x, gx x =ᵐ[noiseMeasure μ] streamKernel γ φ x) (z : Plane) (K : Set Plane) :
    incSpace μ γ φ z K =
      (Submodule.span ℝ ((fun x => gx x - gx z) '' K)).topologicalClosure := by
  have h : ∀ x, ⇑(gx x - gx z) =ᵐ[noiseMeasure μ]
      fun p => streamKernel γ φ x p - streamKernel γ φ z p := by
    intro x
    filter_upwards [Lp.coeFn_sub (gx x) (gx z), hgx x, hgx z] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  unfold incSpace
  congr 2
  ext g
  constructor
  · rintro ⟨x, hx, hg⟩
    exact ⟨x, hx, Lp.ext ((h x).trans hg.symm)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, h x⟩

/-- The two numerical estimates for the powers of the radii. -/
private theorem rpow_bounds {A₀ γ r R : ℝ} (hA : 1 ≤ A₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr : 0 < r)
    (hrR : 10 * r ≤ R) {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ √(r * R) / (4 * A₀))
    (hT2 : √(r * R) / (4 * A₀) < 3 * T) :
    (r / T) ^ (2 * (1 - γ)) ≤ (12 * A₀) ^ 2 * (r / R) ^ min γ (1 - γ) ∧
      R ^ (-(2 * γ)) * T ^ (2 * γ) ≤ (r / R) ^ min γ (1 - γ) ∧ r / (12 * A₀) ≤ T ∧
      2 * A₀ * T ≤ R / 2 := by
  have hR : 0 < R := by linarith
  have hA0 : 0 < A₀ := by linarith
  set t : ℝ := √(r / R) with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (div_pos hr hR)
  have ht2 : t ^ 2 = r / R := Real.sq_sqrt (div_pos hr hR).le
  have ht1 : t ≤ 1 := by
    rw [ht, Real.sqrt_le_one, div_le_one hR]
    linarith
  have hrt : r = R * t ^ 2 := by
    rw [ht2]
    field_simp
  have hsq : √(r * R) = R * t := by
    rw [show r * R = (R * t) ^ 2 by rw [mul_pow, ht2]; field_simp]
    exact Real.sqrt_sq (mul_nonneg hR.le ht0.le)
  rw [hsq] at hT1 hT2
  rw [le_div_iff₀ (by positivity)] at hT1
  rw [div_lt_iff₀ (by positivity)] at hT2
  have hq0 : (0 : ℝ) < r / R := div_pos hr hR
  have hq1 : r / R ≤ 1 := by
    rw [div_le_one hR]
    linarith
  have hsqpow : ∀ a : ℝ, t ^ (2 * a) = (r / R) ^ a := by
    intro a
    rw [Real.rpow_mul ht0.le, Real.rpow_two, ht2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : r / T ≤ 12 * A₀ * t := by
      rw [div_le_iff₀ hT0]
      have h2 : R * t * t ≤ 3 * T * (4 * A₀) * t :=
        mul_le_mul_of_nonneg_right hT2.le ht0.le
      nlinarith
    refine (Real.rpow_le_rpow (div_pos hr hT0).le h1 (by linarith)).trans ?_
    rw [Real.mul_rpow (by positivity) ht0.le, hsqpow]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (min_le_right _ _))
      (Real.rpow_nonneg hq0.le _) (by positivity)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · have h1 : T / R ≤ t := by
      rw [div_le_iff₀ hR]
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * A₀ by linarith) hT0.le]
    have h2 : R ^ (-(2 * γ)) * T ^ (2 * γ) = (T / R) ^ (2 * γ) := by
      rw [Real.div_rpow hT0.le hR.le, Real.rpow_neg hR.le, inv_mul_eq_div]
    rw [h2]
    refine (Real.rpow_le_rpow (div_pos hT0 hR).le h1 (by linarith)).trans ?_
    rw [hsqpow]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (min_le_left _ _)
  · rw [div_le_iff₀ (by positivity)]
    have h1 : r ≤ R * t := by
      rw [hrt]
      nlinarith [mul_le_mul_of_nonneg_left ht1 (mul_nonneg hR.le ht0.le)]
    linarith
  · have h1 : R * t ≤ R := by nlinarith
    linarith

end Decay

open Decay in
/-- Lemma 4.6, from the statements on the kernels and on the long shells. -/
theorem DecayOfCorrelations.proof_of (hKI : KernelIncrement.Stmt) (hLS : LongShells.Stmt) :
    DecayOfCorrelations.Stmt := by
  have hSS : SmoothShift.Stmt := SmoothShift.proof_of hKI
  have hBS : BumpSumNorm.Stmt := BumpSumNorm.proof
  intro φ μ _ hφ hμ b hb
  obtain ⟨R₀, hR₀, hR₀φ⟩ := hφ.hasCompactSupport.exists_pos_le_norm
  set A₀ : ℝ := max R₀ 1 with hA₀
  have hA1 : 1 ≤ A₀ := le_max_right _ _
  have hA0 : 0 < A₀ := by linarith
  have hAφ : ∀ v, A₀ ≤ ‖v‖ → φ v = 0 := fun v hv => hR₀φ v ((le_max_left _ _).trans hv)
  obtain ⟨CKI, hCKI⟩ := hKI φ μ hφ hμ b hb
  obtain ⟨CL, hCL0, hCL⟩ := longShells_le hKI hLS hSS hφ hμ b hb (1 / (12 * A₀)) (by positivity)
  obtain ⟨Cw, hCw0, hCw⟩ := exists_centre hSS hBS hφ hμ b hb
  set Cs : ℝ := max CKI 0 * (1 - (3 : ℝ) ^ (-(2 * b)))⁻¹ with hCs
  have hCs0 : 0 ≤ Cs := by
    have : (3 : ℝ) ^ (-(2 * b)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact mul_nonneg (le_max_right _ _) (inv_nonneg.mpr (by linarith))
  set K : ℝ := 2 * (CL * (12 * A₀) ^ 2) + 2 * (Cw * Cs) + (CL * (12 * A₀) ^ 2) ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨√K, Real.sqrt_pos.mpr hK0, fun γ hγ z y r R hr hrR => ?_⟩
  have hγ0 : 0 < γ := hb.trans_le hγ.1
  have hγ1 : γ < 1 := lt_of_le_of_lt hγ.2 (by linarith)
  have hR : 0 < R := by linarith
  set M : ℝ := min γ (1 - γ) with hM
  have hM0 : 0 < M := lt_min hγ0 (by linarith)
  have htarget : ∀ q : ℝ, 0 ≤ q → (√K * q ^ (M / 2)) ^ 2 = K * q ^ M := by
    intro q hq
    rw [mul_pow, Real.sq_sqrt hK0.le, ← Real.rpow_mul_natCast hq]
    congr 2
    push_cast
    ring
  -- the vectors of the noise space
  have hst : ∀ x, MemLp (streamKernel γ φ x) 2 (noiseMeasure μ) := fun x =>
    (hCKI γ hγ x x).2.1
  set gx : Plane → NoiseSpace μ := fun x => (hst x).toLp _ with hgxd
  have hgx : ∀ x, gx x =ᵐ[noiseMeasure μ] streamKernel γ φ x := fun x => (hst x).coeFn_toLp
  have hsl := fun (n : ℤ) (x : Plane) =>
    memLp_shellsLe (μ := μ) hφ.contDiff.continuous (C := CKI) hb hγ.1 x
      (fun k => ⟨((hCKI γ hγ x x).1 k).1, ((hCKI γ hγ x x).1 k).2.1⟩) n
  set s : ℤ → Plane → NoiseSpace μ := fun n x => (hsl n x).1.toLp _ with hsd
  have hs : ∀ n x, s n x =ᵐ[noiseMeasure μ]
      partKernel (shells (Iic n)) (shellKernel γ φ) x := fun n x => (hsl n x).1.coeFn_toLp
  have hsn : ∀ n x, ‖s n x‖ ^ 2 ≤ Cs * (3 : ℝ) ^ (2 * γ * n) := by
    intro n x
    refine le_trans (le_of_eq ?_) (hsl n x).2
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hs n x] with p hp
    rw [hp, pow_two]
  -- the long and the short shells
  set P : ℤ → NoiseSpace μ →L[ℝ] NoiseSpace μ := fun n =>
    restr (shells (Ioi n)) (measurableSet_shells _) with hPd
  set Q : ℤ → NoiseSpace μ →L[ℝ] NoiseSpace μ := fun n =>
    restr (shells (Ioi n))ᶜ (measurableSet_shells _).compl with hQd
  have hsplit : ∀ n (f g : NoiseSpace μ), ⟪f, g⟫ = ⟪P n f, P n g⟫ + ⟪Q n f, Q n g⟫ :=
    fun n f g => inner_split _ _ f g
  have hQg : ∀ n x, Q n (gx x) = s n x - s n 0 := by
    intro n x
    refine Lp.ext ?_
    filter_upwards [restr_coeFn (shells (Ioi n))ᶜ (measurableSet_shells _).compl (gx x), hgx x,
      Lp.coeFn_sub (s n x) (s n 0), hs n x, hs n 0] with p h1 h2 h3 h4 h5
    rw [hQd]
    simp only [h1, h3, Pi.sub_apply, h4, h5, partKernel]
    by_cases hp : p ∈ shells (Iic n)
    · have : p ∈ (shells (Ioi n))ᶜ := fun h => not_lt.mpr (show p.1 ≤ n from hp) h
      rw [Set.indicator_of_mem this, Set.indicator_of_mem hp, Set.indicator_of_mem hp, h2]
      rfl
    · have : p ∉ (shells (Ioi n))ᶜ := fun h => hp (show p.1 ≤ n from not_lt.mp h)
      rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp,
        sub_zero]
  have hQinc : ∀ n x x', Q n (gx x - gx x') = s n x - s n x' := by
    intro n x x'
    rw [map_sub, hQg, hQg, sub_sub_sub_cancel_right]
  have horth : ∀ n x x', 2 * A₀ * (3 : ℝ) ^ n ≤ ‖x - x'‖ → ⟪s n x, s n x'⟫ = 0 := by
    intro n x x' h
    rw [inner_eq_integral]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hs n x, hs n x', ae_scale_mem hμ] with p h1 h2 h3
    rw [h1, h2]
    exact shellKernel_mul_eq_zero hAφ h hA0.le h3
  have hfar : ∀ x x' : Plane, ∀ d : ℝ, d ≤ ‖z - y‖ → ∀ a a' : ℝ, ‖x - z‖ ≤ a →
      ‖x' - y‖ ≤ a' → d - a - a' ≤ ‖x - x'‖ := by
    intro x x' d hd a a' ha ha'
    have h1 := norm_sub_le_norm_sub_add_norm_sub z x y
    have h2 := norm_sub_le_norm_sub_add_norm_sub x x' y
    rw [norm_sub_rev z x] at h1
    linarith
  constructor
  · intro hzy
    obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (x := √(r * R) / (4 * A₀))
      (div_pos (Real.sqrt_pos.mpr (mul_pos hr hR)) (by positivity)) (show (1 : ℝ) < 3 by norm_num)
    have hT0 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
    have hT2 : √(r * R) / (4 * A₀) < 3 * 3 ^ n := by
      refine hn.2.trans_eq ?_
      rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
    obtain ⟨b1, b2, b3, b4⟩ := rpow_bounds hA1 hγ0 hγ1 hr hrR hT0 hn.1 hT2
    rw [incSpace_eq hgx, incSpace_eq hgx]
    refine hsle_topologicalClosure fun m k e e' he he' hmem hmem' => ?_
    obtain ⟨w, hwn, hw⟩ := hCw γ hγ gx hgx y R hR
    have hsep : ∀ x ∈ Metric.closedBall z r, ∀ x' ∈ (Metric.ball y R)ᶜ,
        ⟪s n x, s n x'⟫ = 0 := by
      intro x hx x' hx'
      refine horth n x x' (le_trans b4 ?_)
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hx'
      have h1 := norm_sub_le_norm_sub_add_norm_sub x' x y
      have h2 := norm_sub_le_norm_sub_add_norm_sub x z y
      rw [norm_sub_rev x' x] at h1
      linarith
    have hz : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr.le
    have hid : ∀ X ∈ Submodule.span ℝ ((fun x => gx x - gx z) '' Metric.closedBall z r),
        ∀ X' ∈ Submodule.span ℝ ((fun x => gx x - gx y) '' (Metric.ball y R)ᶜ),
        ⟪Q n X, Q n X'⟫ = -(⟪w, X'⟫ * ⟪Q n X, s n y⟫) := by
      intro X hX X' hX'
      induction hX' using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨x', hx', rfl⟩ := hv
        have h1 : ⟪w, gx x' - gx y⟫ = 1 := hw x' (by
          rwa [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hx')
        have h2 : ⟪Q n X, s n x'⟫ = 0 := by
          induction hX using Submodule.span_induction with
          | mem u hu =>
            obtain ⟨x, hx, rfl⟩ := hu
            rw [hQinc, inner_sub_left, hsep x hx x' hx', hsep z hz x' hx', sub_zero]
          | zero => simp
          | add a c _ _ ha hc => rw [map_add, inner_add_left, ha, hc, add_zero]
          | smul c a _ ha => rw [map_smul, inner_smul_left, ha, mul_zero]
        rw [h1, one_mul, hQinc, inner_sub_right, h2, zero_sub]
      | zero => simp
      | add a c _ _ ha hc => rw [map_add, inner_add_right, inner_add_right, ha, hc]; ring
      | smul c a _ ha => rw [map_smul, inner_smul_right, inner_smul_right, ha]; ring
    have hdec : ∀ i j, ⟪e i, e' j⟫ = ⟪P n (e i), e' j⟫ - ⟪w, e' j⟫ * ⟪Q n (e i), s n y⟫ := by
      intro i j
      rw [hsplit n (e i) (e' j), hid _ (hmem i) _ (hmem' j), ← sub_eq_add_neg,
        inner_restr_left]
    have hA : ∑ i, ‖P n (e i)‖ ^ 2 ≤ CL * ((12 * A₀) ^ 2 * (r / R) ^ M) := by
      refine (hCL γ hγ gx hgx r n hr ?_ z m e he hmem).trans (mul_le_mul_of_nonneg_left b1 hCL0)
      rwa [one_div_mul_eq_div]
    have hB : ∑ i, ⟪Q n (e i), s n y⟫ ^ 2 ≤ ‖s n y‖ ^ 2 := by
      have h1 : ∀ i, ⟪Q n (e i), s n y⟫ = ⟪e i, Q n (s n y)⟫ := by
        intro i
        rw [hQd]
        exact (inner_restr_left _ _ _ _).symm.trans (inner_restr_right _ _ _ _)
      have h2 : ‖Q n (s n y)‖ ^ 2 ≤ ‖s n y‖ ^ 2 := by
        have h3 := hsplit n (s n y) (s n y)
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq] at h3
        nlinarith [sq_nonneg ‖P n (s n y)‖]
      refine le_trans ?_ h2
      refine le_trans (le_of_eq ?_) (he.sum_inner_products_le (Q n (s n y)) (s := Finset.univ))
      exact Finset.sum_congr rfl fun i _ => by rw [h1, Real.norm_eq_abs, sq_abs]
    refine (sum_sq_le_nested he' _ _ w hdec hA hB).trans ?_
    rw [htarget _ (div_pos hr hR).le]
    have hwB : ‖w‖ ^ 2 * ‖s n y‖ ^ 2 ≤ Cw * Cs * (r / R) ^ M := by
      have h1 := mul_le_mul hwn (hsn n y) (sq_nonneg _)
        (mul_nonneg hCw0 (Real.rpow_nonneg hR.le _))
      have h2 : (3 : ℝ) ^ (2 * γ * n) = ((3 : ℝ) ^ n) ^ (2 * γ) := by
        rw [← Real.rpow_intCast 3 n, ← Real.rpow_mul (by norm_num), mul_comm]
      refine h1.trans ?_
      rw [h2, mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left b2 (mul_nonneg hCw0 hCs0)
    have hq : (0 : ℝ) ≤ (r / R) ^ M := Real.rpow_nonneg (div_pos hr hR).le _
    have hsq := mul_nonneg (sq_nonneg (CL * (12 * A₀) ^ 2)) hq
    rw [hK]
    nlinarith
  · intro t ht htR hzy
    obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (x := R / (4 * A₀))
      (div_pos hR (by positivity)) (show (1 : ℝ) < 3 by norm_num)
    have hT0 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
    have hT2 : R / (4 * A₀) < 3 * 3 ^ n := by
      refine hn.2.trans_eq ?_
      rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
    have hT1 := hn.1
    rw [le_div_iff₀ (by positivity)] at hT1
    rw [div_lt_iff₀ (by positivity)] at hT2
    have hc : ∀ a : ℝ, 10 * a ≤ R → 1 / (12 * A₀) * a ≤ (3 : ℝ) ^ n := by
      intro a ha
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have hratio : ∀ a : ℝ, 0 < a → a / (3 : ℝ) ^ n ≤ 12 * A₀ * (a / R) := by
      intro a ha
      rw [← mul_div_assoc, div_le_div_iff₀ hT0 hR]
      nlinarith [mul_le_mul_of_nonneg_left hT2.le ha.le]
    rw [incSpace_eq hgx, incSpace_eq hgx]
    refine hsle_topologicalClosure fun m k e e' he he' hmem hmem' => ?_
    have hsep : ∀ x ∈ Metric.closedBall z r, ∀ x' ∈ Metric.closedBall y t,
        ⟪s n x, s n x'⟫ = 0 := by
      intro x hx x' hx'
      rw [Metric.mem_closedBall, dist_eq_norm] at hx hx'
      refine horth n x x' (le_trans ?_ (hfar x x' R hzy.ge r t hx hx'))
      linarith
    have hz : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr.le
    have hy : y ∈ Metric.closedBall y t := Metric.mem_closedBall_self ht.le
    have hid : ∀ X ∈ Submodule.span ℝ ((fun x => gx x - gx z) '' Metric.closedBall z r),
        ∀ X' ∈ Submodule.span ℝ ((fun x => gx x - gx y) '' Metric.closedBall y t),
        ⟪Q n X, Q n X'⟫ = 0 := by
      intro X hX X' hX'
      induction hX' using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨x', hx', rfl⟩ := hv
        induction hX using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨x, hx, rfl⟩ := hu
          rw [hQinc, hQinc, inner_sub_left, inner_sub_right, inner_sub_right, hsep x hx x' hx',
            hsep x hx y hy, hsep z hz x' hx', hsep z hz y hy]
          ring
        | zero => simp
        | add a c _ _ ha hc => rw [map_add, inner_add_left, ha, hc, add_zero]
        | smul c a _ ha => rw [map_smul, inner_smul_left, ha, mul_zero]
      | zero => simp
      | add a c _ _ ha hc => rw [map_add, inner_add_right, ha, hc, add_zero]
      | smul c a _ ha => rw [map_smul, inner_smul_right, ha, mul_zero]
    have hdec : ∀ i j, ⟪e i, e' j⟫ = ⟪P n (e i), P n (e' j)⟫ := by
      intro i j
      rw [hsplit n (e i) (e' j), hid _ (hmem i) _ (hmem' j), add_zero]
    have hA := hCL γ hγ gx hgx r n hr (hc r hrR) z m e he hmem
    have hB := hCL γ hγ gx hgx t n ht (hc t htR) y k e' he' hmem'
    refine (sum_sq_le_disks _ _ hdec hA hB).trans ?_
    set q : ℝ := r * t / R ^ 2 with hq
    have hq0 : 0 < q := div_pos (mul_pos hr ht) (pow_pos hR 2)
    have hq1 : q ≤ 1 := by
      rw [hq, div_le_one (pow_pos hR 2), pow_two]
      exact mul_le_mul (by linarith) (by linarith) ht.le hR.le
    rw [htarget _ hq0.le]
    have hprod : (r / (3 : ℝ) ^ n) ^ (2 * (1 - γ)) * (t / (3 : ℝ) ^ n) ^ (2 * (1 - γ)) ≤
        (12 * A₀) ^ 4 * q ^ M := by
      rw [← Real.mul_rpow (div_pos hr hT0).le (div_pos ht hT0).le]
      have h1 : r / (3 : ℝ) ^ n * (t / 3 ^ n) ≤ (12 * A₀) ^ 2 * q := by
        refine (mul_le_mul (hratio r hr) (hratio t ht) (div_pos ht hT0).le
          (by positivity)).trans_eq ?_
        rw [hq]
        ring
      refine (Real.rpow_le_rpow (mul_pos (div_pos hr hT0) (div_pos ht hT0)).le h1
        (by linarith)).trans ?_
      rw [Real.mul_rpow (by positivity) hq0.le]
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_ge hq0 hq1
        ((min_le_right _ _).trans (by linarith))) (Real.rpow_nonneg hq0.le _) (by positivity)
      rw [show (12 * A₀) ^ 4 = ((12 * A₀) ^ 2) ^ (2 : ℝ) by rw [Real.rpow_two]; ring]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith)) (by linarith)
    have h1 : CL * (r / (3 : ℝ) ^ n) ^ (2 * (1 - γ)) *
        (CL * (t / (3 : ℝ) ^ n) ^ (2 * (1 - γ))) ≤ (CL * (12 * A₀) ^ 2) ^ 2 * q ^ M := by
      have := mul_le_mul_of_nonneg_left hprod (sq_nonneg CL)
      refine le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq0.le _))
    have h2 : 0 ≤ CL * (12 * A₀) ^ 2 := by positivity
    have h3 : 0 ≤ Cw * Cs := mul_nonneg hCw0 hCs0
    rw [hK]
    linarith

end PlanarASD
