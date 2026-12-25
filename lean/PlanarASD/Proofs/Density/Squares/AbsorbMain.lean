module

public import PlanarASD.Statements.Density.LargeSquares
import PlanarASD.Proofs.Density.Squares.Absorb
import PlanarASD.Proofs.Density.Squares.AbsorbShort
import PlanarASD.Proofs.Density.Squares.AbsorbTest
import PlanarASD.Proofs.Density.Squares.AbsorbArith
import PlanarASD.Proofs.Density.Squares.Cells
import PlanarASD.Proofs.Density.Squares.CutOff
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.Inverse.AssemblySources

/-! Lemma 12.7: the conclusion of the proof. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD

open Squares

/-- **Lemma 12.7**. -/
theorem ExitAbsorb.proof : ExitAbsorb.Stmt := by
  intro γ hγ σ hσ δ hδ
  obtain ⟨Cg, hCg, hSG⟩ := SourceGrad.proof
  obtain ⟨Co, hCo, hSO⟩ := SourceOsc.proof
  obtain ⟨K1, K2, hK1, hK2, hcut⟩ := exists_cutField_bounds
  have hγ0 : 0 < γ := hγ.1
  have h1γ : 0 < 1 - γ := by linarith [hγ.2]
  set G1 := (1 - (3 : ℝ) ^ (-(3 * (1 - γ) / 4)))⁻¹ with hG1
  set G2 := (1 - (3 : ℝ) ^ (-(γ / 4)))⁻¹ with hG2
  have hGpos : ∀ β : ℝ, 0 < β → 0 < (1 - (3 : ℝ) ^ (-β))⁻¹ := fun β hβ => by
    have : (3 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact inv_pos.2 (by linarith)
  have hG10 : 0 < G1 := hGpos _ (by positivity)
  have hG20 : 0 < G2 := hGpos _ (by positivity)
  set Ko := 6 * K1 + K2 with hKo
  have hKo0 : 0 < Ko := by positivity
  set B1 := √2 * K1 * Cg + 6 * G2 * Ko * Cg with hB1
  set B2 := 6 * √2 * G1 * K1 * Cg * Co + 1 with hB2
  set B4 := 3 * (24 + 64 * B2 ^ 2 / δ ^ 2) with hB4
  have hδ0 : 0 < δ := hδ.1
  have hB10 : 0 < B1 := by positivity
  have hB20 : 0 < B2 := by positivity
  have hB40 : 0 < B4 := by positivity
  refine ⟨2 * (2 * K1 + 2 * B1) ^ 2 / δ + 2 * K1 * B4, by positivity, ?_⟩
  intro ν hν H hH m hm ψ Y A hconst w p hw ρ ρ' hρ hρρ' hρm
  obtain ⟨hA, hsq⟩ := hconst
  have hν0 : 0 < ν := hν.1
  have hH0 : 0 < H := by linarith
  have hA0 : 0 < A := by linarith
  -- the lengths
  set Δ := ρ' - ρ with hΔ
  have hΔ0 : 0 < Δ := by linarith
  set d := Δ / 2 with hd
  have hd0 : 0 < d := by positivity
  set a := ρ + d with haa
  have ha0 : 0 < a := by positivity
  have ham : a < m := by
    have : a < ρ' := by rw [haa, hd, hΔ]; linarith
    linarith
  obtain ⟨j0, hq1, hq2⟩ := exists_triadic_le (x := min 1 (d / 4))
    (lt_min one_pos (by positivity))
  set q : ℝ := ((3 : ℝ) ^ j0)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  set τ := δ * d / (4 * B2 * A ^ 5 * H) with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨js, hs1, hs2⟩ := exists_triadic_le (x := min q (τ ^ 2)) (lt_min hq0 (by positivity))
  set s : ℝ := ((3 : ℝ) ^ js)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hsq_le : s ≤ q := hs1.trans (min_le_left _ _)
  have hsτ : s ≤ τ ^ 2 := hs1.trans (min_le_right _ _)
  have hq_le1 : q ≤ 1 := hq1.trans (min_le_left _ _)
  have hqd : q ≤ d / 4 := hq1.trans (min_le_right _ _)
  have hs_le1 : s ≤ 1 := hsq_le.trans hq_le1
  have hjs : j0 ≤ js := by
    have h := inv_anti₀ hs0 hsq_le
    rw [hq, hs, inv_inv, inv_inv] at h
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h
  -- the square `U`
  set M := ⌈a / q⌉₊ with hM
  have hM0 : 0 < M := Nat.ceil_pos.2 (div_pos ha0 hq0)
  set R : ℝ := q * M with hR
  have haR : a ≤ R := by
    have := Nat.le_ceil (a / q)
    rwa [div_le_iff₀ hq0, ← hM, mul_comm] at this
  have hRρ' : R < ρ' := by
    have h1 := Nat.ceil_lt_add_one (div_pos ha0 hq0).le
    rw [← hM] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hq0
    rw [mul_add, mul_div_cancel₀ _ hq0.ne', mul_one, ← hR] at h2
    have : a + d / 4 < ρ' := by rw [haa, hd, hΔ]; linarith
    linarith
  have hRm : R ≤ m := hRρ'.le.trans hρm
  have hR0 : 0 < R := ha0.trans_le haR
  set N := 2 * M * 3 ^ (js - j0) with hN
  have hN0 : 0 < N := by positivity
  have hsplit3 : (3 : ℝ) ^ js = 3 ^ j0 * 3 ^ (js - j0) := by
    rw [← pow_add, Nat.add_sub_cancel' hjs]
  have hNs : 2 * R / (N : ℝ) = s := by
    have hM' : (M : ℝ) ≠ 0 := by positivity
    rw [hN, hR, hq, hs, hsplit3]
    push_cast
    field_simp
  have hside : ∀ i, subSide (2 * R) N i = 1 / 3 ^ (js + i) := fun i => by
    rw [subSide, hNs, hs, pow_add, one_div, mul_inv, div_eq_mul_inv]
  set U := openSquare (0 : Plane) (2 * R) with hU
  set Λm := openSquare (0 : Plane) (2 * m) with hΛm
  have hUΛ : U ⊆ Λm := fun x hx i => (hx i).trans_le (by linarith)
  have hΛo : IsOpen Λm := InverseAsm.isOpen_openSquare _ _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hΛfin : IsFiniteMeasure (volume.restrict Λm) :=
    InverseAsm.isFiniteMeasure_square 0 (by linarith)
  have h2R : (0 : ℝ) < 2 * R := by positivity
  have hmesh0 : ∀ k : Fin 2 → Fin N, ∃ n, subCentre 0 (2 * R) N k = meshCentre (2 * R / N) n := by
    intro k
    refine ⟨fun c => (k c : ℤ) - (M * 3 ^ (js - j0) : ℕ), ?_⟩
    ext c
    rw [subCentre_apply']
    simp only [meshCentre, PiLp.zero_apply]
    have e : R = (M * 3 ^ (js - j0) : ℕ) * (2 * R / N) := by
      have hM' : (M : ℝ) ≠ 0 := by positivity
      rw [hN]
      push_cast
      field_simp
    push_cast at e ⊢
    linear_combination -e
  -- the functions
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hwL : MemLp w 2 (volume.restrict Λm) := hw.memLp
  have hpL : MemLp p 2 (volume.restrict Λm) := hw.gradMemLp
  have hwU : MemLp w 2 (volume.restrict U) := hwL.mono_measure (Measure.restrict_mono hUΛ le_rfl)
  have hpU : MemLp p 2 (volume.restrict U) := hpL.mono_measure (Measure.restrict_mono hUΛ le_rfl)
  set e : Plane → ℝ := fun x => H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2 with he
  have he0 : ∀ x, 0 ≤ e x := fun x => by positivity
  have hwi : Integrable (fun x => w x ^ 2) (volume.restrict Λm) := hwL.integrable_sq
  have hpi : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict Λm) :=
    hpL.integrable_norm_pow two_ne_zero
  have hei : Integrable e (volume.restrict Λm) := (hwi.const_mul _).add (hpi.const_mul _)
  -- the cut-off and the stream
  set V := cutField a d with hV
  have hVb : ∀ x, ‖V x‖ ≤ K1 / d := (hcut a d hd0).1
  have hVc : Continuous V := continuous_cutField a d hd0
  have hVU : ∀ x, x ∉ U → V x = 0 := by
    intro x hx
    obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [PiLp.zero_apply, sub_zero, not_lt] at hi
    exact cutField_eq_zero hd0 (i := i) (by linarith)
  set k0 : Fin 2 → ℤ := fun _ => 0 with hk0
  have hk0m : meshSquare 1 k0 ⊆ closedSquare 0 (2 * m) := by
    intro x hx i
    have h := mem_meshSquare.1 hx i
    simp only [hk0, Int.cast_zero, mul_zero, one_mul, zero_add] at h
    rw [PiLp.zero_apply, sub_zero, abs_le]
    constructor <;> linarith [h.1, h.2, hm1]
  set k : Plane → ℝ := fun x => ψ x - Y js x with hk
  have hkc : ContDiff ℝ 1 k := (hsq k0 hk0m).2.contDiff js
  set Ys : Plane → ℝ := Y js with hYs
  have hYsc : Continuous Ys := by
    have h1 : Continuous fun x => ψ x - (ψ x - Y js x) := ψ.continuous.sub hkc.continuous
    simpa only [sub_sub_cancel] using h1
  have hgk : ∀ x ∈ U, ‖∇ k x‖ ≤ A / s := by
    intro x hx
    have hxm : x ∈ closedSquare (0 : Plane) (2 * m) := fun i => ((hUΛ hx) i).le
    obtain ⟨k1, hk1, hxk⟩ := exists_unit_mem hm hxm
    refine ((hsq k1 hk1).2.smooth js x hxk).trans ?_
    rw [hs, div_inv_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hA0.le
    have h1 : 1 - γ + localGap γ ≤ 1 := by
      have h2 : localGap γ ≤ γ / 8 := by rw [localGap]; gcongr; exact min_le_left _ _
      linarith
    have := Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ) ^ js)
      (one_le_pow₀ (by norm_num)) h1
    rwa [Real.rpow_one] at this
  set E := exitEnergy H⁻¹ ν w p (openSquare 0 (2 * ρ')) with hE
  set W := ∫ x in U, w x ^ 2 with hW
  have hE0 : 0 ≤ E := integral_nonneg he0
  have hW0 : 0 ≤ W := integral_nonneg fun x => sq_nonneg _
  have hρ'Λ : openSquare (0 : Plane) (2 * ρ') ⊆ Λm := fun x hx i => (hx i).trans_le (by linarith)
  have hUρ' : U ⊆ openSquare (0 : Plane) (2 * ρ') := fun x hx i => (hx i).trans_le (by linarith)
  have heU : IntegrableOn e U := hei.mono_measure (Measure.restrict_mono hUΛ le_rfl)
  have hUE : ∫ x in U, e x ≤ E :=
    setIntegral_mono_set (hei.mono_measure (Measure.restrict_mono hρ'Λ le_rfl))
      (.of_forall he0) (.of_forall hUρ')
  have hpE : ν * ∫ x in U, ‖p x‖ ^ 2 ≤ E := by
    refine le_trans ?_ hUE
    rw [← integral_const_mul]
    refine integral_mono ((hpU.integrable_norm_pow two_ne_zero).const_mul _) heU fun x => ?_
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 hH0.le) (sq_nonneg _))
  have hshort := absorb_short hCg hCo hSG hSO (s := s) (R := R) (E := E) hγ hσ hν0 hH hA hd0
    hK1 hK2 (N := N) (js := js) hm ψ Y hsq w p hw V hVc hVb (hcut a d hd0).2 hs (by linarith)
    h2R hRm hN0 hside hmesh0 hUE
  -- the test with `χ² w`
  obtain ⟨hidentity, i4⟩ := absorb_test hd0 ha0.le ham ψ w p hw k Ys hkc hYsc
    (fun x => by simp only [hk, hYs, sub_add_cancel])
  set G : Plane → Plane := fun x => (Ys x * w x) • rot (V x) with hG
  have hU0 : ∀ f : Plane → ℝ, (∀ x, x ∉ U → f x = 0) → ∫ x in Λm, f x = ∫ x in U, f x :=
    fun f hf => setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (InverseAsm.measurableSet_openSquare _ _) hUΛ fun x hx => hf x hx.2
  have hrot0 : rot (0 : Plane) = 0 := by simpa using Resolvent.rot_smul 0 0
  have hT1 : |2 * ν * ∫ x in Λm, w x * ⟪p x, V x⟫| ≤ 2 * K1 / d * (√W * √E) := by
    rw [hU0 _ fun x hx => by rw [hVU x hx, inner_zero_right, mul_zero]]
    refine (absorb_T1 hwU hpU hVc hVb hν0 hν.2 hpE).trans_eq ?_
    rw [← hW]; ring
  have hT2 : |∫ x in Λm, w x ^ 2 * ⟪∇ k x, rot (V x)⟫| ≤ A * K1 / (d * s) * W := by
    rw [hU0 _ fun x hx => by rw [hVU x hx, hrot0, inner_zero_right, mul_zero]]
    refine (absorb_T2 (InverseAsm.measurableSet_openSquare _ _) hwU hgk
      hVb (by positivity)).trans_eq ?_
    rw [← hW]
    field_simp
  have hT3 : ∫ x in Λm, ⟪G x, p x⟫ = ∫ x in U, ⟪G x, p x⟫ :=
    hU0 _ fun x hx => by
      simp only [hG]
      rw [hVU x hx, hrot0, smul_zero, inner_zero_left]
  rw [← hT3] at hshort
  -- the conclusion
  have hEρ : exitEnergy H⁻¹ ν w p (openSquare 0 (2 * ρ)) ≤
      ∫ x in Λm, cutOff a d x ^ 2 * e x := by
    have hsub : openSquare (0 : Plane) (2 * ρ) ⊆ Λm := fun x hx i =>
      (hx i).trans_le (by linarith)
    have e1 : ∫ x in openSquare (0 : Plane) (2 * ρ), e x =
        ∫ x in openSquare (0 : Plane) (2 * ρ), cutOff a d x ^ 2 * e x := by
      refine setIntegral_congr_fun (InverseAsm.measurableSet_openSquare _ _) fun x hx => ?_
      have h1 : cutOff a d x = 1 := by
        refine cutOff_eq_one hd0 fun i => ?_
        have := hx i
        rw [PiLp.zero_apply, sub_zero] at this
        rw [haa, add_sub_cancel_right]
        linarith
      simp only [h1, one_pow, one_mul]
    change ∫ x in openSquare (0 : Plane) (2 * ρ), e x ≤ _
    rw [e1]
    exact setIntegral_mono_set i4 (.of_forall fun x => mul_nonneg (sq_nonneg _) (he0 x))
      (.of_forall hsub)
  have hsτ' : √s ≤ τ := by
    rw [← Real.sqrt_sq hτ0.le]
    exact Real.sqrt_le_sqrt hsτ
  have hsinv : s⁻¹ ≤ B4 * A ^ 10 * (1 + H / Δ) ^ 2 :=
    absorb_scale hH hΔ0 hd hA hδ0 hB20 hq hτ hs hq2 hs2
  have hWρ' : W ≤ ∫ x in openSquare (0 : Plane) (2 * ρ'), w x ^ 2 :=
    setIntegral_mono_set (hwi.mono_measure (Measure.restrict_mono hρ'Λ le_rfl))
      (.of_forall fun x => sq_nonneg _) (.of_forall hUρ')
  exact absorb_final hH hΔ0 hd hA hδ0 hK1 hB10 hB20 hs0 hE0 hW0 hWρ'
    (hEρ.trans_eq hidentity) hT1 hT2 hshort hsτ' hsinv

end PlanarASD
