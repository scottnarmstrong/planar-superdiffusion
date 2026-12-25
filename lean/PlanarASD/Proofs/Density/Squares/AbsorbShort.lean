module

public import PlanarASD.Defs.LocalConstants
public import PlanarASD.Defs.Cost
public import PlanarASD.Proofs.Density.Squares.Cells
import PlanarASD.Proofs.Density.Squares.Absorb
import PlanarASD.Proofs.Density.Squares.AbsorbCell
import PlanarASD.Proofs.Density.Squares.AbsorbSeries
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.Inverse.AssemblySources

/-! Lemma 12.7: the term of the short shells, (12.20), in the square `U` of side `2R`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Squares

/-- (12.20): the pairing of the short part of the stream with `∇w`. -/
theorem absorb_short {Cg Co : ℝ} (hCg : 0 < Cg) (hCo : 0 < Co)
    (hSG : ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ f : Plane → ℝ,
      ContinuousOn ψ (closedSquare z l) → MemLp f 2 (volume.restrict (openSquare z l)) →
      ∀ (u : Plane → ℝ) (p : Plane → Plane), IsWeakSolution (openSquare z l) ν ψ f u p →
        ‖⨍ x in openSquare z l, p x‖ ≤
          Cg * √(coarseNorm (openSquare z l) ν ψ) * √(ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2) +
          Cg * √(coarseNorm (openSquare z l) ν ψ) * l * cellSumB z l ν ψ *
            √(⨍ x in openSquare z l, f x ^ 2))
    (hSO : ∀ (z : Plane) (l ν : ℝ), 0 < l → 0 < ν → ∀ ψ f : Plane → ℝ,
      ContinuousOn ψ (closedSquare z l) → MemLp f 2 (volume.restrict (openSquare z l)) →
      ∀ (u : Plane → ℝ) (p : Plane → Plane), IsWeakSolution (openSquare z l) ν ψ f u p →
        √(⨍ x in openSquare z l, (u x - ⨍ y in openSquare z l, u y) ^ 2) ≤
          Co * l * cellSumK z l ν ψ * √(ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2) +
          Co * l ^ 2 * cellSumK z l ν ψ ^ 2 * √(⨍ x in openSquare z l, f x ^ 2))
    {γ σ ν H A d K1 K2 s R E : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioc 0 γ) (hν0 : 0 < ν)
    (hH : 1 ≤ H) (hA : 1 ≤ A) (hd0 : 0 < d) (hK1 : 0 < K1) (hK2 : 0 < K2)
    {m N js : ℕ} (hm : 1 ≤ m) (ψ : C(Plane, ℝ)) (Y : ℕ → Plane → ℝ)
    (hsq : ∀ k : Fin 2 → ℤ, meshSquare 1 k ⊆ closedSquare 0 (2 * m) →
      localBound ν H σ (localGap γ) (meshCentre 1 k) ψ ≤ ENNReal.ofReal A ∧
        IsSplitBound γ (localGap γ) A (meshCentre 1 k) ψ Y)
    (w : Plane → ℝ) (p : Plane → Plane)
    (hw : IsWeakSolution (openSquare 0 (2 * m)) ν ψ (fun x => -(H⁻¹ * w x)) w p)
    (V : Plane → Plane) (hVc : Continuous V) (hVb : ∀ x, ‖V x‖ ≤ K1 / d)
    (hVl : ∀ x y, ‖V x - V y‖ ≤ K2 / d ^ 2 * ‖x - y‖)
    (hs : s = ((3 : ℝ) ^ js)⁻¹) (hsd : s ≤ d) (h2R : 0 < 2 * R) (hRm : R ≤ m) (hN0 : 0 < N)
    (hside : ∀ i, subSide (2 * R) N i = 1 / 3 ^ (js + i))
    (hmesh0 : ∀ k : Fin 2 → Fin N, ∃ n, subCentre 0 (2 * R) N k = meshCentre (2 * R / N) n)
    (hUE : ∫ x in openSquare 0 (2 * R), (H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2) ≤ E) :
    |∫ x in openSquare 0 (2 * R), ⟪(Y js x * w x) • rot (V x), p x⟫| ≤
      (√2 * K1 * Cg + 6 * (1 - (3 : ℝ) ^ (-(γ / 4)))⁻¹ * (6 * K1 + K2) * Cg) * A ^ 5 * √H / d *
          (√(∫ x in openSquare 0 (2 * R), w x ^ 2) * √E) +
        (6 * √2 * (1 - (3 : ℝ) ^ (-(3 * (1 - γ) / 4)))⁻¹ * K1 * Cg * Co + 1) * A ^ 5 * H / d *
          √s * E := by
  have hA0 : 0 < A := by linarith
  have hH0 : 0 < H := by linarith
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs_le1 : s ≤ 1 := by rw [hs]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  set ζ := localGap γ with hζ
  have hγ0 : 0 < γ := hγ.1
  have h1γ : 0 < 1 - γ := by linarith [hγ.2]
  have hζ0 : 0 < ζ := by
    rw [hζ, localGap]
    have : 0 < min γ (1 - γ) := lt_min hγ0 h1γ
    positivity
  have hζγ : ζ ≤ γ / 8 := by
    rw [hζ, localGap]; gcongr; exact min_le_left _ _
  have hζ1 : ζ ≤ (1 - γ) / 8 := by
    rw [hζ, localGap]; gcongr; exact min_le_right _ _
  set α := σ / 2 + ζ with hαd
  have hα0 : 0 < α := by have := hσ.1; positivity
  have hα1 : α < 1 := by linarith [hσ.2, hγ.2]
  set b1 := 1 - 2 * α with hb1
  set b2 := γ - ζ - α with hb2
  set β1 := 3 * (1 - γ) / 4 with hβ1
  set β2 := γ / 4 with hβ2
  have hβ10 : 0 < β1 := by positivity
  have hβ20 : 0 < β2 := by positivity
  have hb1β : β1 ≤ b1 := by rw [hβ1, hb1, hαd]; linarith [hσ.2]
  have hb2β : β2 ≤ b2 := by rw [hβ2, hb2, hαd]; linarith [hσ.2]
  have hb10 : 0 < b1 := hβ10.trans_le hb1β
  have hb20 : 0 < b2 := hβ20.trans_le hb2β
  set G1 := (1 - (3 : ℝ) ^ (-(3 * (1 - γ) / 4)))⁻¹ with hG1
  set G2 := (1 - (3 : ℝ) ^ (-(γ / 4)))⁻¹ with hG2
  have hGpos : ∀ β : ℝ, 0 < β → 0 < (1 - (3 : ℝ) ^ (-β))⁻¹ := fun β hβ => by
    have : (3 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact inv_pos.2 (by linarith)
  have hG10 : 0 < G1 := hGpos _ (by have := hγ.2; positivity)
  have hG20 : 0 < G2 := hGpos _ (by have := hγ.1; positivity)
  set Ko := 6 * K1 + K2 with hKo
  have hKo0 : 0 < Ko := by positivity
  set B1 := √2 * K1 * Cg + 6 * G2 * Ko * Cg with hB1
  set B2 := 6 * √2 * G1 * K1 * Cg * Co + 1 with hB2
  have hB10 : 0 < B1 := by positivity
  have hB20 : 0 < B2 := by positivity
  set U := openSquare (0 : Plane) (2 * R) with hU
  set Λm := openSquare (0 : Plane) (2 * m) with hΛm
  have hUΛ : U ⊆ Λm := fun x hx i => (hx i).trans_le (by linarith)
  have hwL : MemLp w 2 (volume.restrict Λm) := hw.memLp
  have hpL : MemLp p 2 (volume.restrict Λm) := hw.gradMemLp
  have hwU : MemLp w 2 (volume.restrict U) := hwL.mono_measure (Measure.restrict_mono hUΛ le_rfl)
  have hpU : MemLp p 2 (volume.restrict U) := hpL.mono_measure (Measure.restrict_mono hUΛ le_rfl)
  set e : Plane → ℝ := fun x => H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2 with he
  have he0 : ∀ x, 0 ≤ e x := fun x =>
    add_nonneg (mul_nonneg (inv_nonneg.2 hH0.le) (sq_nonneg _))
      (mul_nonneg hν0.le (sq_nonneg _))
  have heU : IntegrableOn e U :=
    (hwU.integrable_sq.const_mul _).add ((hpU.integrable_norm_pow two_ne_zero).const_mul _)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set k0 : Fin 2 → ℤ := fun _ => 0 with hk0
  have hk0m : meshSquare 1 k0 ⊆ closedSquare 0 (2 * m) := by
    intro x hx i
    have h := mem_meshSquare.1 hx i
    simp only [hk0, Int.cast_zero, mul_zero, one_mul, zero_add] at h
    rw [PiLp.zero_apply, sub_zero, abs_le]
    constructor <;> linarith [h.1, h.2, hm1]
  have hkc : ContDiff ℝ 1 fun x => ψ x - Y js x := (hsq k0 hk0m).2.contDiff js
  set Ys : Plane → ℝ := Y js with hYs
  have hYsc : Continuous Ys := by
    have h1 : Continuous fun x => ψ x - (ψ x - Y js x) := ψ.continuous.sub hkc.continuous
    simpa only [sub_sub_cancel] using h1
  set sg : ℝ := ((3 : ℝ) ^ js) ^ (-(γ - ζ)) with hsg
  have hsg0 : 0 < sg := Real.rpow_pos_of_pos (by positivity) _
  -- bounds in the square `U`
  have hYsm : ∀ x ∈ U, |Ys x| ≤ A * sg := by
    intro x hx
    have hxm : x ∈ closedSquare (0 : Plane) (2 * m) := fun i => ((hUΛ hx) i).le
    obtain ⟨k1, hk1, hxk⟩ := exists_unit_mem hm hxm
    exact (hsq k1 hk1).2.small js x hxk
  set G : Plane → Plane := fun x => (Ys x * w x) • rot (V x) with hG
  have hGm : MemLp G 2 (volume.restrict U) := by
    have hm' : AEStronglyMeasurable G (volume.restrict U) :=
      (hYsc.aestronglyMeasurable.mul hwU.aestronglyMeasurable).smul
        (Resolvent.continuous_rot.comp hVc).aestronglyMeasurable
    refine MemLp.of_le_mul (g := w) (c := A * sg * (K1 / d)) hwU hm' ?_
    filter_upwards [ae_restrict_mem (InverseAsm.measurableSet_openSquare _ _)] with x hx
    have h1 : ‖G x‖ = |Ys x| * |w x| * ‖V x‖ := by
      rw [hG]; simp only [norm_smul, norm_mul, Resolvent.norm_rot, Real.norm_eq_abs]
    rw [h1, Real.norm_eq_abs]
    calc |Ys x| * |w x| * ‖V x‖ ≤ (A * sg) * |w x| * (K1 / d) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hYsm x hx) (abs_nonneg _)) (hVb x)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  set W := ∫ x in U, w x ^ 2 with hW
  have hE0 : 0 ≤ E := le_trans (integral_nonneg he0) hUE
  have hW0 : 0 ≤ W := integral_nonneg fun x => sq_nonneg _
  -- the term of the short shells, (12.20)
  have hC10 : 0 ≤ K1 * A * sg / d := by positivity
  have hGnorm : √(∫ x in U, ‖G x‖ ^ 2) ≤ K1 * A * sg / d * √W := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hC10 (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hW0, hW, ← integral_const_mul]
    refine setIntegral_mono_on (hGm.integrable_norm_pow two_ne_zero) (hwU.integrable_sq.const_mul _)
      (InverseAsm.measurableSet_openSquare _ _) fun x hx => ?_
    have h1 : ‖G x‖ ≤ K1 * A * sg / d * |w x| := by
      have h2 : ‖G x‖ = |Ys x| * |w x| * ‖V x‖ := by
        rw [hG]; simp only [norm_smul, norm_mul, Resolvent.norm_rot, Real.norm_eq_abs]
      rw [h2]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (hYsm x hx) (abs_nonneg _)) (hVb x)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    rw [mul_pow, sq_abs]
  set M1 := 2 * Cg ^ 2 * A ^ 4 * H with hM1
  set M2 := 2 * Co ^ 2 * A ^ 4 * H with hM2
  have hM10 : 0 ≤ M1 := by positivity
  have hM20 : 0 ≤ M2 := by positivity
  have hseries := absorb_series (R := R) (s := s) (α := α) (κ := γ - ζ) (β1 := β1) (β2 := β2)
    (M1 := M1) (M2 := M2) (C1 := K1 * A * sg / d) (C2 := Ko * A / d) (E := E) (W := W)
    (N := N) (js := js) h2R hN0 hs hα1 (by linarith) hβ10 hb1β hβ20 hb2β hM10 hM20 hC10
    (by positivity) hE0 hW0 (G := G) (p := p) (w := w) (e := e) hGm hpU hGnorm heU
    hwU.integrable_sq hUE rfl
    (fun i b => (Ys (subPoint 0 (2 * R) N i b) * ⨍ y in openSquare (subPoint 0 (2 * R) N i b)
      (subSide (2 * R) N i), w y) • rot (V (subPoint 0 (2 * R) N i b)))
    (fun i b => by
      set x0 := subPoint 0 (2 * R) N i b with hx0
      have hS : openSquare x0 (subSide (2 * R) N i) = openSquare x0 (1 / 3 ^ (js + i)) := by
        rw [hside]
      obtain ⟨t, ht⟩ := exists_mesh_index hmesh0 i b
      rw [hside, ← hx0] at ht
      have hcl : closedSquare x0 (1 / 3 ^ (js + i)) ⊆ closedSquare 0 (2 * R) := by
        have h := closed_subPoint_subset (z := 0) h2R hN0 i b
        rwa [hside, ← hx0] at h
      have hclm : closedSquare x0 (1 / 3 ^ (js + i)) ⊆ closedSquare 0 (2 * m) :=
        hcl.trans fun x hx i => (hx i).trans (by linarith)
      have h := absorb_cell hCg hCo hSG hSO (σ := σ) hγ.2 hζ0.le hα1.le hν0 hH0 hA hd0 hK1 hK2
        ψ Y hsq w p hw V hVc hVb hVl (js := js) (Nat.le_add_right js i)
        (by rw [← hs]; exact hsd) x0 t ht hclm
      rw [hS]
      have e1 : (K1 * A * sg / d) = K1 * A * ((3 : ℝ) ^ js) ^ (-(γ - ζ)) / d := by rw [hsg]
      have e2 : Ko * A / d * ((3 : ℝ) ^ (js + i)) ^ (-(γ - ζ)) =
          (6 * K1 + K2) * A * ((3 : ℝ) ^ (js + i)) ^ (-(γ - ζ)) / d := by rw [hKo]; ring
      rw [e1, e2]
      exact h)
  have hsg' : sg = s ^ (γ - ζ) := by
    rw [hsg, hs, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have hsb1 : sg * s ^ b1 ≤ √s := by
    rw [hsg', ← Real.rpow_add hs0, Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_ge hs0 hs_le1 ?_
    rw [hb1, hαd]
    linarith [hσ.2, hγ.2]
  have hsT : sg * ((3 : ℝ) ^ js) ^ α ≤ 1 := by
    have e1 : ((3 : ℝ) ^ js) ^ α = s ^ (-α) := by
      rw [hs, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    rw [hsg', e1, ← Real.rpow_add hs0]
    refine Real.rpow_le_one hs0.le hs_le1 ?_
    linarith [hb2β]
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsqM : √M1 = √2 * Cg * A ^ 2 * √H := by
    have e1 : M1 = (√2 * Cg * A ^ 2 * √H) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hH0.le, hM1]; ring
    rw [e1, Real.sqrt_sq (by positivity)]
  have hsqM2 : √M2 = √2 * Co * A ^ 2 * √H := by
    have e1 : M2 = (√2 * Co * A ^ 2 * √H) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hH0.le, hM2]; ring
    rw [e1, Real.sqrt_sq (by positivity)]
  have hshort : |∫ x in U, ⟪G x, p x⟫| ≤
      B1 * A ^ 5 * √H / d * (√W * √E) + B2 * A ^ 5 * H / d * √s * E := by
    have h0 : K1 * A * sg / d * √W * (√M1 * ((3 : ℝ) ^ js) ^ α * √E) ≤
        √2 * K1 * Cg * (A ^ 3 * √H / d * (√W * √E)) := by
      have e1 : K1 * A * sg / d * √W * (√M1 * ((3 : ℝ) ^ js) ^ α * √E) =
          √2 * K1 * Cg * (A ^ 3 * √H / d * (√W * √E)) * (sg * ((3 : ℝ) ^ js) ^ α) := by
        rw [hsqM]; ring
      rw [e1]
      exact mul_le_of_le_one_right (by positivity) hsT
    have h1 : 3 * √2 * (K1 * A * sg / d) * √M1 * √M2 * E * (s ^ (1 - 2 * α) * G1) ≤
        B2 * A ^ 5 * H / d * √s * E := by
      have e1 : 3 * √2 * (K1 * A * sg / d) * √M1 * √M2 * E * (s ^ (1 - 2 * α) * G1) =
          6 * √2 * G1 * K1 * Cg * Co * (A ^ 5 * H / d * (sg * s ^ b1) * E) := by
        rw [hsqM, hsqM2, ← hb1]
        have e2 : √H * √H = H := Real.mul_self_sqrt hH0.le
        have e3 : 3 * √2 * (K1 * A * sg / d) * (√2 * Cg * A ^ 2 * √H) *
            (√2 * Co * A ^ 2 * √H) * E * (s ^ b1 * G1) =
              3 * √2 * G1 * K1 * Cg * Co * (A ^ 5 * (√H * √H) / d * (sg * s ^ b1) * E) *
                (√2 * √2) := by ring
        rw [e3, e2, h22]; ring
      have e4 : B2 * A ^ 5 * H / d * √s * E = B2 * (A ^ 5 * H / d * √s * E) := by ring
      rw [e1, e4]
      refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (by positivity) hB20.le
      gcongr
    have h2 : 3 * √2 * (Ko * A / d) * √M1 * √W * √E * (s ^ (γ - ζ - α) * G2) ≤
        6 * G2 * Ko * Cg * (A ^ 3 * √H / d * (√W * √E)) := by
      have e1 : 3 * √2 * (Ko * A / d) * √M1 * √W * √E * (s ^ (γ - ζ - α) * G2) =
          6 * G2 * Ko * Cg * (A ^ 3 * √H / d * (√W * √E)) * s ^ b2 := by
        rw [hsqM, ← hb2]
        have e3 : 3 * √2 * (Ko * A / d) * (√2 * Cg * A ^ 2 * √H) * √W * √E * (s ^ b2 * G2) =
            3 * G2 * Ko * Cg * (A ^ 3 * √H / d * (√W * √E)) * s ^ b2 * (√2 * √2) := by ring
        rw [e3, h22]; ring
      rw [e1]
      exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hs0.le hs_le1 hb20.le)
    refine hseries.trans ((add_le_add (add_le_add h0 h1) h2).trans ?_)
    have h3 : √2 * K1 * Cg * (A ^ 3 * √H / d * (√W * √E)) +
        6 * G2 * Ko * Cg * (A ^ 3 * √H / d * (√W * √E)) ≤
          B1 * A ^ 5 * √H / d * (√W * √E) := by
      have e2 : √2 * K1 * Cg * (A ^ 3 * √H / d * (√W * √E)) +
          6 * G2 * Ko * Cg * (A ^ 3 * √H / d * (√W * √E)) =
            B1 * A ^ 3 * √H / d * (√W * √E) := by rw [hB1]; ring
      have hA35 : A ^ 3 ≤ A ^ 5 := pow_le_pow_right₀ hA (by norm_num)
      rw [e2]
      gcongr
    linarith
  exact hshort

end PlanarASD.Squares
