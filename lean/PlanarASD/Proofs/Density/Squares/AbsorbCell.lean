module

public import PlanarASD.Defs.LocalConstants
public import PlanarASD.Defs.Cells
import PlanarASD.Proofs.Density.Squares.Absorb
import PlanarASD.Proofs.Density.Squares.Splitting
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.PDE.Spaces.Facts
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.Inverse.AssemblyFixed
import PlanarASD.Proofs.Inverse.AssemblySources

/-! Lemma 12.7: the means of `∇w` and the oscillation of `G` on one small square. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Squares

/-- The two estimates on one mesh square of side `3 ^ (-n)`, `n ≥ js`. -/
theorem absorb_cell {Cg Co : ℝ} (hCg : 0 < Cg) (hCo : 0 < Co)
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
    {γ σ ζ ν H A d K1 K2 : ℝ} (hγ : γ < 1) (hζ : 0 ≤ ζ)
    (hα : σ / 2 + ζ ≤ 1) (hν0 : 0 < ν) (hH0 : 0 < H) (hA : 1 ≤ A) (hd0 : 0 < d)
    (hK1 : 0 < K1) (hK2 : 0 < K2) {m : ℕ} (ψ : C(Plane, ℝ)) (Y : ℕ → Plane → ℝ)
    (hsq : ∀ k : Fin 2 → ℤ, meshSquare 1 k ⊆ closedSquare 0 (2 * m) →
      localBound ν H σ ζ (meshCentre 1 k) ψ ≤ ENNReal.ofReal A ∧
        IsSplitBound γ ζ A (meshCentre 1 k) ψ Y)
    (w : Plane → ℝ) (p : Plane → Plane)
    (hw : IsWeakSolution (openSquare 0 (2 * m)) ν ψ (fun x => -(H⁻¹ * w x)) w p)
    (V : Plane → Plane) (hVc : Continuous V) (hVb : ∀ x, ‖V x‖ ≤ K1 / d)
    (hVl : ∀ x y, ‖V x - V y‖ ≤ K2 / d ^ 2 * ‖x - y‖)
    {js n : ℕ} (hjn : js ≤ n) (hsd : ((3 : ℝ) ^ js)⁻¹ ≤ d) (x0 : Plane) (t : Fin 2 → ℤ)
    (ht : x0 = meshCentre (1 / 3 ^ n) t)
    (hclm : closedSquare x0 (1 / 3 ^ n) ⊆ closedSquare 0 (2 * m)) :
    (volume.real (openSquare x0 (1 / 3 ^ n)) * ‖⨍ x in openSquare x0 (1 / 3 ^ n), p x‖ ^ 2 ≤
      2 * Cg ^ 2 * A ^ 4 * H * (((3 : ℝ) ^ n) ^ (σ / 2 + ζ)) ^ 2 *
        ∫ x in openSquare x0 (1 / 3 ^ n), (H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2)) ∧
    ∫ x in openSquare x0 (1 / 3 ^ n), ‖(Y js x * w x) • rot (V x) -
        (Y js x0 * ⨍ y in openSquare x0 (1 / 3 ^ n), w y) • rot (V x0)‖ ^ 2 ≤
      2 * (K1 * A * ((3 : ℝ) ^ js) ^ (-(γ - ζ)) / d) ^ 2 *
          (2 * Co ^ 2 * A ^ 4 * H * (((3 : ℝ) ^ n) ^ (σ / 2 + ζ) / 3 ^ n) ^ 2 *
            ∫ x in openSquare x0 (1 / 3 ^ n), (H⁻¹ * w x ^ 2 + ν * ‖p x‖ ^ 2)) +
        2 * ((6 * K1 + K2) * A * ((3 : ℝ) ^ n) ^ (-(γ - ζ)) / d) ^ 2 *
          ∫ x in openSquare x0 (1 / 3 ^ n), w x ^ 2 := by
  have hA0 : 0 < A := by linarith
  set S := openSquare x0 (1 / 3 ^ n) with hS
  set sg : ℝ := ((3 : ℝ) ^ js) ^ (-(γ - ζ)) with hsg
  set L : ℝ := ((3 : ℝ) ^ n) ^ (-(γ - ζ)) with hL
  have hsg0 : 0 < sg := Real.rpow_pos_of_pos (by positivity) _
  have hL0 : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  rw [ht] at hclm
  obtain ⟨k1, r, hk1, hkr⟩ := exists_unit_of_mesh hclm
  rw [← ht] at hkr
  have hunit : closedSquare x0 (1 / 3 ^ n) ⊆ closedSquare (meshCentre 1 k1) 1 := by
    rw [hkr]; exact InverseAsm.closed_cell_subset one_pos r
  have hsplit := (hsq k1 hk1).2
  have hSΛ : S ⊆ openSquare 0 (2 * m) := by
    have h1 : S ⊆ openSquare (meshCentre 1 k1) 1 := by
      rw [hS, hkr]; exact InverseAsm.cell_subset one_pos r
    refine h1.trans fun x hx i => ?_
    have h2 := hx i
    have h3 : ∀ s : ℝ, |s| ≤ 1 / 2 → |meshCentre 1 k1 i + s| ≤ (2 * m : ℝ) / 2 := by
      intro s hs
      have hmem : WithLp.toLp 2 (fun j => meshCentre 1 k1 j + s) ∈ meshSquare 1 k1 := by
        intro j
        simpa using hs
      have := hk1 hmem i
      simpa using this
    have u := (abs_le.1 (h3 (1 / 2) (by rw [abs_of_pos]; norm_num))).2
    have v := (abs_le.1 (h3 (-(1 / 2)) (by rw [abs_neg, abs_of_pos]; norm_num))).1
    have h4 := abs_lt.1 h2
    rw [PiLp.zero_apply, sub_zero, abs_lt]
    constructor <;> linarith [h4.1, h4.2]
  have hSo : IsOpen S := InverseAsm.isOpen_openSquare _ _
  have hΛo : IsOpen (openSquare (0 : Plane) (2 * m)) := InverseAsm.isOpen_openSquare _ _
  have hsol : IsWeakSolution S ν ψ (fun x => -(H⁻¹ * w x)) w p :=
    InverseAsm.sol_restrict H1Restrict.proof H10Extend.proof hΛo hSo hSΛ hw
  have hK : cellSumK x0 (1 / 3 ^ n) ν ψ ≤ A * √H * ((3 : ℝ) ^ n) ^ (σ / 2 + ζ) := by
    have h := (hsq k1 hk1).1
    have h1 : ENNReal.ofReal (cellSumK (subCentre (meshCentre 1 k1) 1 (3 ^ n) r)
        (1 / 3 ^ n) ν ψ / (√H * ((3 : ℝ) ^ n) ^ (σ / 2 + ζ))) ≤ ENNReal.ofReal A := by
      refine le_trans ?_ h
      exact le_max_of_le_right (le_iSup_of_le n (le_iSup_of_le r le_rfl))
    rw [ENNReal.ofReal_le_ofReal_iff hA0.le, ← hkr, div_le_iff₀ (mul_pos (Real.sqrt_pos.2 hH0)
      (Real.rpow_pos_of_pos (by positivity) _))] at h1
    exact h1.trans_eq (by ring)
  have hmeans := square_means hCg hCo hSG hSO hν0 hH0 hA hα ψ x0 n hK w p hsol
  rw [← hS] at hmeans
  refine ⟨hmeans.1, ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    InverseAsm.isFiniteMeasure_square x0 (by positivity)
  set wm := ⨍ y in S, w y with hwm
  have hwS : MemLp w 2 (volume.restrict S) := hsol.memLp
  have hx0S : x0 ∈ closedSquare x0 (1 / 3 ^ n) := fun j => by
    rw [sub_self, abs_zero]; positivity
  have hYb : ∀ x ∈ closedSquare x0 (1 / 3 ^ n), |Y js x| ≤ A * sg := fun x hx =>
    hsplit.small js x (hunit hx)
  set G : Plane → Plane := fun x => (Y js x * w x) • rot (V x) with hG
  set c : Plane := (Y js x0 * wm) • rot (V x0) with hc
  set Ko := 6 * K1 + K2 with hKo
  have hKo0 : 0 < Ko := by positivity
  have hpt : ∀ x ∈ S, ‖G x - c‖ ^ 2 ≤
      2 * (K1 * A * sg / d) ^ 2 * (w x - wm) ^ 2 + 2 * (Ko * A * L / d) ^ 2 * wm ^ 2 := by
    intro x hx
    have hxcl : x ∈ closedSquare x0 (1 / 3 ^ n) := fun j => (hx j).le
    set g : Plane → Plane := fun y => Y js y • rot (V y) with hg
    have e1 : G x - c = (w x - wm) • g x + wm • (g x - g x0) := by
      have e2 : G x = w x • g x := by simp only [hG, hg, smul_smul, mul_comm]
      have e3 : c = wm • g x0 := by
        simp only [hc, hg, smul_smul]
        rw [mul_comm]
      rw [e2, e3, sub_smul, smul_sub]; abel
    have hgx : ‖g x‖ ≤ K1 * A * sg / d := by
      have h1 : ‖g x‖ = |Y js x| * ‖V x‖ := by
        rw [hg]; simp only [norm_smul, Resolvent.norm_rot, Real.norm_eq_abs]
      rw [h1]
      refine (mul_le_mul (hYb x hxcl) (hVb x) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hdist : ‖x - x0‖ ≤ 1 / 3 ^ n := norm_sub_le_of_mem_closedSquare (by positivity) hxcl
    have hosc : ‖g x - g x0‖ ≤ Ko * A * L / d := by
        have e2 : g x - g x0 =
            (Y js x - Y js x0) • rot (V x) + Y js x0 • rot (V x - V x0) := by
          simp only [hg, Resolvent.rot_sub, sub_smul, smul_sub]; abel
        have h1 : |Y js x - Y js x0| ≤ 6 * A * L := by
          exact osc_short hA0.le (by linarith) hsplit hjn hunit hxcl hx0S
        have h2 : sg * (1 / 3 ^ n) / d ≤ L := by
          rw [div_le_iff₀ hd0]
          set l : ℝ := 1 / 3 ^ n with hl
          set s : ℝ := ((3 : ℝ) ^ js)⁻¹ with hs
          have hl0 : 0 < l := by positivity
          have hs0 : 0 < s := by positivity
          have hls : l ≤ s := by
            rw [hs, hl, one_div]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hjn)
          have esg : sg = s ^ (γ - ζ) := by
            rw [hsg, hs, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
          have eL : L = l ^ (γ - ζ) := by
            rw [hL, hl, one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
          have hsp : ∀ u : ℝ, 0 < u → u = u ^ (γ - ζ) * u ^ (1 - (γ - ζ)) := fun u hu => by
            rw [← Real.rpow_add hu, add_sub_cancel, Real.rpow_one]
          have h3 : l ^ (1 - (γ - ζ)) ≤ s ^ (1 - (γ - ζ)) :=
            Real.rpow_le_rpow hl0.le hls (by linarith)
          rw [esg, eL]
          calc s ^ (γ - ζ) * l = l ^ (γ - ζ) * (s ^ (γ - ζ) * l ^ (1 - (γ - ζ))) := by
                conv_lhs => rw [hsp l hl0]
                ring
            _ ≤ l ^ (γ - ζ) * (s ^ (γ - ζ) * s ^ (1 - (γ - ζ))) := by gcongr
            _ = l ^ (γ - ζ) * s := by rw [← hsp s hs0]
            _ ≤ l ^ (γ - ζ) * d :=
                mul_le_mul_of_nonneg_left hsd (Real.rpow_nonneg hl0.le _)
        rw [e2]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Resolvent.norm_rot, Resolvent.norm_rot, Real.norm_eq_abs,
          Real.norm_eq_abs]
        have u1 := mul_le_mul h1 (hVb x) (norm_nonneg _) (mul_nonneg (by positivity) hL0.le)
        have u2 := mul_le_mul (hYb x0 hx0S) ((hVl x x0).trans
          (mul_le_mul_of_nonneg_left hdist (by positivity))) (norm_nonneg _)
          (mul_nonneg hA0.le hsg0.le)
        refine (add_le_add u1 u2).trans ?_
        have e3 : A * sg * (K2 / d ^ 2 * (1 / 3 ^ n)) = K2 * A / d * (sg * (1 / 3 ^ n) / d) := by
          field_simp
        have e4 : Ko * A * L / d = 6 * A * L * (K1 / d) + K2 * A / d * L := by
          rw [hKo]; ring
        rw [e3, e4]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h1 : ‖G x - c‖ ≤
        |w x - wm| * (K1 * A * sg / d) + |wm| * (Ko * A * L / d) := by
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul (w x - wm), norm_smul wm, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left hgx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hosc (abs_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    refine (add_sq_le).trans_eq ?_
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hYc : Continuous (Y js) := by
    have h1 : Continuous fun x => ψ x - (ψ x - Y js x) :=
      ψ.continuous.sub (hsplit.contDiff js).continuous
    simpa only [sub_sub_cancel] using h1
  have hGm : AEStronglyMeasurable G (volume.restrict S) :=
    (hYc.aestronglyMeasurable.mul hwS.aestronglyMeasurable).smul
      (Resolvent.continuous_rot.comp hVc).aestronglyMeasurable
  have hGS : MemLp G 2 (volume.restrict S) := by
    refine MemLp.of_le_mul (g := w) (c := A * sg * (K1 / d)) hwS hGm ?_
    filter_upwards [ae_restrict_mem (InverseAsm.measurableSet_openSquare _ _)] with x hx
    have hxcl : x ∈ closedSquare x0 (1 / 3 ^ n) := fun j => (hx j).le
    have h1 : ‖G x‖ = |Y js x| * |w x| * ‖V x‖ := by
      rw [hG]; simp only [norm_smul, norm_mul, Resolvent.norm_rot, Real.norm_eq_abs]
    rw [h1, Real.norm_eq_abs]
    calc |Y js x| * |w x| * ‖V x‖ ≤ (A * sg) * |w x| * (K1 / d) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hYb x hxcl) (abs_nonneg _)) (hVb x)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have i1 : IntegrableOn (fun x => (w x - wm) ^ 2) S := (hwS.sub (memLp_const wm)).integrable_sq
  have i2 : IntegrableOn (fun x => ‖G x - c‖ ^ 2) S :=
    (hGS.sub (memLp_const _)).integrable_norm_pow two_ne_zero
  have i3 : IntegrableOn (fun x => 2 * (K1 * A * sg / d) ^ 2 * (w x - wm) ^ 2 +
      2 * (Ko * A * L / d) ^ 2 * wm ^ 2) S := (i1.const_mul _).add (integrable_const _)
  refine (setIntegral_mono_on i2 i3 hSo.measurableSet hpt).trans ?_
  rw [integral_add (i1.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hmeans.2 (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h0 : volume S ≠ 0 := by
    rw [hS]; exact InverseAsm.volume_openSquare_ne_zero x0 (by positivity)
  have h1 : volume S ≠ ∞ := by
    rw [hS]; exact InverseAsm.volume_openSquare_ne_top x0 (by positivity)
  have h2 : volume.real S ≠ 0 := (measureReal_ne_zero_iff h1).2 h0
  have h3 : ∫ x in S, (w x - wm) ^ 2 = (∫ x in S, w x ^ 2) - volume.real S * wm ^ 2 := by
    have hwi' : IntegrableOn w S := hwS.integrable one_le_two
    have hmean : ∫ x in S, w x = volume.real S * wm := by
      rw [hwm, setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ h2]
    have e1 : ∀ x, (w x - wm) ^ 2 = w x ^ 2 - 2 * wm * w x + wm ^ 2 := fun x => by ring
    have j1 : IntegrableOn (fun x => w x ^ 2 - 2 * wm * w x) S :=
      hwS.integrable_sq.sub (hwi'.const_mul _)
    simp only [e1]
    rw [integral_add j1 (integrable_const _), integral_sub hwS.integrable_sq
      (hwi'.const_mul _), integral_const_mul, hmean, setIntegral_const, smul_eq_mul]
    ring
  rw [setIntegral_const, smul_eq_mul]
  have h4 : 0 ≤ ∫ x in S, (w x - wm) ^ 2 := integral_nonneg fun x => sq_nonneg _
  linarith

end PlanarASD.Squares
