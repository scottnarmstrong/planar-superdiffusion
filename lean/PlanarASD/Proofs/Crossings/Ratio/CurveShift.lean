module

public import PlanarASD.Statements.Crossings.Ratio
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import PlanarASD.Proofs.Crossings.Ratio.CurveBump
import PlanarASD.Proofs.Field.Shells.SobolevTools
import PlanarASD.Proofs.Gauss.Shift.BumpSum

/-! # Lemma 6.7, shifts along two curves

Proof of `CurveShift.Stmt`, §6.5, with the rescaling. The angles of the two curves
are the convex combinations of the proof of Lemma 6.7. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD

namespace Curves

/-! ## Angles -/

private theorem exists_angle_ge (θ a : ℝ) :
    ∃ θ', a ≤ θ' ∧ θ' < a + 2 * Real.pi ∧ ∀ R, polar R θ' = polar R θ := by
  refine ⟨toIcoMod Real.two_pi_pos a θ, (toIcoMod_mem_Ico Real.two_pi_pos a θ).1,
    (toIcoMod_mem_Ico Real.two_pi_pos a θ).2, fun R => ?_⟩
  rw [polar, polar, toIcoMod, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi,
    Real.sin_sub_int_mul_two_pi]

private theorem exists_polar {R : ℝ} {x : Plane} (hx : ‖x‖ = R) : ∃ θ, x = polar R θ := by
  have hR : 0 ≤ R := hx ▸ norm_nonneg x
  have hz : ‖(⟨x 0, x 1⟩ : ℂ)‖ = R := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hR, Complex.sq_norm, Complex.normSq_mk, ← hx,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    ring
  refine ⟨Complex.arg ⟨x 0, x 1⟩, ?_⟩
  ext i
  fin_cases i
  · simpa [polar, hz] using (Complex.norm_mul_cos_arg ⟨x 0, x 1⟩).symm
  · simpa [polar, hz] using (Complex.norm_mul_sin_arg ⟨x 0, x 1⟩).symm

/-- The lifted angles of two points with a distance of at least `ρ R`, proof of Lemma 6.7. -/
private theorem exists_angles {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) {x y : Plane} (hx : ‖x‖ = R)
    (hy : ‖y‖ = R) (hxy : ρ * R ≤ ‖x - y‖) : ∃ θ θ', x = polar R θ ∧ y = polar R θ' ∧
      θ ∈ Icc 0 (4 * Real.pi) ∧ θ' ∈ Icc 0 (4 * Real.pi) ∧ 0 ≤ θ' - θ ∧ θ' - θ ≤ 2 * Real.pi ∧
      Real.cos (θ' - θ) ≤ 1 - ρ ^ 2 / 2 := by
  obtain ⟨θ₀, h0⟩ := exists_polar hx
  obtain ⟨θ₁, h1⟩ := exists_polar hy
  obtain ⟨θ, h2, h3, h4⟩ := exists_angle_ge θ₀ 0
  obtain ⟨θ', h5, h6, h7⟩ := exists_angle_ge θ₁ θ
  have hx' : x = polar R θ := by rw [h0, h4]
  have hy' : y = polar R θ' := by rw [h1, h7]
  refine ⟨θ, θ', hx', hy', ⟨h2, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
    by linarith, ?_⟩
  have h8 := pow_le_pow_left₀ (by positivity) hxy 2
  rw [hx', hy', norm_polar_sub_sq, mul_pow, mul_comm] at h8
  linarith [le_of_mul_le_mul_left h8 (by positivity)]

/-- A convex combination of the two differences of angles, proof of Lemma 6.7. -/
private theorem cos_convex_le {Δ t κ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 2 * Real.pi)
    (h2 : Real.cos Δ ≤ κ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cos ((1 - t) * Real.pi + t * Δ) ≤ κ := by
  refine le_trans ?_ h2
  rcases le_total Δ Real.pi with h | h
  · refine Real.cos_le_cos_of_nonneg_of_le_pi h0 ?_ ?_ <;> nlinarith
  · rw [← Real.cos_two_pi_sub Δ, ← Real.cos_two_pi_sub ((1 - t) * Real.pi + t * Δ)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_ <;> nlinarith

/-! ## The radial functions -/

private noncomputable abbrev τ : ℝ → ℝ := Real.smoothTransition

/-- The angles in the middle, `0` and `π`. -/
private noncomputable def mid (σ : ℤˣ) : ℝ := if σ = 1 then 0 else Real.pi

/-- One minus this function, and this function, are the parameters of the turns in the first and in
the last annulus. -/
private noncomputable def tOut (u : ℝ) : ℝ := τ (4 * u - 5 / 3)

private noncomputable def tIn (u : ℝ) : ℝ := 1 - tOut u

private noncomputable def cIn (ρ u : ℝ) : ℝ := 2 / ρ ^ 2 * τ ((3 * u - 1) / ρ)

private noncomputable def cOut (ρ u : ℝ) : ℝ := 2 / ρ ^ 2 * τ ((1 - u) / ρ)

private theorem tOut_mem (u : ℝ) : 0 ≤ tOut u ∧ tOut u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem tOut_zero {u : ℝ} (h : u ≤ 5 / 12) : tOut u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem tOut_one {u : ℝ} (h : 2 / 3 ≤ u) : tOut u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem contDiff_tOut : ContDiff ℝ (⊤ : ℕ∞) tOut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem contDiff_tIn : ContDiff ℝ (⊤ : ℕ∞) tIn := contDiff_const.sub contDiff_tOut

private theorem contDiff_cIn (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cIn ρ) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const ρ))

private theorem contDiff_cOut (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cOut ρ) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const ρ))

/-- Both signs of `piece_polar_pos` and `piece_polar_neg`. -/
private theorem sign_piece (c t : ℝ → ℝ) (q : ℤˣ → ℝ) (σ : ℤˣ) {u : ℝ} (hu : 1 / 4 ≤ u) :
    ((σ : ℤ) : ℝ) * piece c t (q 1, q (-1)) (polar u (turn (mid σ) (q σ) (t u))) =
      cut (polar u (turn (mid σ) (q σ) (t u))) *
        (c u * (1 - Real.cos ((1 - t u) * Real.pi + t u * (q (-1) - q 1)))) := by
  have hd : turn Real.pi (q (-1)) (t u) - turn 0 (q 1) (t u) =
      (1 - t u) * Real.pi + t u * (q (-1) - q 1) := by
    simp only [turn]
    ring
  rcases Int.units_eq_one_or σ with rfl | rfl
  · have h := piece_polar_pos c t (q 1, q (-1)) hu
    simp only [hd] at h
    simp only [mid, ite_true, Units.val_one, Int.cast_one, one_mul]
    exact h
  · have h := piece_polar_neg c t (q 1, q (-1)) hu
    simp only [hd] at h
    have hm : mid (-1) = Real.pi := by simp [mid]
    rw [hm, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, h]
    ring

/-- `σ H_j ≥ 0` on the curves, and `σ H_j ≥ 1` where the radial functions are one, §6.5. -/
private theorem sign_piece_bounds {c t : ℝ → ℝ} {q : ℤˣ → ℝ} {κ u : ℝ} (σ : ℤˣ)
    (hu : 1 / 4 ≤ u) (hc : 0 ≤ c u) (ht : 0 ≤ t u) (ht1 : t u ≤ 1) (h0 : 0 ≤ q (-1) - q 1)
    (h1 : q (-1) - q 1 ≤ 2 * Real.pi) (h2 : Real.cos (q (-1) - q 1) ≤ κ) (hκ : κ ≤ 1) :
    0 ≤ ((σ : ℤ) : ℝ) * piece c t (q 1, q (-1)) (polar u (turn (mid σ) (q σ) (t u))) ∧
      (1 / 3 ≤ u → u ≤ 1 → 1 ≤ c u * (1 - κ) →
        1 ≤ ((σ : ℤ) : ℝ) * piece c t (q 1, q (-1)) (polar u (turn (mid σ) (q σ) (t u)))) := by
  have h3 := cos_convex_le h0 h1 h2 ht ht1
  rw [sign_piece c t q σ hu]
  refine ⟨mul_nonneg (cut_nonneg _) (mul_nonneg hc (by linarith)), fun h4 h5 h6 => ?_⟩
  have hn := norm_polar (by linarith : 0 ≤ u) (turn (mid σ) (q σ) (t u))
  rw [cut_eq_one (by rwa [hn]) (by rwa [hn]), one_mul]
  exact h6.trans (mul_le_mul_of_nonneg_left (by linarith) hc)

private theorem smul_polar (a s θ : ℝ) : a • polar s θ = polar (a * s) θ := by
  ext i
  fin_cases i <;> simp [polar, mul_assoc]

/-! ## The functions and the curves -/

/-- The scale `3 ^ j r`. -/
private noncomputable def scl (r : ℝ) (j : ℕ) : ℝ := 3 ^ j * r

/-- The function of the annulus `j`, proof of Lemma 6.7, §6.5. -/
private noncomputable def fn (ρ : ℝ) (k : ℕ) (qi qo : ℤˣ → ℝ) (j : ℕ) : Plane → ℝ :=
  if j = 1 then piece (cIn ρ) tIn (qi 1, qi (-1)) else
    if j = k then piece (cOut ρ) tOut (qo 1, qo (-1)) else piece (fun _ => 1) (fun _ => 0) (0, 0)

/-- The angle on the circle of radius `s`, proof of Lemma 6.7. -/
private noncomputable def ang (k : ℕ) (r : ℝ) (qi qo : ℤˣ → ℝ) (σ : ℤˣ) (s : ℝ) : ℝ :=
  mid σ + tIn (s / scl r 1) * (qi σ - mid σ) + tOut (s / scl r k) * (qo σ - mid σ)

private theorem fn_cases (ρ : ℝ) (k : ℕ) (qi qo : ℤˣ → ℝ) (j : ℕ) :
    ∃ c t p, ContDiff ℝ (⊤ : ℕ∞) c ∧ ContDiff ℝ (⊤ : ℕ∞) t ∧ fn ρ k qi qo j = piece c t p := by
  unfold fn
  split_ifs
  · exact ⟨_, _, _, contDiff_cIn ρ, contDiff_tIn, rfl⟩
  · exact ⟨_, _, _, contDiff_cOut ρ, contDiff_tOut, rfl⟩
  · exact ⟨_, _, _, contDiff_const, contDiff_const, rfl⟩

private theorem scl_succ (r : ℝ) (j : ℕ) : scl r (j + 1) = 3 * scl r j := by
  simp only [scl, pow_succ]
  ring

private theorem scl_mono {r : ℝ} (hr : 0 < r) {i j : ℕ} (h : i ≤ j) : scl r i ≤ scl r j :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hr.le

/-- §6.5 for one annulus: the value of its function on the curves. -/
private theorem fn_on_curve {ρ r : ℝ} {k : ℕ} {qi qo : ℤˣ → ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hr : 0 < r) (hk : 2 ≤ k)
    (hi : 0 ≤ qi (-1) - qi 1 ∧ qi (-1) - qi 1 ≤ 2 * Real.pi ∧
      Real.cos (qi (-1) - qi 1) ≤ 1 - ρ ^ 2 / 2)
    (ho : 0 ≤ qo (-1) - qo 1 ∧ qo (-1) - qo 1 ≤ 2 * Real.pi ∧
      Real.cos (qo (-1) - qo 1) ≤ 1 - ρ ^ 2 / 2)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (σ : ℤˣ) {s : ℝ} (hs : 0 < s) :
    0 ≤ ((σ : ℤ) : ℝ) * fn ρ k qi qo j ((scl r j)⁻¹ • polar s (ang k r qi qo σ s)) ∧
      (scl r (j - 1) ≤ s → s ≤ scl r j → (1 + ρ) * r ≤ s → s ≤ (1 - ρ) * scl r k →
        1 ≤ ((σ : ℤ) : ℝ) * fn ρ k qi qo j ((scl r j)⁻¹ • polar s (ang k r qi qo σ s))) := by
  have hscl : ∀ i, 0 < scl r i := fun i => by unfold scl; positivity
  set u := (scl r j)⁻¹ * s with hu
  have hus : s = scl r j * u := by rw [hu, mul_inv_cancel_left₀ (hscl j).ne']
  have hu0 : 0 < u := mul_pos (inv_pos.2 (hscl j)) hs
  rw [smul_polar]
  have hn := norm_polar hu0.le (ang k r qi qo σ s)
  have hlow : scl r (j - 1) ≤ s → 1 / 3 ≤ u := fun h => by
    have h1 := scl_succ r (j - 1)
    rw [Nat.sub_add_cancel hj1] at h1
    rw [hu, ← div_eq_inv_mul, le_div_iff₀ (hscl j)]
    linarith
  have hhigh : s ≤ scl r j → u ≤ 1 := fun h => by
    rw [hu, ← div_eq_inv_mul]
    exact (div_le_one (hscl j)).2 h
  have hκ : 1 - ρ ^ 2 / 2 ≤ 1 := by nlinarith
  by_cases hout : 1 / 4 ≤ u ∧ u ≤ 6 / 5
  swap
  · have hz : fn ρ k qi qo j (polar u (ang k r qi qo σ s)) = 0 := by
      obtain ⟨c, t, p, -, -, h⟩ := fn_cases ρ k qi qo j
      rw [h]
      refine piece_eq_zero ?_
      rw [hn]
      rw [not_and_or, not_le, not_le] at hout
      exact hout.imp le_of_lt le_of_lt
    rw [hz, mul_zero]
    refine ⟨le_rfl, fun h1 h2 => ?_⟩
    exact absurd ⟨by linarith [hlow h1], by linarith [hhigh h2]⟩ hout
  obtain ⟨hu4, hu6⟩ := hout
  have hin : 2 ≤ j → tIn (s / scl r 1) = 0 := fun h => by
    have h1 := scl_mono hr h
    rw [scl_succ] at h1
    rw [tIn, tOut_one, sub_self]
    rw [le_div_iff₀ (hscl 1), hus]
    nlinarith [hscl 1]
  have hou : j < k → tOut (s / scl r k) = 0 := fun h => by
    have h1 := scl_mono hr (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, scl_succ] at h1
    refine tOut_zero ?_
    rw [div_le_iff₀ (hscl k), hus]
    nlinarith [hscl j]
  by_cases hj : j = 1
  · subst hj
    have ha : ang k r qi qo σ s = turn (mid σ) (qi σ) (tIn u) := by
      rw [ang, hou (by lia), turn, hu, ← div_eq_inv_mul]
      ring
    have htt : 0 ≤ tIn u ∧ tIn u ≤ 1 := by
      have := tOut_mem u
      constructor <;> simp only [tIn] <;> linarith
    have h := sign_piece_bounds (c := cIn ρ) (t := tIn) (q := qi) σ hu4
      (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)) htt.1 htt.2 hi.1 hi.2.1
      hi.2.2 hκ
    rw [ha, fn, ite_eq_left rfl]
    refine ⟨h.1, fun h1 h2 h3 _ => h.2 (hlow h1) (hhigh h2) ?_⟩
    have h4 : τ ((3 * u - 1) / ρ) = 1 := by
      refine Real.smoothTransition.one_of_one_le ((one_le_div hρ).2 ?_)
      have h5 : s = 3 * r * u := by rw [hus, scl, pow_one]
      rw [h5] at h3
      nlinarith
    rw [cIn, h4]
    field_simp
    linarith
  by_cases hjk' : j = k
  · subst hjk'
    have ha : ang j r qi qo σ s = turn (mid σ) (qo σ) (tOut u) := by
      rw [ang, hin hk, turn, hu, ← div_eq_inv_mul]
      ring
    have htt := tOut_mem u
    have h := sign_piece_bounds (c := cOut ρ) (t := tOut) (q := qo) σ hu4
      (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)) htt.1 htt.2 ho.1 ho.2.1
      ho.2.2 hκ
    rw [ha, fn, ite_eq_right hj, ite_eq_left rfl]
    refine ⟨h.1, fun h1 h2 _ h3 => h.2 (hlow h1) (hhigh h2) ?_⟩
    have h4 : τ ((1 - u) / ρ) = 1 := by
      refine Real.smoothTransition.one_of_one_le ((one_le_div hρ).2 ?_)
      rw [hus, mul_comm] at h3
      linarith [le_of_mul_le_mul_right h3 (hscl j)]
    rw [cOut, h4]
    field_simp
    linarith
  · have ha : ang k r qi qo σ s = turn (mid σ) ((fun _ => 0 : ℤˣ → ℝ) σ) ((fun _ => 0) u) := by
      rw [ang, hin (by lia), hou (by lia), turn]
      ring
    have h : 0 ≤ ((σ : ℤ) : ℝ) * piece (fun _ => 1) (fun _ => 0) (0, 0)
        (polar u (ang k r qi qo σ s)) ∧ (1 / 3 ≤ u → u ≤ 1 →
          1 ≤ ((σ : ℤ) : ℝ) * piece (fun _ => 1) (fun _ => 0) (0, 0)
            (polar u (ang k r qi qo σ s))) := by
      have h5 := sign_piece (fun _ => 1) (fun _ => 0) (fun _ => 0) σ hu4
      rw [← ha] at h5
      simp only [sub_zero, one_mul, mul_zero, add_zero, Real.cos_pi] at h5
      rw [h5]
      refine ⟨mul_nonneg (cut_nonneg _) (by norm_num), fun h1 h2 => ?_⟩
      rw [cut_eq_one (by rwa [hn]) (by rwa [hn])]
      norm_num
    rw [fn, ite_eq_right hj, ite_eq_right hjk']
    exact ⟨h.1, fun h1 h2 _ _ => h.2 (hlow h1) (hhigh h2)⟩

/-- The functions vanish in the disk and outside, §6.5. -/
private theorem fn_eq_zero {ρ r : ℝ} {k : ℕ} {qi qo : ℤˣ → ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k) {z : Plane}
    (hz : ‖z‖ ≤ r ∨ 3 ^ k * r ≤ ‖z‖) : fn ρ k qi qo j ((scl r j)⁻¹ • z) = 0 := by
  have hscl : ∀ i, 0 < scl r i := fun i => by unfold scl; positivity
  have hn : ‖(scl r j)⁻¹ • z‖ = ‖z‖ / scl r j := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hscl j)).le, inv_mul_eq_div]
  have h1r : scl r 1 = 3 * r := by simp [scl]
  have hfar : ‖z‖ ≤ r → 2 ≤ j → fn ρ k qi qo j ((scl r j)⁻¹ • z) = 0 := fun h h2 => by
    obtain ⟨c, t, p, -, -, h3⟩ := fn_cases ρ k qi qo j
    rw [h3]
    refine piece_eq_zero (Or.inl ?_)
    have h4 := scl_mono hr h2
    rw [scl_succ, h1r] at h4
    rw [hn, div_le_iff₀ (hscl j)]
    linarith
  have hfar' : 3 ^ k * r ≤ ‖z‖ → j < k → fn ρ k qi qo j ((scl r j)⁻¹ • z) = 0 := fun h h2 => by
    obtain ⟨c, t, p, -, -, h3⟩ := fn_cases ρ k qi qo j
    rw [h3]
    refine piece_eq_zero (Or.inr ?_)
    have h4 := scl_mono hr (Nat.succ_le_of_lt h2)
    rw [Nat.succ_eq_add_one, scl_succ] at h4
    rw [hn, le_div_iff₀ (hscl j)]
    have h5 : scl r k ≤ ‖z‖ := h
    linarith [hscl j]
  rcases hz with hz | hz
  · rcases hj1.eq_or_lt with rfl | hj
    · rw [fn, ite_eq_left rfl]
      refine piece_eq_zero' ?_
      rw [hn, h1r, cIn, mul_eq_zero_of_right]
      refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hρ.le)
      have h5 : ‖z‖ / (3 * r) ≤ 1 / 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    · exact hfar hz hj
  · rcases hjk.eq_or_lt with rfl | hj
    · rw [fn, ite_eq_right (by lia), ite_eq_left rfl]
      refine piece_eq_zero' ?_
      rw [hn, cOut, mul_eq_zero_of_right]
      refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hρ.le)
      have h5 : 1 ≤ ‖z‖ / scl r j := (one_le_div (hscl j)).2 hz
      linarith
    · exact hfar' hz hj

/-- At most two of the functions are different from zero at a point, §6.5. -/
private theorem overlap {r : ℝ} (hr : 0 < r) {k : ℕ} (F : Fin k → Plane → ℝ)
    (hF : ∀ i, tsupport (F i) ⊆ {y | 1 / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 6 / 5}) (z : Plane) :
    {i : Fin k | (scl r (i + 1))⁻¹ • (z - 0) ∈ tsupport (F i)}.ncard ≤ 2 := by
  have hscl : ∀ i, 0 < scl r i := fun i => by unfold scl; positivity
  have key : ∀ i j : Fin k, (scl r (i + 1))⁻¹ • (z - 0) ∈ tsupport (F i) →
      (scl r (j + 1))⁻¹ • (z - 0) ∈ tsupport (F j) → (j : ℕ) ≤ i + 1 := by
    intro i j hi hj
    by_contra! h
    have h1 := (hF i hi).2
    have h2 := (hF j hj).1
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_pos.2 (hscl _)).le, inv_mul_eq_div] at h1 h2
    rw [div_le_iff₀ (hscl _)] at h1
    rw [le_div_iff₀ (hscl _)] at h2
    have h3 := scl_mono hr (show (i : ℕ) + 1 + 1 + 1 ≤ j + 1 by lia)
    rw [scl_succ, scl_succ] at h3
    linarith [hscl (i + 1)]
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (two_lt_ncard (toFinite _)).1 h
  have h1 := key a b ha hb
  have h2 := key b a hb ha
  have h3 := key a c ha hc
  have h4 := key c a hc ha
  have h5 := key b c hb hc
  have h6 := key c b hc hb
  have h7 : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  have h8 : (a : ℕ) ≠ c := fun h => hac (Fin.ext h)
  have h9 : (b : ℕ) ≠ c := fun h => hbc (Fin.ext h)
  lia

private theorem sum_split (f : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ∑ i : Fin k, f (i + 1) = f 1 + f k + ∑ j ∈ Finset.Ioo 1 k, f j := by
  have h1 : Finset.Ico 1 (k + 1) = insert 1 (insert k (Finset.Ioo 1 k)) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
    lia
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) k, Finset.range_eq_Ico,
    Finset.sum_Ico_add' f 0 k 1, zero_add, h1, Finset.sum_insert, Finset.sum_insert, add_assoc]
  · simp
  · simp only [Finset.mem_insert, Finset.mem_Ioo]
    lia

/-- The function `H`, proof of Lemma 6.7. -/
private noncomputable def total (γ ρ r : ℝ) (k : ℕ) (w : ℕ → ℝ) (qi qo : ℤˣ → ℝ) (z : Plane) : ℝ :=
  ∑ i : Fin k, 2 * w (i + 1) * scl r (i + 1) ^ γ *
    fn ρ k qi qo (i + 1) ((scl r (i + 1))⁻¹ • z)

private theorem scl_pos {r : ℝ} (hr : 0 < r) (i : ℕ) : 0 < scl r i := by unfold scl; positivity

private theorem contDiff_fn (ρ : ℝ) (k : ℕ) (qi qo : ℤˣ → ℝ) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fn ρ k qi qo j) := by
  obtain ⟨c, t, p, hc, ht, h⟩ := fn_cases ρ k qi qo j
  rw [h]
  exact contDiff_piece_right hc ht p

private theorem tsupport_fn (ρ : ℝ) (k : ℕ) (qi qo : ℤˣ → ℝ) (j : ℕ) :
    tsupport (fn ρ k qi qo j) ⊆ {y | 1 / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 6 / 5} := by
  obtain ⟨c, t, p, -, -, h⟩ := fn_cases ρ k qi qo j
  rw [h]
  exact tsupport_piece c t p

private theorem hasCompactSupport_fn (ρ : ℝ) (k : ℕ) (qi qo : ℤˣ → ℝ) (j : ℕ) :
    HasCompactSupport (fn ρ k qi qo j) := by
  obtain ⟨c, t, p, -, -, h⟩ := fn_cases ρ k qi qo j
  rw [h]
  exact hasCompactSupport_piece c t p

private theorem contDiff_total (γ ρ r : ℝ) (k : ℕ) (w : ℕ → ℝ) (qi qo : ℤˣ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (total γ ρ r k w qi qo) :=
  ContDiff.sum fun _ _ => contDiff_const.mul
    ((contDiff_fn ρ k qi qo _).comp (contDiff_const_smul _))

private theorem total_eq_zero {γ ρ r : ℝ} {k : ℕ} {w : ℕ → ℝ} {qi qo : ℤˣ → ℝ} (hρ : 0 < ρ)
    (hr : 0 < r) (hk : 2 ≤ k) {z : Plane} (hz : ‖z‖ ≤ r ∨ 3 ^ k * r ≤ ‖z‖) :
    total γ ρ r k w qi qo z = 0 :=
  Finset.sum_eq_zero fun i _ => by
    rw [fn_eq_zero hρ hr (by lia) (by lia) hk hz, mul_zero]

/-- (6.10), §6.5: the bound of the norm of `H` in `Ḣ^{1+γ}`. -/
private theorem total_norm {γ ρ r : ℝ} {k : ℕ} {w : ℕ → ℝ} {qi qo : ℤˣ → ℝ} {C₀ : ℝ≥0}
    {Ki Ko Km : ℝ} (hr : 0 < r) (hk : 2 ≤ k) (hKi : 0 < Ki) (hKo : 0 < Ko) (hKm : 0 < Km)
    (hi : sobolevSq 2 (Ki⁻¹ • piece (cIn ρ) tIn (qi 1, qi (-1))) ≤ 1)
    (ho : sobolevSq 2 (Ko⁻¹ • piece (cOut ρ) tOut (qo 1, qo (-1))) ≤ 1)
    (hm : sobolevSq 2 (Km⁻¹ • piece (fun _ => 1) (fun _ => 0) (0, 0)) ≤ 1)
    (hC₀ : ∀ (n N : ℕ) (a s : Fin n → ℝ)
      (x : Fin n → Plane) (F : Fin n → Plane → ℝ), (∀ j, 0 < s j) →
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) → (∀ j, HasCompactSupport (F j)) →
      (∀ j, sobolevSq 2 (F j) ≤ 1) → (∀ z, {j | (s j)⁻¹ • (z - x j) ∈ tsupport (F j)}.ncard ≤ N) →
      homSobolevSq (1 + γ) (fun z => ∑ j, a j * s j ^ γ * F j ((s j)⁻¹ • (z - x j))) ≤
        C₀ * N * ∑ j, ENNReal.ofReal (a j ^ 2)) :
    homSobolevSq (1 + γ) (total γ ρ r k w qi qo) ≤ ENNReal.ofReal
      ((8 * C₀ * (Ki ^ 2 + Ko ^ 2) + 1) * (w 1 ^ 2 + w k ^ 2) +
        (8 * C₀ * Km ^ 2 + 1) * ∑ j ∈ Finset.Ioo 1 k, w j ^ 2) := by
  let KK : ℕ → ℝ := fun j => if j = 1 then Ki else if j = k then Ko else Km
  have hKK : ∀ j, 0 < KK j := fun j => by
    simp only [KK]
    split_ifs <;> assumption
  have hfn : ∀ j, sobolevSq 2 ((KK j)⁻¹ • fn ρ k qi qo j) ≤ 1 := fun j => by
    simp only [KK, fn]
    split_ifs
    · exact hi
    · exact ho
    · exact hm
  have h1 := hC₀ k 2 (fun i => 2 * w (i + 1) * KK (i + 1)) (fun i => scl r (i + 1)) (fun _ => 0)
    (fun i => (KK (i + 1))⁻¹ • fn ρ k qi qo (i + 1)) (fun i => scl_pos hr _)
    (fun i => (contDiff_fn ρ k qi qo (i + 1)).const_smul (KK (i + 1))⁻¹)
    (fun i => (hasCompactSupport_fn ρ k qi qo _).smul_left (f := fun _ => (KK (i + 1))⁻¹))
    (fun i => hfn _) (overlap hr _ fun i =>
      (tsupport_smul_subset_right (fun _ => (KK (i + 1))⁻¹) _).trans (tsupport_fn ρ k qi qo _))
  have h2 : (fun z : Plane => ∑ i : Fin k, 2 * w (i + 1) * KK (i + 1) * scl r (i + 1) ^ γ *
      ((KK (i + 1))⁻¹ • fn ρ k qi qo (i + 1)) ((scl r (i + 1))⁻¹ • (z - 0))) =
      total γ ρ r k w qi qo := by
    funext z
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hKK (i + 1)).ne'
    rw [sub_zero, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [h2] at h1
  refine h1.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sum_split (fun j => (2 * w j * KK j) ^ 2) hk]
  have h3 : ∑ j ∈ Finset.Ioo 1 k, (2 * w j * KK j) ^ 2 =
      4 * Km ^ 2 * ∑ j ∈ Finset.Ioo 1 k, w j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Ioo.1 hj
    simp only [KK]
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
    ring
  have h4 : KK 1 = Ki := by simp [KK]
  have h5 : KK k = Ko := by
    simp only [KK]
    rw [ite_eq_right (by lia)]
    simp
  rw [h3, h4, h5]
  set S := ∑ j ∈ Finset.Ioo 1 k, w j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have e1 : 0 ≤ (C₀ : ℝ) * (Ko ^ 2 * w 1 ^ 2) := by positivity
  have e2 : 0 ≤ (C₀ : ℝ) * (Ki ^ 2 * w k ^ 2) := by positivity
  push_cast
  linarith [sq_nonneg (w 1), sq_nonneg (w k)]

/-- The condition on the angles of the two points on one circle. -/
private def Apart (ρ : ℝ) (q : ℤˣ → ℝ) : Prop :=
  0 ≤ q (-1) - q 1 ∧ q (-1) - q 1 ≤ 2 * Real.pi ∧ Real.cos (q (-1) - q 1) ≤ 1 - ρ ^ 2 / 2

/-- (6.9), §6.5: on the curve of the sign `σ` the function `σ H` is nonnegative, and away from the
ends it is at least `2 w_j (3^j r)^γ` in the annulus `j`. -/
private theorem total_on_curve {γ ρ r : ℝ} {k : ℕ} {w : ℕ → ℝ} {qi qo : ℤˣ → ℝ} (hρ : 0 < ρ)
    (hρ4 : ρ ≤ 1 / 4) (hr : 0 < r) (hk : 2 ≤ k) (hw : ∀ j ∈ Icc 1 k, 1 ≤ w j) (hi : Apart ρ qi)
    (ho : Apart ρ qo) (σ : ℤˣ) {s : ℝ} (hs : 0 < s) :
    0 ≤ ((σ : ℤ) : ℝ) * total γ ρ r k w qi qo (polar s (ang k r qi qo σ s)) ∧
      ∀ j ∈ Icc 1 k, scl r (j - 1) ≤ s → s ≤ scl r j → (1 + ρ) * r ≤ s → s ≤ (1 - ρ) * scl r k →
        2 * w j * scl r j ^ γ ≤
          ((σ : ℤ) : ℝ) * total γ ρ r k w qi qo (polar s (ang k r qi qo σ s)) := by
  set z := polar s (ang k r qi qo σ s) with hz
  have hval : ((σ : ℤ) : ℝ) * total γ ρ r k w qi qo z = ∑ i : Fin k,
      2 * w (i + 1) * scl r (i + 1) ^ γ * (((σ : ℤ) : ℝ) *
        fn ρ k qi qo (i + 1) ((scl r (i + 1))⁻¹ • z)) := by
    rw [total, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ i : Fin k, 0 ≤ 2 * w (i + 1) * scl r (i + 1) ^ γ * (((σ : ℤ) : ℝ) *
      fn ρ k qi qo (i + 1) ((scl r (i + 1))⁻¹ • z)) := fun i => by
    have h1 : 1 ≤ w (i + 1) := hw _ ⟨by lia, by lia⟩
    have h2 := (fn_on_curve hρ hρ4 hr hk hi ho (show 1 ≤ (i : ℕ) + 1 by lia) (by lia) σ hs).1
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (scl_pos hr _).le _)) h2
  rw [hval]
  refine ⟨Finset.sum_nonneg fun i _ => hterm i, fun j hj h1 h2 h5 h6 => ?_⟩
  have h7 := (fn_on_curve hρ hρ4 hr hk hi ho hj.1 hj.2 σ hs).2 h1 h2 h5 h6
  have hj' : j - 1 < k := by have := hj.1; have := hj.2; lia
  have hjj : j - 1 + 1 = j := Nat.sub_add_cancel hj.1
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ ⟨j - 1, hj'⟩))
  simp only [hjj]
  have h8 := hw j hj
  have h9 : 0 ≤ scl r j ^ γ := Real.rpow_nonneg (scl_pos hr j).le γ
  exact le_mul_of_one_le_right (mul_nonneg (by linarith) h9) h7

/-- The first part of the curve is straight, proof of Lemma 6.7. -/
private theorem ang_first {k : ℕ} {r s : ℝ} (qi qo : ℤˣ → ℝ) (σ : ℤˣ) (hr : 0 < r) (hk : 2 ≤ k)
    (h : s ≤ 5 / 4 * r) : ang k r qi qo σ s = qi σ := by
  have h6 : tOut (s / scl r 1) = 0 := tOut_zero (by
    rw [scl, pow_one, div_le_iff₀ (by positivity)]
    linarith)
  have h7 : tOut (s / scl r k) = 0 := tOut_zero (by
    have := scl_mono hr hk
    rw [scl_succ, scl, pow_one] at this
    rw [div_le_iff₀ (scl_pos hr k)]
    linarith)
  rw [ang, tIn, h6, h7]
  ring

/-- The last part of the curve is straight, proof of Lemma 6.7. -/
private theorem ang_last {k : ℕ} {r s : ℝ} (qi qo : ℤˣ → ℝ) (σ : ℤˣ) (hr : 0 < r) (hk : 2 ≤ k)
    (h : 3 / 4 * scl r k ≤ s) : ang k r qi qo σ s = qo σ := by
  have h1 := scl_mono hr hk
  have h2 := scl_pos hr 1
  rw [scl_succ] at h1
  have h6 : tOut (s / scl r 1) = 1 := tOut_one (by
    rw [le_div_iff₀ h2]
    linarith)
  have h7 : tOut (s / scl r k) = 1 := tOut_one (by
    rw [le_div_iff₀ (scl_pos hr k)]
    linarith)
  rw [ang, tIn, h6, h7]
  ring

private theorem continuous_polar_ang (k : ℕ) (r : ℝ) (qi qo : ℤˣ → ℝ) (σ : ℤˣ) :
    Continuous fun s => polar s (ang k r qi qo σ s) := by
  have h1 : Continuous tOut := contDiff_tOut.continuous
  have h2 : Continuous tIn := contDiff_tIn.continuous
  have h3 : Continuous (ang k r qi qo σ) := by
    unfold ang
    fun_prop
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_id.mul (Real.continuous_cos.comp h3)
  · exact continuous_id.mul (Real.continuous_sin.comp h3)

/-- The angles of the points on one circle, for both signs. -/
private theorem exists_apart {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) {x : ℤˣ → Plane}
    (hx : ∀ σ, ‖x σ‖ = R) (h : ρ * R ≤ ‖x 1 - x (-1)‖) : ∃ q : ℤˣ → ℝ, Apart ρ q ∧
      (∀ σ, x σ = polar R (q σ)) ∧
      (q 1, q (-1)) ∈ Icc 0 (4 * Real.pi) ×ˢ Icc 0 (4 * Real.pi) := by
  obtain ⟨α, α', hα, hα', hαm, hαm', h1, h2, h3⟩ := exists_angles hR hρ (hx 1) (hx (-1)) h
  have hq1 : (if (1 : ℤˣ) = 1 then α else α') = α := by simp
  have hq2 : (if (-1 : ℤˣ) = 1 then α else α') = α' := by simp
  refine ⟨fun σ => if σ = 1 then α else α', ?_, fun σ => ?_, ?_⟩
  · rw [Apart, hq1, hq2]
    exact ⟨h1, h2, h3⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · exact hα.trans (congrArg _ hq1.symm)
    · exact hα'.trans (congrArg _ hq2.symm)
  · change ((if (1 : ℤˣ) = 1 then α else α'), (if (-1 : ℤˣ) = 1 then α else α')) ∈ _
    rw [hq1, hq2]
    exact ⟨hαm, hαm'⟩

end Curves

open Curves

/-- **Lemma 6.7**, §6.5. -/
theorem CurveShift.proof : CurveShift.Stmt := by
  intro a b ha hb
  obtain ⟨C₀, hC₀⟩ := BumpSumNorm.proof (min a (1 - b)) (lt_min ha (by linarith))
  obtain ⟨Km, hKm, hmid⟩ := exists_norm_bound SobolevTools.proof (c := fun _ => 1)
    (t := fun _ => 0) contDiff_const contDiff_const (isCompact_singleton (x := ((0, 0) : ℝ × ℝ)))
  refine ⟨8 * C₀ * Km ^ 2 + 1, by positivity, fun ρ hρ => ?_⟩
  have hQc : IsCompact (Icc 0 (4 * Real.pi) ×ˢ Icc 0 (4 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨Ki, hKi, hin⟩ := exists_norm_bound SobolevTools.proof (contDiff_cIn ρ) contDiff_tIn hQc
  obtain ⟨Ko, hKo, hout⟩ :=
    exists_norm_bound SobolevTools.proof (contDiff_cOut ρ) contDiff_tOut hQc
  refine ⟨8 * C₀ * (Ki ^ 2 + Ko ^ 2) + 1, by positivity, ?_⟩
  intro γ hγ k r w x y hk hr hw hxy hx hy
  have hγ' : γ ∈ Icc (min a (1 - b)) (1 - min a (1 - b)) :=
    ⟨(min_le_left _ _).trans hγ.1, by linarith [min_le_right a (1 - b), hγ.2]⟩
  have hsk : scl r k = 3 ^ k * r := rfl
  obtain ⟨qi, hqi, hxσ, hiQ⟩ := exists_apart hr hρ.1 (fun σ => (hxy σ).1) hx
  obtain ⟨qo, hqo, hyσ, hoQ⟩ := exists_apart (scl_pos hr k) hρ.1 (fun σ => (hxy σ).2) hy
  have hz : ∀ z : Plane, ‖z‖ ≤ r ∨ 3 ^ k * r ≤ ‖z‖ → total γ ρ r k w qi qo z = 0 :=
    fun z hz => total_eq_zero hρ.1 hr hk hz
  have hrk : 9 * r ≤ scl r k := by
    refine le_trans (le_of_eq ?_) (scl_mono hr hk)
    simp only [scl]
    ring
  refine ⟨⟨total γ ρ r k w qi qo, (contDiff_total γ ρ r k w qi qo).continuous⟩,
    fun σ s => polar s (ang k r qi qo σ s), contDiff_total γ ρ r k w qi qo, ?_, hz,
    total_norm hr hk hKi hKo hKm (hin _ hiQ) (hout _ hoQ) (hmid _ rfl) (hC₀ γ hγ'),
    fun σ => ⟨(continuous_polar_ang k r qi qo σ).continuousOn, ?_, ?_, fun s hs => ?_⟩⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (3 ^ k * r)) fun z h => ?_
    refine hz z (Or.inr ?_)
    rw [mem_closedBall_zero_iff, not_le] at h
    exact h.le
  · simp only [ang_first qi qo σ hr hk (show r ≤ 5 / 4 * r by linarith), hxσ]
  · simp only [ang_last qi qo σ hr hk (show 3 / 4 * scl r k ≤ 3 ^ k * r by linarith), hyσ, hsk]
  have hs0 : 0 < s := hr.trans_le hs.1
  obtain ⟨hv0, hv⟩ := total_on_curve (γ := γ) hρ.1 hρ.2 hr hk hw hqi hqo σ hs0
  refine ⟨norm_polar hs0.le _, hv0, fun j hj h1 h2 h3 h4 => hv j hj h1 h2 ?_ ?_⟩
  · by_contra! h
    have h5 := ang_first qi qo σ hr hk (show s ≤ 5 / 4 * r by nlinarith [hρ.2])
    simp only [h5] at h3
    rw [hxσ, norm_polar_sub, abs_of_nonneg (by linarith [hs.1])] at h3
    linarith
  · by_contra! h
    have h5 := ang_last qi qo σ hr hk (show 3 / 4 * scl r k ≤ s by
      nlinarith [hρ.2, scl_pos hr k])
    simp only [h5] at h4
    have h9 : s ≤ scl r k := hs.2
    rw [← hsk, hyσ, norm_polar_sub, abs_of_nonpos (by linarith)] at h4
    linarith

end PlanarASD
