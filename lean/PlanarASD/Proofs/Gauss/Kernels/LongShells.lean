module

public import PlanarASD.Statements.Background.Gauss.Field
import Mathlib.Data.Set.Finite.List
import PlanarASD.Proofs.Gauss.Kernels.FieldMoment
import PlanarASD.Proofs.Gauss.Kernels.Jet
import PlanarASD.Proofs.Gauss.Kernels.LongJet

/-! # The sum of the long shells is smooth

Proof of `LongShells.Stmt` (Lemma 4.1, (4.4)). The
derivatives of the sum are fields with explicit kernels, and each of them is bounded on the disk by
its value at the centre and its Hölder seminorm; both have Gaussian moments. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

namespace Kernels

/-- The exponential moment of the square of a sum of two variables. -/
private theorem exp_add_sq_le {c₁ c₂ u v : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu : 0 ≤ u)
    (hv : 0 ≤ v) : Real.exp (min c₁ c₂ / 4 * (u + v) ^ 2) ≤
      Real.exp (c₁ * u ^ 2) + Real.exp (c₂ * v ^ 2) := by
  have hm : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  rcases le_total u v with h | h
  · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
    have : (u + v) ^ 2 / 4 ≤ v ^ 2 := by nlinarith
    calc _ = min c₁ c₂ * ((u + v) ^ 2 / 4) := by ring
      _ ≤ c₂ * v ^ 2 := mul_le_mul (min_le_right _ _) this (by positivity) hc₂.le
  · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
    have : (u + v) ^ 2 / 4 ≤ u ^ 2 := by nlinarith
    calc _ = min c₁ c₂ * ((u + v) ^ 2 / 4) := by ring
      _ ≤ c₁ * u ^ 2 := mul_le_mul (min_le_left _ _) this (by positivity) hc₁.le

/-- The powers of `3` for the shells above `3 ^ n` with `n ≥ -n₁`. -/
private theorem rpow_level_le {γ d D : ℝ} (hd : 0 ≤ d) (hD : d ≤ D) {n₁ : ℕ} {n : ℤ}
    (hn : -(n₁ : ℤ) ≤ n) : (3 : ℝ) ^ (2 * (γ - 1 - d) * n) ≤
      ((3 : ℝ) ^ (D * n₁) * (3 : ℝ) ^ (-((1 - γ) * n))) ^ 2 := by
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hn' : -(n₁ : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ d * (n + n₁) := mul_nonneg hd (by linarith)
  have h2 : 0 ≤ (D - d) * n₁ := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  push_cast
  nlinarith

/-- The supremum of one derivative on a disk. -/
private theorem exists_jet_sup {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {b : ℝ} (hb : 0 < b) (n₁ : ℕ) (R : ℝ) :
    ∃ (c K : ℝ) (g : List (Fin 2) → ℝ), 0 < c ∧ 0 ≤ K ∧ (∀ l, 0 < g l) ∧ ∀ l, ∀ γ ∈ Icc b (1 - b),
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {W : NoiseSpace μ → Ω → ℝ}, IsIsonormal W P → ∀ {n : ℤ} {Y : Ω → C(Plane, ℝ)},
        -(n₁ : ℤ) ≤ n → IsFieldOf (jetKernel γ φ n l) W P Y → ∀ z : Plane,
        ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧
          (∀ᵐ ω ∂P, ∀ y ∈ Metric.closedBall z R, |Y ω y - if l = [] then Y ω z else 0| ≤
            (3 : ℝ) ^ (-((1 - γ) * n)) * (g l * X ω)) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω ^ 2)) ∂P ≤ ENNReal.ofReal K := by
  obtain ⟨c₁, K₁, hc₁, hK₁, hold⟩ := exists_field_holder (b := 1 / 2) (by norm_num)
  obtain ⟨c₂, K₂, hc₂, hK₂, hval⟩ := exists_value_moment
  have hsm := partialDeriv_smooth hφ.contDiff hφ.hasCompactSupport
  have hbd := fun l : List (Fin 2) =>
    exists_long_bound hμ hb (hsm l).1 (hsm l).2 ((l.length : ℝ) + 1)
  choose A hA hbd using hbd
  set s := 1 + |R| with hs
  have hs1 : 1 ≤ s := by linarith [abs_nonneg R]
  have hs0 : 0 < s := by linarith
  let g : List (Fin 2) → ℝ := fun l => (1 + A l) * s * (3 : ℝ) ^ (((l.length : ℝ) + 1) * n₁)
  have hg : ∀ l, 0 < g l := fun l => by have := hA l; positivity
  refine ⟨min c₁ c₂ / 4, K₁ + K₂, g, by positivity, by positivity, hg, ?_⟩
  intro l γ hγ Ω _ P _ W hW n Y hn hY z
  set G := (3 : ℝ) ^ (-((1 - γ) * n)) with hG
  have hG0 : 0 < G := by positivity
  have hAl := hA l
  have hl0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hρ : |γ - l.length| ≤ (l.length : ℝ) + 1 := by
    rw [abs_le]; constructor <;> linarith [hγ.1, hγ.2]
  have ha0 : 0 < G * g l := mul_pos hG0 (hg l)
  -- the constants at the level `n`
  have hconst : ∀ d : ℝ, 0 ≤ d → d ≤ (l.length : ℝ) + 1 →
      A l * (3 : ℝ) ^ (2 * (γ - 1 - d) * n) * s ^ 2 ≤ (G * g l) ^ 2 := fun d hd hd' => by
    have h1 := rpow_level_le (γ := γ) hd hd' hn
    have h2 : A l ≤ (1 + A l) ^ 2 := by nlinarith
    calc _ ≤ (1 + A l) ^ 2 *
          ((3 : ℝ) ^ (((l.length : ℝ) + 1) * n₁) * (3 : ℝ) ^ (-((1 - γ) * n))) ^ 2 * s ^ 2 := by
          gcongr
      _ = _ := by simp only [g, hG]; ring
  obtain ⟨N, hN, hN0, hNb, hNe⟩ := hold (1 / 2) 1 le_rfl (by norm_num) le_rfl hW hY z s (G * g l)
    ha0 fun x y => Or.inl (by
      simp only [jetKernel_sub]
      refine ((hbd l _ hρ n (z + s • x) (z + s • y)).2.1 (by linarith [hγ.2])).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have e : z + s • x - (z + s • y) = s • (x - y) := by module
      have e2 : γ - l.length - 1 = γ - 1 - l.length := by ring
      rw [e, e2, norm_smul, Real.norm_of_nonneg hs0.le, mul_one, Real.rpow_two, mul_pow,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hconst _ hl0 (by linarith)) (by positivity))
  have hball : ∀ᵐ ω ∂P, ∀ y ∈ Metric.closedBall z R, |Y ω y - Y ω z| ≤ G * g l * N ω := by
    filter_upwards [hNb] with ω h y hy
    have hy' : ‖y - z‖ ≤ R := mem_closedBall_iff_norm.1 hy
    have hx1 : ‖s⁻¹ • (y - z)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_le_one₀ hs0]
      linarith [le_abs_self R]
    have h1 := h (s⁻¹ • (y - z)) 0 hx1 (by simp)
    rw [smul_inv_smul₀ hs0.ne', smul_zero, add_zero, add_sub_cancel, sub_zero] at h1
    refine h1.trans (mul_le_of_le_one_right (mul_nonneg ha0.le (hN0 ω)) ?_)
    exact Real.rpow_le_one (norm_nonneg _) hx1 (by norm_num)
  have hYz : Measurable fun ω => Y ω z :=
    (continuous_eval_const z).measurable.comp hY.measurable
  rcases eq_or_ne l [] with rfl | hl
  · refine ⟨N, hN, hN0, ?_, ?_⟩
    · filter_upwards [hball] with ω h y hy
      rw [ite_eq_left rfl, ← mul_assoc]
      exact h y hy
    · refine le_trans (lintegral_mono fun ω => ?_)
        (hNe.trans (ENNReal.ofReal_le_ofReal (by linarith)))
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have := min_le_left c₁ c₂
      gcongr
      linarith
  · have hlen : (1 : ℝ) ≤ l.length := by exact_mod_cast List.length_pos_iff.2 hl
    have hVe := hval hW (.of_field hY z) hYz (G * g l) ha0 (by
      rw [jetKernel_of_ne hl]
      refine ((hbd l _ hρ n z z).1 (by linarith [hγ.2])).trans (ENNReal.ofReal_le_ofReal ?_)
      have e2 : γ - l.length = γ - 1 - (l.length - 1) := by ring
      rw [e2]
      refine le_trans ?_ (hconst ((l.length : ℝ) - 1) (by linarith) (by linarith))
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs1))
    refine ⟨fun ω => N ω + |Y ω z| / (G * g l), by fun_prop,
      fun ω => add_nonneg (hN0 ω) (by positivity), ?_, ?_⟩
    · filter_upwards [hball] with ω h y hy
      rw [ite_eq_right hl, sub_zero, ← mul_assoc, mul_add, mul_div_cancel₀ _ ha0.ne']
      have h1 := h y hy
      have h2 := abs_sub_abs_le_abs_sub (Y ω y) (Y ω z)
      linarith
    · have hpt : ∀ ω, _ := fun ω => ENNReal.ofReal_le_ofReal
        (exp_add_sq_le hc₁ hc₂ (hN0 ω) (show 0 ≤ |Y ω z| / (G * g l) by positivity))
      refine (lintegral_mono hpt).trans ?_
      simp only [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      rw [lintegral_add_left (by fun_prop), ENNReal.ofReal_add hK₁ hK₂]
      exact add_le_add hNe hVe

/-- A power of a sum of nonnegative terms. -/
private theorem sum_pow_le_card {ι : Type*} {F : Finset ι} (hF : F.Nonempty) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (q : ℕ) :
    (∑ i ∈ F, x i) ^ q ≤ (F.card : ℝ) ^ q * ∑ i ∈ F, x i ^ q := by
  obtain ⟨i₀, hi₀, hmax⟩ := F.exists_max_image x hF
  have h1 : ∑ i ∈ F, x i ≤ F.card * x i₀ := by
    simpa using Finset.sum_le_card_nsmul F x (x i₀) hmax
  calc _ ≤ ((F.card : ℝ) * x i₀) ^ q :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hx i) h1 q
    _ = (F.card : ℝ) ^ q * x i₀ ^ q := mul_pow _ _ _
    _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun i => x i ^ q) (fun i _ => pow_nonneg (hx i) q) hi₀

/-- The moments of a weighted sum of variables with an exponential moment. -/
private theorem lintegral_sum_pow_le {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Finset ι} (hF : F.Nonempty) {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hX0 : ∀ i ω, 0 ≤ X i ω) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (h : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X i ω ^ 2)) ∂P ≤ ENNReal.ofReal K) (q : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ F, w i * X i ω) ^ q) ∂P ≤ ENNReal.ofReal
      ((F.card : ℝ) ^ q * ∑ i ∈ F, w i ^ q * (1 + q.factorial / c ^ q) * K) := by
  set M : ℝ := 1 + q.factorial / c ^ q with hM
  have hM0 : 0 ≤ M := by positivity
  have hpt : ∀ ω, ENNReal.ofReal ((∑ i ∈ F, w i * X i ω) ^ q) ≤
      ∑ i ∈ F, ENNReal.ofReal ((F.card : ℝ) ^ q * (w i ^ q * M)) *
        ENNReal.ofReal (Real.exp (c * X i ω ^ 2)) := fun ω => by
    have hw' : ∀ i, 0 ≤ w i ^ q := fun i => pow_nonneg (hw i) q
    simp only [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (Nat.cast_nonneg F.card) q)
      (mul_nonneg (hw' _) hM0))]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hw' i; positivity]
    refine ENNReal.ofReal_le_ofReal ((sum_pow_le_card hF
      (fun i => mul_nonneg (hw i) (hX0 i ω)) q).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow, mul_assoc, mul_assoc]
    have := pow_le_exp_sq hc q (X i ω)
    have := hw' i
    gcongr
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun i _ => by have := hX i; fun_prop, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hw i; positivity]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hw i
  have e : (F.card : ℝ) ^ q * (w i ^ q * M * K) = (F.card : ℝ) ^ q * (w i ^ q * M) * K := by ring
  rw [lintegral_const_mul _ (by have := hX i; fun_prop), e,
    ENNReal.ofReal_mul (p := (F.card : ℝ) ^ q * (w i ^ q * M)) (by positivity)]
  exact mul_le_mul_right (h i) _

end Kernels

open Kernels

/-- (4.4): the sum of the long shells is smooth, with moments of its derivatives. -/
theorem LongShells.proof : LongShells.Stmt := by
  intro φ μ _ hφ hμ b hb m q n₁ R
  obtain ⟨c, K, g, hc, hK, hg, hsup⟩ := exists_jet_sup hφ hμ hb n₁ R
  set F : Finset (List (Fin 2)) := (List.finite_length_le (Fin 2) m).toFinset with hF
  have hmem : ∀ l : List (Fin 2), l ∈ F ↔ l.length ≤ m := fun l => by simp [hF]
  have hFn : F.Nonempty := ⟨[], (hmem _).2 (Nat.zero_le _)⟩
  let w : List (Fin 2) → ℝ := fun l => 2 ^ m * g l
  have hw : ∀ l, 0 ≤ w l := fun l => by have := (hg l).le; positivity
  refine ⟨(F.card : ℝ) ^ q * ∑ l ∈ F, w l ^ q * (1 + q.factorial / c ^ q) * K, ?_⟩
  intro γ hγ Ω _ P _ W hW n Z hn hZ
  obtain ⟨Y, hY0, hY, hYeq⟩ := exists_jet hφ hμ
    (show γ ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hγ.1], by linarith [hγ.2]⟩) hW hZ
  have hcont : ∀ ω l, Continuous fun x => Y l ω x := fun ω l => (Y l ω).continuous
  refine ⟨?_, fun z => ?_⟩
  · filter_upwards [hYeq] with ω h
    have := contDiff_jet (Y := fun l x => Y l ω x) (hcont ω) h m []
    simpa only [hY0] using this
  choose X hX hX0 hXb hXe using fun l => hsup l γ hγ hW hn (hY l) z
  set G := (3 : ℝ) ^ (-((1 - γ) * n)) with hG
  have hG0 : 0 < G := by positivity
  refine ⟨fun ω => G * ∑ l ∈ F, w l * X l ω, by fun_prop, ?_, ?_⟩
  · filter_upwards [hYeq, ae_all_iff.2 hXb] with ω h hb' j hj x hx
    set S := ∑ l ∈ F, g l * X l ω with hS
    have hSl : ∀ l ∈ F, G * (g l * X l ω) ≤ G * S := fun l hl =>
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => g l * X l ω)
        (fun l _ => mul_nonneg (hg l).le (hX0 l ω)) hl) hG0.le
    have hS0 : 0 ≤ G * S := mul_nonneg hG0.le
      (Finset.sum_nonneg fun l _ => mul_nonneg (hg l).le (hX0 l ω))
    have e : G * ∑ l ∈ F, w l * X l ω = 2 ^ m * (G * S) := by
      simp only [w, hS, mul_assoc, ← Finset.mul_sum]; ring
    rw [e]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h1 := hb' [] x hx
      rw [ite_eq_left rfl, hY0] at h1
      refine (h1.trans (hSl [] ((hmem _).2 (Nat.zero_le _)))).trans ?_
      exact le_mul_of_one_le_left hS0 (one_le_pow₀ (by norm_num))
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have e1 : fderiv ℝ (fun y => Z ω y - Z ω z) = fderiv ℝ fun y => Y [] ω y := by
        funext y; rw [fderiv_sub_const, hY0]
      rw [← norm_iteratedFDeriv_fderiv, e1, norm_iteratedFDeriv_fderiv]
      refine (norm_iteratedFDeriv_jet_le (Y := fun l x => Y l ω x) (hcont ω) h (i + 1) [] x (G * S)
        fun l' hl' => ?_).trans ?_
      · rw [List.append_nil]
        have hne : l' ≠ [] := by rintro rfl; simp at hl'
        have h1 := hb' l' x hx
        rw [ite_eq_right hne, sub_zero] at h1
        exact h1.trans (hSl l' ((hmem _).2 (hl'.trans_le hj)))
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hS0
  · have hs0 : ∀ ω, 0 ≤ ∑ l ∈ F, w l * X l ω := fun ω =>
      Finset.sum_nonneg fun l _ => mul_nonneg (hw l) (hX0 l ω)
    have hpow : G ^ q = (3 : ℝ) ^ (-((1 - γ) * q * n)) := by
      rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have e : ∀ ω, ‖G * ∑ l ∈ F, w l * X l ω‖ₑ ^ q =
        ENNReal.ofReal (G ^ q) * ENNReal.ofReal ((∑ l ∈ F, w l * X l ω) ^ q) := fun ω => by
      rw [Real.enorm_of_nonneg (mul_nonneg hG0.le (hs0 ω)),
        ← ENNReal.ofReal_pow (mul_nonneg hG0.le (hs0 ω)), mul_pow,
        ENNReal.ofReal_mul (by positivity)]
    simp only [e]
    rw [lintegral_const_mul _ (by fun_prop), ← hpow, mul_comm _ (G ^ q),
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (lintegral_sum_pow_le hFn hX hX0 hw hc hK hXe q) _

end PlanarASD
