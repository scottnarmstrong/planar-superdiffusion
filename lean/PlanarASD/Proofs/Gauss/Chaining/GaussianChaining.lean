module

public import PlanarASD.Statements.Background.Gauss.Field
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import PlanarASD.Proofs.Gauss.Chaining.Dyadic

/-! # The chaining bound for a Gaussian field on a square

Proof of `GaussianChaining.Stmt` ((4.5), proof of Lemma 4.2). The
proof is the dyadic chaining with Gaussian tails: on the grid of level `n` there are at most
`196 · 4^n` pairs of neighbours, and each of the increments exceeds `a t 2^(-nβ) / K` with
probability at most `2 exp (-κ t² 4^(nb))`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarASD

namespace Chaining

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The two-sided tail of a centred normal variable whose variance is at most `c`. -/
theorem measure_abs_gt_le [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P)
    (h0 : ∫ ω, Z ω ∂P = 0) {c : ℝ≥0} (hc : ∫ ω, Z ω ^ 2 ∂P ≤ c) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u < |Z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * c))) := by
  have hm : AEMeasurable Z P := hZ.aemeasurable
  set v := Var[Z; P].toNNReal with hv
  have hvc : v ≤ c := by
    rw [hv, variance_of_integral_eq_zero hm h0]
    exact Real.toNNReal_le_iff_le_coe.2 hc
  have hmap : P.map Z = gaussianReal 0 v := by rw [hZ.map_eq_gaussianReal, h0]
  have hid : HasSubgaussianMGF id c (gaussianReal 0 v) := by
    refine ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => ?_⟩
    rw [mgf_id_gaussianReal]
    simp only [zero_mul, zero_add]
    refine Real.exp_le_exp.2 ?_
    have : (v : ℝ) ≤ c := hvc
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right this (sq_nonneg _)) zero_le_two
  have hsub : HasSubgaussianMGF Z c P := by
    refine (HasSubgaussianMGF.id_map_iff hm).1 ?_
    rwa [hmap]
  have h1 := hsub.measure_ge_le hu
  have h2 := hsub.neg.measure_ge_le hu
  have hsplit : {ω | u < |Z ω|} ⊆ {ω | u ≤ Z ω} ∪ {ω | u ≤ (-Z) ω} := fun ω hω => by
    rcases lt_abs.1 (show u < |Z ω| from hω) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine add_le_add ?_ ?_
  · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h1
  · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h2

/-- The point of the square `[-1,1]²` that corresponds to a point of the unit cube. -/
private noncomputable def squarePoint (u : Fin 2 → ℝ) : Plane := WithLp.toLp 2 fun i => 2 * u i - 1

private theorem abs_squarePoint_le {u : Fin 2 → ℝ} (hu : u ∈ Cube 2) (i : Fin 2) :
    |squarePoint u i| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ u i := hu.1 i
  have h1 : u i ≤ (1 : ℝ) := hu.2 i
  change |2 * u i - 1| ≤ 1
  rw [abs_le]
  constructor <;> linarith

private theorem continuous_squarePoint : Continuous squarePoint := by
  unfold squarePoint
  fun_prop

private theorem norm_sq_squarePoint_sub (u v : Fin 2 → ℝ) :
    ‖squarePoint u - squarePoint v‖ ^ 2 = 4 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (2 * u 0 - 1 - (2 * v 0 - 1)) ^ 2 + (2 * u 1 - 1 - (2 * v 1 - 1)) ^ 2 = _
  ring

private theorem norm_squarePoint_sub_le (u v : Fin 2 → ℝ) :
    ‖squarePoint u - squarePoint v‖ ≤ 3 * dist u v := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h : ∀ i, (u i - v i) ^ 2 ≤ dist u v ^ 2 := fun i => by
    have h := dist_le_pi_dist u v i
    rw [Real.dist_eq] at h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [norm_sq_squarePoint_sub]
  nlinarith [h 0, h 1, sq_nonneg (dist u v)]

private theorem two_mul_dist_le (u v : Fin 2 → ℝ) :
    2 * dist u v ≤ ‖squarePoint u - squarePoint v‖ := by
  have h : dist u v ≤ ‖squarePoint u - squarePoint v‖ / 2 := by
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    have hi := PiLp.norm_apply_le (squarePoint u - squarePoint v) i
    change ‖(2 * u i - 1) - (2 * v i - 1)‖ ≤ _ at hi
    rw [show (2 * u i - 1) - (2 * v i - 1) = 2 * (u i - v i) by ring, norm_mul,
      Real.norm_ofNat, Real.norm_eq_abs] at hi
    rw [Real.dist_eq]
    linarith
  linarith

private theorem card_nearby_two (n : ℕ) : Fintype.card (Nearby 2 n) ≤ 196 * 4 ^ n := by
  refine (card_nearby_le 2 n).trans ?_
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h2]
  calc ((2 ^ n + 1) * 7) ^ 2 ≤ (14 * 2 ^ n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 196 * (2 ^ n) ^ 2 := by ring

end Chaining

open Chaining

/-- The chaining bound (4.5) for a continuous centred Gaussian field. -/
theorem GaussianChaining.proof : GaussianChaining.Stmt := by
  intro b hb
  set σ := (2 : ℝ)⁻¹ ^ b with hσ
  set K := 2 * (1 + 2 * σ / (1 - σ)) with hK
  have hσ₀ : 0 ≤ σ := Real.rpow_nonneg (by norm_num) _
  have hσ₁ : σ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb
  have hK0 : 0 < K := by
    have : 0 ≤ 2 * σ / (1 - σ) := div_nonneg (by linarith) (by linarith)
    rw [hK]; linarith
  set κ := (162 * K ^ 2)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set T2 := Real.log 8 / (κ * b * Real.log 4) with hT2
  refine ⟨κ, max 784 (Real.exp (κ * T2)), hκ0,
    fun β β' hbβ hββ' hβ' Ω _ P G hG hG0 hGc a ha hinc t ht => ?_⟩
  have := hG.isProbabilityMeasure
  have hC0 : 0 ≤ max 784 (Real.exp (κ * T2)) := le_trans (by norm_num) (le_max_left _ _)
  rcases lt_or_ge (t ^ 2) T2 with htT | htT
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : 1 ≤ Real.exp (κ * T2) * Real.exp (-κ * t ^ 2) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left htT.le hκ0.le
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hβ0 : 0 < β := lt_of_lt_of_le hb hbβ
  have hβ'0 : 0 < β' := by linarith
  have hβ1 : β ≤ 1 := by linarith
  set ρ := (2 : ℝ)⁻¹ ^ β with hρ
  set A := a * t / K with hA
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg ha.le ht) hK0.le
  set bad : (n : ℕ) → Nearby 2 n → Set Ω := fun n q =>
    {ω | A * ρ ^ n < |G (squarePoint (gridPoint q.val.1)) ω -
      G (squarePoint (gridPoint q.val.2)) ω|} with hbad
  -- the event of the statement is contained in the union of the bad events
  have hsub : {ω | ∃ x y : Plane, (∀ i, |x i| ≤ 1) ∧ (∀ i, |y i| ≤ 1) ∧
      a * t * ‖x - y‖ ^ β < |G x ω - G y ω|} ⊆ ⋃ n, ⋃ q, bad n q := by
    rintro ω ⟨x, y, hx, hy, hxy⟩
    by_contra hc
    simp only [mem_iUnion, not_exists] at hc
    have hsq : ∀ z : Plane, (∀ i, |z i| ≤ 1) →
        ∃ u ∈ Cube 2, squarePoint u = z := by
      intro z hz
      refine ⟨fun i => (z i + 1) / 2, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · have := (abs_le.1 (hz i)).1
        exact div_nonneg (by linarith) zero_le_two
      · have := (abs_le.1 (hz i)).2
        exact (div_le_one two_pos).2 (by linarith)
      · ext i
        change 2 * ((z i + 1) / 2) - 1 = z i
        ring
    obtain ⟨u, hu, rfl⟩ := hsq x hx
    obtain ⟨v, hv, rfl⟩ := hsq y hy
    have hF : Continuous fun w => G (squarePoint w) ω := (hGc ω).comp continuous_squarePoint
    have h := holder_of_grid (F := fun w => G (squarePoint w) ω) (A := A) hF.continuousOn hb hbβ
      hβ1 hA0 (fun n q => not_lt.1 (hc n q)) hu hv
    rw [← hσ, ← hK, hA, div_mul_cancel₀ _ hK0.ne'] at h
    refine absurd hxy (not_lt.2 (h.trans ?_))
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg ?_ hβ0.le)
      (mul_nonneg ha.le ht)
    exact le_trans (by linarith [dist_nonneg (x := u) (y := v)]) (two_mul_dist_le u v)
  set r := Real.exp (-(κ * t ^ 2 * b * Real.log 4)) with hr
  have hr8 : r ≤ 1 / 8 := by
    have h1 : Real.log 8 ≤ κ * t ^ 2 * b * Real.log 4 := by
      have h2 := (div_le_iff₀ (by positivity : 0 < κ * b * Real.log 4)).1 htT
      linarith
    rw [hr, show (1 / 8 : ℝ) = Real.exp (-Real.log 8) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
    exact Real.exp_le_exp.2 (neg_le_neg h1)
  -- one pair of neighbours of level `n`
  have hpair : ∀ n (q : Nearby 2 n),
      P (bad n q) ≤ ENNReal.ofReal (2 * (Real.exp (-κ * t ^ 2) * r ^ n)) := by
    intro n q
    set x := squarePoint (gridPoint q.val.1) with hx
    set y := squarePoint (gridPoint q.val.2) with hy
    have hxm : ∀ i, |x i| ≤ 1 := abs_squarePoint_le (gridPoint_mem _)
    have hym : ∀ i, |y i| ≤ 1 := abs_squarePoint_le (gridPoint_mem _)
    have hmesh : 0 < mesh n := mesh_pos n
    have hdist : ‖x - y‖ ≤ 9 * mesh n := by
      refine (norm_squarePoint_sub_le _ _).trans ?_
      linarith [nearby_dist q]
    set c : ℝ≥0 := (81 * a ^ 2 * mesh n ^ (2 * β')).toNNReal with hc
    have hcr : (c : ℝ) = 81 * a ^ 2 * mesh n ^ (2 * β') :=
      Real.coe_toNNReal _ (by positivity)
    have hvar : ∫ ω, (G x ω - G y ω) ^ 2 ∂P ≤ c := by
      refine (hinc x y hxm hym).trans ?_
      have h9 : (9 : ℝ) ^ (2 * β') ≤ 81 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 * β' ≤ 2)).trans_eq
          (by norm_num)
      have h1 : ‖x - y‖ ^ (2 * β') ≤ 81 * mesh n ^ (2 * β') := by
        refine (Real.rpow_le_rpow (norm_nonneg _) hdist (by positivity)).trans ?_
        rw [Real.mul_rpow (by norm_num) hmesh.le]
        exact mul_le_mul_of_nonneg_right h9 (by positivity)
      rw [hcr]
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg a)).trans_eq (by ring)
    have hZ : HasGaussianLaw (fun ω => G x ω - G y ω) P := hG.hasGaussianLaw_sub
    have h0 : ∫ ω, G x ω - G y ω ∂P = 0 := by
      rw [integral_sub (hG.hasGaussianLaw_eval x).integrable
        (hG.hasGaussianLaw_eval y).integrable, hG0, hG0, sub_zero]
    refine (measure_abs_gt_le hZ h0 hvar (mul_nonneg hA0 (pow_nonneg hρ0 n))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two))
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hgrow : 1 + n * (b * Real.log 4) ≤ (4 : ℝ) ^ ((n : ℝ) * b) := by
      rw [Real.rpow_def_of_pos (by norm_num),
        show Real.log 4 * ((n : ℝ) * b) = n * (b * Real.log 4) by ring, add_comm]
      exact Real.add_one_le_exp _
    have hratio : (4 : ℝ) ^ ((n : ℝ) * b) * mesh n ^ (2 * β') ≤ (ρ ^ n) ^ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ)⁻¹ ^ (-2 : ℝ) := by
        rw [Real.rpow_neg_eq_inv_rpow, inv_inv]; norm_num
      have e1 : (4 : ℝ) ^ ((n : ℝ) * b) * mesh n ^ (2 * β') =
          (2 : ℝ)⁻¹ ^ (-2 * ((n : ℝ) * b) + n * (2 * β')) := by
        have hm : mesh n = (2 : ℝ)⁻¹ ^ (n : ℝ) := by rw [Real.rpow_natCast]; rfl
        rw [h4, hm, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
      have e2 : (ρ ^ n) ^ 2 = (2 : ℝ)⁻¹ ^ (β * n * 2) := by
        rw [hρ, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num), Nat.cast_mul, Nat.cast_ofNat,
          mul_assoc]
      rw [e1, e2]
      refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
      have := mul_le_mul_of_nonneg_left hββ' (Nat.cast_nonneg (α := ℝ) n)
      linarith
    have hkey : κ * t ^ 2 * (1 + n * (b * Real.log 4)) ≤ (A * ρ ^ n) ^ 2 / (2 * c) := by
      have hden : (0 : ℝ) < 2 * c := by
        rw [hcr]; positivity
      rw [le_div_iff₀ hden, hcr]
      have e : κ * t ^ 2 * (1 + n * (b * Real.log 4)) * (2 * (81 * a ^ 2 * mesh n ^ (2 * β'))) =
          A ^ 2 * ((1 + n * (b * Real.log 4)) * mesh n ^ (2 * β')) := by
        rw [hκ, hA]
        field_simp
        ring
      rw [e, mul_pow]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hratio) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hgrow (by positivity)
    rw [neg_div]
    linarith
  -- the sum over all levels
  have hlevel : ∀ n, P (⋃ q, bad n q) ≤
      ENNReal.ofReal (392 * Real.exp (-κ * t ^ 2) * (1 / 2) ^ n) := by
    intro n
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun q _ => hpair n q).trans ?_)
    rw [Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (Fintype.card (Nearby 2 n) : ℝ) ≤ 196 * 4 ^ n := by
      exact_mod_cast card_nearby_two n
    have hr4 : (4 : ℝ) ^ n * r ^ n ≤ (1 / 2) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by linarith) n
    have hr0 : 0 ≤ r ^ n := pow_nonneg (Real.exp_pos _).le n
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left hr4
      (by positivity : (0 : ℝ) ≤ 392 * Real.exp (-κ * t ^ 2))
    refine le_trans (le_of_eq (by ring)) h
  have hsum : HasSum (fun n : ℕ => 392 * Real.exp (-κ * t ^ 2) * (1 / 2) ^ n)
      (784 * Real.exp (-κ * t ^ 2)) := by
    have h := hasSum_geometric_two.mul_left (392 * Real.exp (-κ * t ^ 2))
    rwa [show 392 * Real.exp (-κ * t ^ 2) * 2 = 784 * Real.exp (-κ * t ^ 2) by ring] at h
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum hlevel).trans ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end PlanarASD
