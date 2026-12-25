module

public import PlanarASD.Proofs.Process.Whole.Exhaustion
import PlanarASD.Proofs.Process.Whole.Deficit
import PlanarASD.Proofs.PDE.Resolvent.Equation

/-! # Moments of the kernels in the plane

From the lost mass at the centre of a square (proof of Lemma 12.3) we get tails and all moments of
`T_h x`, with powers of `1 + ‖x‖` and with the factor `h^{q/2}`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Whole

namespace IsExhaustion

variable {ν : ℝ} {ψ : Plane → ℝ} {K : ℕ → ℝ → Kernel Plane Plane} {T : ℝ → Kernel Plane Plane}

/-- The tail of `T_h x`, for `h ≤ N`, at the distance `s √h`. -/
theorem tail (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt)
    (hν : 0 < ν) (hψ : IsSublinear ψ) (q : ℕ) (N : ℝ) :
    ∃ (B : ℝ) (κ : ℕ), 0 ≤ B ∧ ∀ (x : Plane) (r s : ℝ), 0 < r → r ^ 2 ≤ N → 1 ≤ s →
      T (r ^ 2) x (openSquare x (2 * (s * r)))ᶜ ≤
        ENNReal.ofReal (B * (1 + ‖x‖) ^ κ * (s ^ (q + 1))⁻¹) := by
  obtain ⟨M, β, hβ0, hβ1, hψ⟩ := hψ
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (hψ.2 0)
    simpa using this
  have hβ' : 0 < 2 * (1 - β) := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (((q : ℝ) + 2) / (2 * (1 - β)))
  have hj' : (q : ℝ) + 2 < 2 * (1 - β) * j := by
    rw [div_lt_iff₀ hβ'] at hj
    linarith
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp only [Nat.cast_zero, mul_zero] at hj'
      linarith [Nat.cast_nonneg (α := ℝ) q]
    · exact h
  obtain ⟨C, hC, hdef⟩ := centre_deficit H hE hj1
  set a : ℝ := 2 * M * (1 + 2 * √N) with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨C * (1 + a / ν) * ((ν + a) ^ 2 / ν) ^ j, 1 + 2 * j, by positivity,
    fun x r s hr hrN hs => ?_⟩
  have hs0 : 0 < s := by linarith
  have hL0 : 0 < s * r := by positivity
  set X : ℝ := 1 + ‖x‖ with hX
  have hX1 : 1 ≤ X := by linarith [norm_nonneg x]
  have hrN' : r ≤ √N := Real.le_sqrt_of_sq_le hrN
  obtain ⟨K', hK'⟩ := exists_squareKernel H hν hψ.1 (show 0 < 2 * (s * r) by positivity) x
  refine (h.compl_le H hν hψ.1 hK' (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hosc : ∀ y ∈ openSquare x (2 * (s * r)), ∀ y' ∈ openSquare x (2 * (s * r)),
      |ψ y - ψ y'| ≤ a * X * s ^ β := by
    intro y hy y' hy'
    refine (osc_le hβ0 hψ x hL0 y hy y' hy').trans ?_
    have h0 : s * r ≤ X * s * √N := by
      calc s * r ≤ s * √N := by gcongr
        _ ≤ X * (s * √N) := le_mul_of_one_le_left (by positivity) hX1
        _ = _ := by ring
    have h1 : 1 + ‖x‖ + 2 * (s * r) ≤ ((1 + 2 * √N) * X) * s := by
      have : X ≤ X * s := le_mul_of_one_le_right (by positivity) hs
      nlinarith
    have hb : 1 ≤ (1 + 2 * √N) * X := one_le_mul_of_one_le_of_one_le
      (by linarith [Real.sqrt_nonneg N]) hX1
    have h2 : (1 + ‖x‖ + 2 * (s * r)) ^ β ≤ ((1 + 2 * √N) * X) * s ^ β := by
      calc (1 + ‖x‖ + 2 * (s * r)) ^ β ≤ (((1 + 2 * √N) * X) * s) ^ β := by gcongr
        _ = ((1 + 2 * √N) * X) ^ β * s ^ β := Real.mul_rpow (by positivity) hs0.le
        _ ≤ ((1 + 2 * √N) * X) ^ (1 : ℝ) * s ^ β := by
            gcongr
        _ = _ := by rw [Real.rpow_one]
    calc 2 * M * (1 + ‖x‖ + 2 * (s * r)) ^ β ≤ 2 * M * (((1 + 2 * √N) * X) * s ^ β) := by gcongr
      _ = _ := by rw [ha]; ring
  refine (hdef ν _ (s * r) (r ^ 2) ψ x K' hν hL0 (by positivity) hψ.1 hosc hK').trans ?_
  have hsβ : 1 ≤ s ^ β := Real.one_le_rpow hs hβ0
  have hXs : 1 ≤ X * s ^ β := one_le_mul_of_one_le_of_one_le hX1 hsβ
  have h3 : 1 + a * X * s ^ β / ν ≤ (1 + a / ν) * (X * s ^ β) := by
    have e : a * X * s ^ β / ν = a / ν * (X * s ^ β) := by ring
    rw [e]
    linarith
  have h5 : ν + a * X * s ^ β ≤ (ν + a) * (X * s ^ β) := by nlinarith
  have h4 : (ν + a * X * s ^ β) ^ 2 * r ^ 2 / (ν * (s * r) ^ 2) ≤
      (ν + a) ^ 2 / ν * X ^ 2 * ((s ^ β) ^ 2 / s ^ 2) := by
    calc (ν + a * X * s ^ β) ^ 2 * r ^ 2 / (ν * (s * r) ^ 2) ≤
          ((ν + a) * (X * s ^ β)) ^ 2 * r ^ 2 / (ν * (s * r) ^ 2) := by gcongr
      _ = _ := by field_simp
  have h6 : s ^ β * ((s ^ β) ^ 2 / s ^ 2) ^ j ≤ (s ^ (q + 1))⁻¹ := by
    have e1 : (s ^ β) ^ 2 / s ^ 2 = s ^ (-(2 * (1 - β))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s,
        ← Real.rpow_sub hs0]
      congr 1
      push_cast
      ring
    rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0,
      ← Real.rpow_natCast, ← Real.rpow_neg hs0.le]
    refine Real.rpow_le_rpow_of_exponent_le hs ?_
    push_cast
    linarith
  calc C * (1 + a * X * s ^ β / ν) *
        ((ν + a * X * s ^ β) ^ 2 * r ^ 2 / (ν * (s * r) ^ 2)) ^ j
      ≤ C * ((1 + a / ν) * (X * s ^ β)) *
        ((ν + a) ^ 2 / ν * X ^ 2 * ((s ^ β) ^ 2 / s ^ 2)) ^ j := by gcongr
    _ = C * (1 + a / ν) * ((ν + a) ^ 2 / ν) ^ j * X ^ (1 + 2 * j) *
        (s ^ β * ((s ^ β) ^ 2 / s ^ 2) ^ j) := by
        rw [mul_pow, mul_pow, pow_add, pow_mul X 2 j]
        ring
    _ ≤ _ := by gcongr

/-- All moments of the increment, for `h = r² ≤ N`. -/
theorem moment (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt)
    (hν : 0 < ν) (hψ : IsSublinear ψ) (q : ℕ) (N : ℝ) :
    ∃ (B : ℝ) (κ : ℕ), 0 ≤ B ∧ ∀ (x : Plane) (r : ℝ), 0 < r → r ^ 2 ≤ N →
      ∫⁻ y, ENNReal.ofReal (‖y - x‖ ^ q) ∂(T (r ^ 2) x) ≤
        ENNReal.ofReal (B * (1 + ‖x‖) ^ κ * r ^ q) := by
  obtain ⟨B, κ, hB, htail⟩ := h.tail H hE hν hψ q N
  refine ⟨2 ^ q + 2 * (4 ^ q * B), κ, by positivity, fun x r hr hrN => ?_⟩
  set S : ℕ → Set Plane := fun i => openSquare x (2 * (2 ^ i * r)) with hS
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    (Resolvent.isOpen_openSquare _ _).measurableSet
  have hSn : ∀ i, ∀ y ∈ S i, ‖y - x‖ ≤ 2 * (2 ^ i * r) := fun i y hy => by
    have := Resolvent.openSquare_subset_closedBall _ _ hy
    rwa [Metric.mem_closedBall, dist_eq_norm, abs_of_pos (by positivity)] at this
  have hex : ∀ y, ∃ i, y ∈ S i := fun y => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖y - x‖ / r) (one_lt_two (α := ℝ))
    refine ⟨n, fun i => ?_⟩
    have h1 : |y i - x i| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
    rw [div_lt_iff₀ hr] at hn
    linarith
  -- the layers
  have hpt : ∀ y, ENNReal.ofReal (‖y - x‖ ^ q) ≤ ENNReal.ofReal ((2 * r) ^ q) +
      ∑' i : ℕ, (S i)ᶜ.indicator (fun _ => ENNReal.ofReal ((2 * (2 ^ (i + 1) * r)) ^ q)) y := by
    classical
    intro y
    have h1 := Nat.find_spec (hex y)
    rcases Nat.eq_zero_or_pos (Nat.find (hex y)) with h0 | h0
    · rw [h0] at h1
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      have := hSn 0 y h1
      rw [pow_zero, one_mul] at this
      gcongr
    · obtain ⟨i, hi⟩ : ∃ i, Nat.find (hex y) = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
      have h2 : y ∈ (S i)ᶜ := Nat.find_min (hex y) (by omega)
      rw [hi] at h1
      refine le_add_left (le_trans ?_ (ENNReal.le_tsum i))
      rw [indicator_of_mem h2]
      have := hSn _ y h1
      gcongr
  have hmass : T (r ^ 2) x univ ≤ 1 := h.le_one _ (sq_nonneg r) x
  set X : ℝ := (1 + ‖x‖) ^ κ with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by linarith [norm_nonneg x])
  have hterm : ∀ i : ℕ, ENNReal.ofReal ((2 * (2 ^ (i + 1) * r)) ^ q) * T (r ^ 2) x (S i)ᶜ ≤
      ENNReal.ofReal (4 ^ q * B * X * r ^ q * (1 / 2) ^ i) := by
    intro i
    refine (mul_le_mul_right (htail x r (2 ^ i) hr hrN (one_le_pow₀ one_le_two)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have e : 2 * (2 ^ (i + 1) * r) = 4 * r * 2 ^ i := by ring
    rw [e, mul_pow, mul_pow, pow_succ (2 ^ i : ℝ) q, one_div, inv_pow, ← hX]
    field_simp
  have hsum : HasSum (fun i : ℕ => 4 ^ q * B * X * r ^ q * (1 / 2 : ℝ) ^ i)
      (4 ^ q * B * X * r ^ q * 2) := hasSum_geometric_two.mul_left _
  calc ∫⁻ y, ENNReal.ofReal (‖y - x‖ ^ q) ∂(T (r ^ 2) x)
      ≤ ∫⁻ y, (ENNReal.ofReal ((2 * r) ^ q) + ∑' i : ℕ, (S i)ᶜ.indicator
          (fun _ => ENNReal.ofReal ((2 * (2 ^ (i + 1) * r)) ^ q)) y) ∂(T (r ^ 2) x) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((2 * r) ^ q) * T (r ^ 2) x univ +
          ∑' i : ℕ, ENNReal.ofReal ((2 * (2 ^ (i + 1) * r)) ^ q) * T (r ^ 2) x (S i)ᶜ := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_tsum fun i =>
          (measurable_const.indicator (hSm i).compl).aemeasurable]
        simp only [lintegral_indicator_const (hSm _).compl]
    _ ≤ ENNReal.ofReal ((2 * r) ^ q) +
          ∑' i : ℕ, ENNReal.ofReal (4 ^ q * B * X * r ^ q * (1 / 2) ^ i) :=
        add_le_add (mul_le_of_le_one_right' hmass) (ENNReal.tsum_le_tsum hterm)
    _ = ENNReal.ofReal ((2 * r) ^ q + 4 ^ q * B * X * r ^ q * 2) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hsum.summable, hsum.tsum_eq,
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : (2 * r) ^ q ≤ 2 ^ q * X * r ^ q := by
          rw [mul_pow]
          gcongr
          exact le_mul_of_one_le_right (by positivity) hX1
        nlinarith

/-- The fourth moments of the increments, as `PathKernelExists.Stmt` asks. -/
theorem fourth (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt)
    (hν : 0 < ν) (hψ : IsSublinear ψ) (x : Plane) (N : ℕ) :
    ∃ M : ℝ≥0, ∀ s h : ℝ≥0, s + h ≤ N →
      ∫⁻ y, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(T h y) ∂(T s x) ≤ M * (h : ℝ≥0∞) ^ (2 : ℝ) := by
  obtain ⟨B, κ, hB, h4⟩ := h.moment H hE hν hψ 4 N
  obtain ⟨B', κ', hB', hκ⟩ := h.moment H hE hν hψ κ N
  set X : ℝ := 1 + ‖x‖ with hX
  have hX1 : 1 ≤ X := by linarith [norm_nonneg x]
  -- the moment of order `κ` of `T_s x`
  set D : ℝ := 2 ^ κ * (X ^ κ + (X ^ κ + B' * X ^ κ' * √N ^ κ)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hmom : ∀ s : ℝ≥0, (s : ℝ) ≤ N →
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ κ) ∂(T s x) ≤ ENNReal.ofReal D := by
    intro s hs
    have hpt : ∀ y : Plane, (1 + ‖y‖) ^ κ ≤ 2 ^ κ * (X ^ κ + ‖y - x‖ ^ κ) := by
      intro y
      have h1 : 1 + ‖y‖ ≤ X + ‖y - x‖ := by
        have := norm_add_le x (y - x)
        rw [add_sub_cancel] at this
        linarith
      calc (1 + ‖y‖) ^ κ ≤ (X + ‖y - x‖) ^ κ := by gcongr
        _ ≤ 2 ^ (κ - 1) * (X ^ κ + ‖y - x‖ ^ κ) :=
            add_pow_le (by positivity) (norm_nonneg _) κ
        _ ≤ _ := by
            gcongr
            · exact one_le_two
            · exact Nat.sub_le κ 1
    have h2 : ∫⁻ y, ENNReal.ofReal (‖y - x‖ ^ κ) ∂(T s x) ≤
        ENNReal.ofReal (X ^ κ + B' * X ^ κ' * √N ^ κ) := by
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [NNReal.coe_zero, h.zero, Kernel.id_apply, lintegral_dirac' _ (by fun_prop)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sub_self, norm_zero]
        have h3 : (0 : ℝ) ^ κ ≤ X ^ κ := pow_le_pow_left₀ le_rfl (by positivity) κ
        have : 0 ≤ B' * X ^ κ' * √N ^ κ := by positivity
        linarith
      · have hs1 : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs0)
        have e : (√(s : ℝ)) ^ 2 = s := Real.sq_sqrt hs1.le
        have h3 := hκ x (√s) (Real.sqrt_pos.2 hs1) (by rwa [e])
        rw [e] at h3
        refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
        have h5 : √(s : ℝ) ≤ √N := Real.sqrt_le_sqrt hs
        have : B' * (1 + ‖x‖) ^ κ' * √(s : ℝ) ^ κ ≤ B' * X ^ κ' * √N ^ κ := by gcongr
        have : 0 ≤ X ^ κ := by positivity
        linarith
    calc ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ κ) ∂(T s x)
        ≤ ∫⁻ y, ENNReal.ofReal (2 ^ κ) *
            (ENNReal.ofReal (X ^ κ) + ENNReal.ofReal (‖y - x‖ ^ κ)) ∂(T s x) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt y)
      _ = ENNReal.ofReal (2 ^ κ) * (ENNReal.ofReal (X ^ κ) * T s x univ +
            ∫⁻ y, ENNReal.ofReal (‖y - x‖ ^ κ) ∂(T s x)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left measurable_const,
            lintegral_const]
      _ ≤ ENNReal.ofReal (2 ^ κ) * (ENNReal.ofReal (X ^ κ) +
            ENNReal.ofReal (X ^ κ + B' * X ^ κ' * √N ^ κ)) := by
          gcongr
          exact mul_le_of_le_one_right' (h.le_one s s.2 x)
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨(B * D).toNNReal, fun s r hsr => ?_⟩
  have hsr' : (s : ℝ) + r ≤ N := by exact_mod_cast hsr
  rcases eq_or_ne r 0 with rfl | hr0
  · have h0 : ∀ y : Plane, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(T ((0 : ℝ≥0) : ℝ) y) = 0 := by
      intro y
      rw [NNReal.coe_zero, h.zero, Kernel.id_apply, lintegral_dirac' _ (by fun_prop)]
      simp
    simp only [h0, lintegral_zero, zero_le]
  have hr1 : (0 : ℝ) < r := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr0)
  have e : (√(r : ℝ)) ^ 2 = r := Real.sq_sqrt hr1.le
  have hin : ∀ y : Plane, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(T r y) ≤
      ENNReal.ofReal (B * (r : ℝ) ^ 2) * ENNReal.ofReal ((1 + ‖y‖) ^ κ) := by
    intro y
    have h3 := h4 y (√r) (Real.sqrt_pos.2 hr1) (by
      rw [e]
      linarith [s.2, hsr', NNReal.coe_nonneg s])
    have e4 : √(r : ℝ) ^ 4 = (r : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, e]
    rw [e, e4] at h3
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (le_of_eq (lintegral_congr fun y' => ?_)) (h3.trans (le_of_eq ?_))
    · rw [edist_comm, edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        (by norm_num)]
      norm_cast
    · congr 1
      ring
  calc ∫⁻ y, ∫⁻ y', edist y y' ^ (4 : ℝ) ∂(T r y) ∂(T s x)
      ≤ ∫⁻ y, ENNReal.ofReal (B * (r : ℝ) ^ 2) * ENNReal.ofReal ((1 + ‖y‖) ^ κ) ∂(T s x) :=
        lintegral_mono hin
    _ = ENNReal.ofReal (B * (r : ℝ) ^ 2) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ κ) ∂(T s x) :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal (B * (r : ℝ) ^ 2) * ENNReal.ofReal D := by
        gcongr
        exact hmom s (by linarith [NNReal.coe_nonneg r])
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        have : B * (r : ℝ) ^ 2 * D = B * D * (r : ℝ) ^ 2 := by ring
        rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr1.le,
          ENNReal.ofReal_coe_nnreal]
        norm_cast

end IsExhaustion

end PlanarASD.Whole
