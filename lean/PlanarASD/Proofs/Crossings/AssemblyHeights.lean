module

public import PlanarASD.Proofs.Crossings.AssemblyMult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Assembly of Proposition 6.1 (ii), from the loss in one step and the remaining
annuli, and of Lemma 6.11. -/

public section

open MeasureTheory Set

namespace PlanarASD

/-- The geometric series over the annuli, §6.8. -/
private theorem sum_rpow_le {a γ : ℝ} (ha : 0 < a) (hγ : a ≤ γ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (3 : ℝ) ^ (-(γ * j)) ≤ (1 - (3 : ℝ) ^ (-a))⁻¹ := by
  have h1 : (3 : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h0 : 0 ≤ (3 : ℝ) ^ (-a) := by positivity
  refine (Finset.sum_le_sum fun j _ => ?_).trans
    ((summable_geometric_of_lt_one h0 h1).sum_le_tsum (Finset.range n)
      (fun j _ => pow_nonneg h0 j) |>.trans (tsum_geometric_of_lt_one h0 h1).le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- **Assembly of Proposition 6.1 (ii)**. -/
theorem QuasiHeights.proof_of (hE : CrossingEvents.Stmt) (hS : CrossScaling.Stmt)
    (hR : CrossRatio.Stmt) (hH : HeightLoss.Stmt) (hB : RemainingAnnuli.Stmt) :
    QuasiHeights.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  obtain ⟨A, hA, hR⟩ := hR φ μ hφ hμ a b ha hb
  obtain ⟨C, hC, hH⟩ := hH φ μ hφ hμ a b ha hb
  obtain ⟨g, C', hg, hC', hB⟩ := hB φ μ hφ hμ a b ha hb
  set S := (1 - (3 : ℝ) ^ (-a))⁻¹ with hSdef
  have hS0 : 0 < S := by
    have : (3 : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact inv_pos.2 (by linarith)
  set C₄ := C * S * C' with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set b₀ := min 1 (1 / (2 * C₄)) with hb₀
  have hb₀0 : 0 < b₀ := lt_min one_pos (by positivity)
  have hb₀1 : b₀ ≤ 1 := min_le_left _ _
  have hb₀C : C₄ * b₀ ≤ 1 / 2 := by
    calc C₄ * b₀ ≤ C₄ * (1 / (2 * C₄)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₄0.le
      _ = 1 / 2 := by field_simp
  -- the exponent `A / (a log 3)` for large heights
  set E := A / (a * Real.log 3) with hEdef
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hE0 : 0 < E := by positivity
  set K := max (max C₄ E) (2 * Real.exp (A * 2) * b₀⁻¹ ^ E) with hK
  have hK1 : C₄ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : E ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : 2 * Real.exp (A * 2) * b₀⁻¹ ^ E ≤ K := le_max_right _ _
  refine ⟨b₀, K, hb₀0, hb₀1, hC₄0.trans_le hK1, fun γ hγ Ω _ P _ ψ hψ => ?_⟩
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨hγ0, hγ.2.trans_lt hb⟩
  have hp := fun n h => crossProb_nonneg P ψ n h
  -- the bound under the hypothesis of the induction
  have step : ∀ n : ℕ, 1 ≤ n → ∀ h ∈ Icc (0 : ℝ) 1,
      (∀ l : ℕ, 1 ≤ l → l < n → ∀ h' ∈ Icc 0 h, crossProb P ψ l (-h') ≤ 2 * crossProb P ψ l 0) →
      crossProb P ψ n (-h) - crossProb P ψ n h ≤ C₄ * h * crossProb P ψ n 0 := by
    intro n hn h hh hind
    refine (hH γ hγ Ω P ψ hψ g n hg hn h hh.1).trans ?_
    have h1 : ∑ j ∈ Finset.range n, (3 : ℝ) ^ (-(γ * j)) *
        P.real {ω | ψ ω ∈ remainingCross g n j h} ≤ S * (C' * crossProb P ψ n 0) := by
      refine (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (hB γ hγ Ω P ψ hψ n hn h hh hind j (Finset.mem_range.1 hj)) (by positivity)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_rpow_le ha hγ.1 n) (mul_nonneg hC'.le (hp n 0))
    calc _ ≤ C * h * (S * (C' * crossProb P ψ n 0)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le hh.1)
      _ = _ := by rw [hC₄]; ring
  -- the induction
  have small : ∀ n : ℕ, 1 ≤ n → ∀ h ∈ Icc 0 b₀,
      crossProb P ψ n (-h) - crossProb P ψ n h ≤ C₄ * h * crossProb P ψ n 0 ∧
      crossProb P ψ n (-h) ≤ 2 * crossProb P ψ n 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn h hh
      have h1 := step n hn h ⟨hh.1, hh.2.trans hb₀1⟩ fun l hl hln h' hh' =>
        (ih l hln hl h' ⟨hh'.1, hh'.2.trans hh.2⟩).2
      refine ⟨h1, ?_⟩
      have h2 : crossProb P ψ n h ≤ crossProb P ψ n 0 := crossProb_anti hE P ψ le_rfl hh.1
      have h3 : C₄ * h ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hh.2 hC₄0.le).trans hb₀C
      have h4 := mul_le_mul_of_nonneg_right h3 (hp n 0)
      linarith [hp n 0]
  intro n hn
  refine ⟨fun h hh => (small n hn h hh).1.trans ?_, fun h hh => ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 hh.1) (hp n 0)
  have h1h : (1 : ℝ) ≤ 1 + h := by linarith
  have hKpow : (1 + h) ^ E ≤ (1 + h) ^ K := Real.rpow_le_rpow_of_exponent_le h1h hK2
  have hb₀E : 1 ≤ b₀⁻¹ ^ E := Real.one_le_rpow (one_le_inv_iff₀.2 ⟨hb₀0, hb₀1⟩) hE0.le
  have hexp : 1 ≤ Real.exp (A * 2) := Real.one_le_exp (by positivity)
  have hfin : ∀ x : ℝ, x ≤ 2 * Real.exp (A * 2) * b₀⁻¹ ^ E * (1 + h) ^ E →
      x * crossProb P ψ n 0 ≤ K * (1 + h) ^ K * crossProb P ψ n 0 := fun x hx =>
    mul_le_mul_of_nonneg_right (hx.trans (mul_le_mul hK3 hKpow (by positivity)
      (hC₄0.le.trans hK1))) (hp n 0)
  rcases le_or_gt h b₀ with hle | hgt
  · refine (small n hn h ⟨hh, hle⟩).2.trans (hfin 2 ?_)
    have h5 : 1 ≤ (1 + h) ^ E := Real.one_le_rpow h1h hE0.le
    have h6 : 1 ≤ Real.exp (A * 2) * b₀⁻¹ ^ E := one_le_mul_of_one_le_of_one_le hexp hb₀E
    nlinarith [one_le_mul_of_one_le_of_one_le h6 h5]
  -- `k` is the least integer that is at least `log (h / b₀) / (γ log 3)`
  set k := ⌈Real.log (h / b₀) / (γ * Real.log 3)⌉₊ with hk
  have hhb : 1 < h / b₀ := (one_lt_div hb₀0).2 hgt
  have hlhb : 0 < Real.log (h / b₀) := Real.log_pos hhb
  have hγl : 0 < γ * Real.log 3 := by positivity
  have hk1 : Real.log (h / b₀) ≤ k * (γ * Real.log 3) := by
    rw [← div_le_iff₀ hγl]
    exact Nat.le_ceil _
  have hk2 : (k : ℝ) < Real.log (h / b₀) / (γ * Real.log 3) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hkh : (3 : ℝ) ^ (-(γ * k)) * h ≤ b₀ := by
    have h5 : h / b₀ ≤ (3 : ℝ) ^ (γ * k) := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.log_le_iff_le_exp (by positivity)]
      linarith
    rw [Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity)]
    exact (div_le_iff₀ hb₀0).1 h5
  have hkA : Real.exp (A * (1 + k)) ≤ Real.exp (A * 2) * b₀⁻¹ ^ E * (1 + h) ^ E := by
    have h5 : A * (Real.log (h / b₀) / (γ * Real.log 3)) ≤ Real.log (h / b₀) * E := by
      rw [hEdef, mul_div_assoc', mul_comm A, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hlhb.le
      exact div_le_div_of_nonneg_left (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_right hγ.1 hlog.le)
    have h6 : A * (1 + k) ≤ A * 2 + Real.log (h / b₀) * E := by nlinarith
    refine (Real.exp_le_exp.2 h6).trans ?_
    rw [Real.exp_add, ← Real.rpow_def_of_pos (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hE0.le
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hbig : ∀ x : ℝ, x ≤ 2 * (Real.exp (A * (1 + k)) * crossProb P ψ n 0) →
      x ≤ K * (1 + h) ^ K * crossProb P ψ n 0 := fun x hx => by
    refine hx.trans ?_
    rw [← mul_assoc]
    refine hfin _ ?_
    linarith
  refine hbig _ ?_
  rcases lt_or_ge k n with hkn | hkn
  · have h5 : crossProb P ψ n (-h) ≤ crossProb P ψ (n - k) (-((3 : ℝ) ^ (-(γ * k)) * h)) := by
      have h3k : (0 : ℝ) < 3 ^ k := by positivity
      have h7 := hS φ μ hφ hμ γ hγ' Ω P ψ hψ 0 (3 ^ k) (n - k) (-((3 : ℝ) ^ (-(γ * k)) * h))
        ⟨k, by simp⟩ (by lia)
      have h8 : ((3 : ℝ) ^ k) ^ γ * -((3 : ℝ) ^ (-(γ * k)) * h) = -h := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_neg, ← mul_assoc,
          ← Real.rpow_add (by norm_num), show (k : ℝ) * γ + -(γ * k) = 0 by ring, Real.rpow_zero,
          one_mul]
      rw [← h7, h8, crossProb, ite_eq_right (by lia), ← pow_add, Nat.sub_add_cancel hkn.le]
      have h3 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
      exact measureReal_mono fun ω hω => (hE 0 1 (3 ^ n) (-h) one_pos (h3 n)).2.2.2 (3 ^ k) (3 ^ n)
        (-h) (h3 k) (pow_le_pow_right₀ (by norm_num) hkn.le) le_rfl le_rfl hω
    refine h5.trans ((small (n - k) (by lia) _ ⟨by positivity, hkh⟩).2.trans ?_)
    exact mul_le_mul_of_nonneg_left (hR γ hγ Ω P ψ hψ n hn k hkn.le) two_pos.le
  · have h5 := hR γ hγ Ω P ψ hψ n hn n le_rfl
    rw [Nat.sub_self, crossProb_zero] at h5
    have h6 : Real.exp (A * (1 + n)) ≤ Real.exp (A * (1 + k)) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have : (n : ℝ) ≤ k := by exact_mod_cast hkn
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (hp n 0)
    linarith [crossProb_le_one P ψ n (-h)]

/-- `p_n / 2 ≤ p_n(h) ≤ 2 p_n` for small `|h|`, §6.8; step `u.margin`. -/
theorem crossProb_comparable (hE : CrossingEvents.Stmt) (hH : QuasiHeights.Stmt)
    {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ γ ∈ Icc a b,
      EveryStream φ μ γ fun P ψ => ∀ (n : ℕ) (h : ℝ), |h| ≤ h₀ →
        crossProb P ψ n 0 ≤ 2 * crossProb P ψ n h ∧ crossProb P ψ n h ≤ 2 * crossProb P ψ n 0 := by
  obtain ⟨b₀, C, hb₀, -, hC, hH⟩ := hH φ μ hφ hμ a b ha hb
  refine ⟨min b₀ (1 / (2 * C)), lt_min hb₀ (by positivity), fun γ hγ Ω _ P _ ψ hψ n h hh => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [crossProb_zero]
    norm_num
  have h1 := (hH γ hγ Ω P ψ hψ n hn).1 |h| ⟨abs_nonneg h, hh.trans (min_le_left _ _)⟩
  have h2 : C * |h| ≤ 1 / 2 := by
    calc C * |h| ≤ C * (1 / (2 * C)) :=
          mul_le_mul_of_nonneg_left (hh.trans (min_le_right _ _)) hC.le
      _ = 1 / 2 := by field_simp
  have h3 := mul_le_mul_of_nonneg_right h2 (crossProb_nonneg P ψ n 0)
  have h4 : crossProb P ψ n 0 ≤ crossProb P ψ n (-|h|) :=
    crossProb_anti hE P ψ le_rfl (by simp)
  have h5 : crossProb P ψ n |h| ≤ crossProb P ψ n 0 := crossProb_anti hE P ψ le_rfl (abs_nonneg h)
  have h6 : crossProb P ψ n |h| ≤ crossProb P ψ n h := crossProb_anti hE P ψ le_rfl (le_abs_self h)
  have h7 : crossProb P ψ n h ≤ crossProb P ψ n (-|h|) :=
    crossProb_anti hE P ψ le_rfl (neg_abs_le h)
  constructor <;> linarith [crossProb_nonneg P ψ n 0]

/-- **Assembly of Lemma 6.11**. -/
theorem CrossingLayers.proof_of (hE : CrossingEvents.Stmt) (hR : CrossRatio.Stmt)
    (hH : QuasiHeights.Stmt) (hL : CrossLayered.Stmt) : CrossingLayers.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  obtain ⟨h₀, hh₀, hH⟩ := crossProb_comparable hE hH hφ hμ ha hb
  obtain ⟨A, hA, hR⟩ := hR φ μ hφ hμ a b ha hb
  refine ⟨h₀, 3 * A + 2, hh₀, by linarith,
    fun γ hγ Ω _ P _ ψ hψ z r n p q h hr hn hp hq hpq hh => ?_⟩
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  refine hL φ μ hφ hμ γ ⟨hγ0, hγ.2.trans_lt hb⟩ Ω P ψ hψ z r n p q h _ hr hn hpq fun i hi => ?_
  have hsmall : |(3 : ℝ) ^ (-(γ * (p * (i + 1)))) * h| ≤ h₀ := by
    rw [abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg h) ?_).trans hh
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2 (by positivity))
  set n' := n - (p + q) * (i + 1) with hn'
  have h1 := (hH γ hγ Ω P ψ hψ n' _ hsmall).2
  have h2 := (hH γ hγ Ω P ψ hψ n h hh).1
  have h3 := hR γ hγ Ω P ψ hψ n hn (n - n') (Nat.sub_le _ _)
  rw [Nat.sub_sub_self (Nat.sub_le _ _)] at h3
  have h4 : ((n - n' : ℕ) : ℝ) ≤ 2 * (i + 1) := by
    have h5 : (p + q) * (i + 1) ≤ 2 * (i + 1) := Nat.mul_le_mul_right _ (by lia)
    have : n - n' ≤ 2 * (i + 1) := by lia
    exact_mod_cast this
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h5 : 4 * Real.exp (A * (1 + (n - n' : ℕ))) ≤ Real.exp ((3 * A + 2) * (1 + i)) := by
    have h6 : (4 : ℝ) ≤ Real.exp 2 := by
      have h7 := Real.add_one_le_exp (1 : ℝ)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hE' := (Real.exp_pos (A * (1 + (n - n' : ℕ)))).le
  calc _ ≤ 2 * crossProb P ψ n' 0 := h1
    _ ≤ 2 * (Real.exp (A * (1 + (n - n' : ℕ))) * crossProb P ψ n 0) := by linarith
    _ ≤ 2 * (Real.exp (A * (1 + (n - n' : ℕ))) * (2 * crossProb P ψ n h)) := by gcongr
    _ = 4 * Real.exp (A * (1 + (n - n' : ℕ))) * crossProb P ψ n h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (crossProb_nonneg P ψ n h)

end PlanarASD
