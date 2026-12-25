module

public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Crossings.Power
public import PlanarASD.Statements.Crossings.Compare
public import PlanarASD.Proofs.Crossings.AssemblyRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic

/-! Assembly of the product bound of Proposition 6.1 (i), §6.7: the choice of `g` and the
upper bound; the lower bound is `QuasiLower.Stmt`. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarASD

/-- The choice of `g`, (6.19), §6.7. -/
theorem exists_separation {ξ c : ℝ} (hξ : 0 < ξ) (hc : 0 < c) (A : ℝ) (g₀ : ℕ) :
    ∃ g : ℕ, g₀ ≤ g ∧ A * (3 : ℝ) ^ (-(ξ * g)) ≤ c := by
  have h1 : (3 : ℝ) ^ (-ξ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : Tendsto (fun g : ℕ => A * ((3 : ℝ) ^ (-ξ)) ^ g) atTop (𝓝 (A * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).const_mul A
  rw [mul_zero] at h2
  obtain ⟨g, hg, hg'⟩ := ((h2.eventually (ge_mem_nhds hc)).and (eventually_ge_atTop g₀)).exists
  refine ⟨g, hg', ?_⟩
  rwa [← neg_mul, Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- The crossing events at height zero satisfy the hypothesis of the comparison, §6.7. -/
theorem layered_of_ratio (hL : CrossLayered.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsStream φ μ γ P ψ) {A : ℝ} (hA : 0 ≤ A)
    (hR : ∀ m : ℕ, 1 ≤ m → ∀ j ≤ m,
      crossProb P ψ (m - j) 0 ≤ Real.exp (A * (1 + j)) * crossProb P ψ m 0)
    (z : Plane) {r : ℝ} (hr : IsTriadic r) {n p q : ℕ} (hn : 1 ≤ n) (hpq : p + q = 1) :
    IsLayered P ψ z (annulusLayers z r n p q) (2 * A) (crossingAt z r (3 ^ n * r) 0) := by
  have h := hL φ μ hφ hμ γ hγ Ω P ψ hψ z r n p q 0 (2 * A) hr hn (by lia) fun i hi => by
    rw [hpq] at hi ⊢
    rw [mul_zero, one_mul]
    refine (hR n hn (i + 1) (by lia)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (crossProb_nonneg P ψ n 0))
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    push_cast
    nlinarith
  simpa using h

/-- **Assembly of Proposition 6.1 (i), product**. -/
theorem QuasiMult.proof_of (hE : CrossingEvents.Stmt) (hS : CrossScaling.Stmt)
    (hR : CrossRatio.Stmt) (hL : CrossLayered.Stmt) (hC : ConcentricComparison.Stmt)
    (hlow : QuasiLower.Stmt) : QuasiMult.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  obtain ⟨A, hA, hR⟩ := hR φ μ hφ hμ a b ha hb
  obtain ⟨ξ, c, C, hξ, hc, hC0, hC⟩ := hC φ μ hφ hμ a b ha hb
  obtain ⟨C', hC', hlow⟩ := hlow φ μ hφ hμ a b ha hb
  obtain ⟨g, hg, hgc⟩ := exists_separation hξ hc (2 * A) 3
  set D := Real.exp (A * (1 + g)) with hD
  have hD1 : 1 ≤ D := Real.one_le_exp (by positivity)
  refine ⟨max C' (max 1 C * D), lt_max_of_lt_left hC', fun γ hγ Ω _ P _ ψ hψ m n hm hn => ?_⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hγ.1, hγ.2.trans_lt hb⟩
  have hp := fun n => crossProb_nonneg P ψ n 0
  have hR := hR γ hγ Ω P ψ hψ
  constructor
  · have h1 := hlow γ hγ Ω P ψ hψ m n hm hn
    have hK : 0 < max C' (max 1 C * D) := lt_max_of_lt_left hC'
    rw [mul_assoc, inv_mul_le_iff₀ hK]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp _))
  suffices h : crossProb P ψ (m + n) 0 ≤ max 1 C * D * crossProb P ψ m 0 * crossProb P ψ n 0 by
    refine h.trans ?_
    rw [mul_assoc, mul_assoc (max C' _)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (hp _) (hp _))
  rcases le_or_gt n g with hng | hng
  · have h1 := hR n hn n le_rfl
    rw [Nat.sub_self, crossProb_zero] at h1
    have h2 : Real.exp (A * (1 + n)) ≤ max 1 C * D := by
      refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left (by linarith) (le_max_left _ _))
      have : (n : ℝ) ≤ g := by exact_mod_cast hng
      nlinarith
    have h3 : 1 ≤ max 1 C * D * crossProb P ψ n 0 :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (hp n))
    calc crossProb P ψ (m + n) 0 ≤ crossProb P ψ m 0 :=
          crossProb_anti hE P ψ (Nat.le_add_right m n) le_rfl
      _ ≤ crossProb P ψ m 0 * (max 1 C * D * crossProb P ψ n 0) :=
          le_mul_of_one_le_right (hp m) h3
      _ = _ := by ring
  -- two crossings which are separated by `g` factors of `3`
  have ht : ∀ k : ℕ, IsTriadic ((3 : ℝ) ^ k) := fun k => ⟨k, by simp⟩
  have ht0 : IsTriadic (1 : ℝ) := ⟨0, by simp⟩
  have h3 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
  have h1 := layered_of_ratio hL hφ hμ hγ' hψ (by linarith) hR 0 ht0 hm (p := 0) (q := 1) rfl
  have h2 := layered_of_ratio hL hφ hμ hγ' hψ (by linarith) hR 0 (ht (m + g))
    (n := n - g) (by lia) (p := 1) (q := 0) rfl
  have h4 := (hC γ hγ Ω P ψ hψ (2 * A) g (by linarith) hg hgc 0 _ _ ∅
    (fun i j x hx y hy => ?_) (by simp) (by simp) _ _ univ h1 h2 .univ fun f g _ => rfl).2
  · have hs1 := hS φ μ hφ hμ γ hγ' Ω P ψ hψ 0 1 m 0 ht0 hm
    have hs2 := hS φ μ hφ hμ γ hγ' Ω P ψ hψ 0 (3 ^ (m + g)) (n - g) 0 (ht _) (by lia)
    rw [mul_zero] at hs1 hs2
    have hu : P.real {ω | ψ ω ∈ (univ : Set C(Plane, ℝ))} = 1 := by simp
    rw [hs1, hs2, hu, Real.sqrt_one, mul_one, mul_one] at h4
    have h5 : crossProb P ψ (m + n) 0 ≤ C * crossProb P ψ m 0 * crossProb P ψ (n - g) 0 := by
      refine le_trans ?_ h4
      rw [crossProb, ite_eq_right (by lia)]
      refine measureReal_mono fun ω hω => ⟨⟨?_, ?_⟩, mem_univ _⟩
      · refine (hE 0 1 (3 ^ (m + n)) 0 one_pos (h3 _)).2.2.2 1 (3 ^ m) 0 le_rfl (h3 m)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m n)) le_rfl hω
      · refine (hE 0 1 (3 ^ (m + n)) 0 one_pos (h3 _)).2.2.2 (3 ^ (m + g))
          (3 ^ (n - g) * 3 ^ (m + g)) 0 (h3 _) (le_mul_of_one_le_left (by positivity) (h3 _))
          (le_of_eq ?_) le_rfl hω
        rw [← pow_add]
        congr 1
        lia
    refine h5.trans ?_
    have h6 := hR n hn g hng.le
    calc C * crossProb P ψ m 0 * crossProb P ψ (n - g) 0
        ≤ max 1 C * crossProb P ψ m 0 * (D * crossProb P ψ n 0) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp m)) h6 (hp _)
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (hp m))
      _ = _ := by ring
  · have hx' := hx.2.1
    have hy' := hy.1
    rw [one_mul, mul_one] at hx'
    rw [one_mul] at hy'
    calc (3 : ℝ) ^ (g + i + j) * ‖x - 0‖ = 3 ^ (g + j) * (3 ^ i * ‖x - 0‖) := by ring
      _ ≤ 3 ^ (g + j) * 3 ^ m := mul_le_mul_of_nonneg_left hx' (by positivity)
      _ = 3 ^ j * 3 ^ (m + g) := by ring
      _ ≤ ‖y - 0‖ := hy'

end PlanarASD
