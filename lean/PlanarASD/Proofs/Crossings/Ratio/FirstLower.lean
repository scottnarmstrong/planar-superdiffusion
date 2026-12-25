module

public import PlanarASD.Statements.Crossings.Ratio
import Mathlib.Tactic.Linarith
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.Ratio.CurveShift
import PlanarASD.Proofs.Crossings.Ratio.Norms
import PlanarASD.Proofs.Crossings.Ratio.ShiftTools

/-! # The first lower bound

Proof of `FirstLower.Stmt`, proof of Proposition 6.8. The numbers of the curves are
`1, a_1, …, a_m, 1`, and the inner radius is `1/3`. The event asks `X_j ≤ a_j`; the paper asks
`⌈X_j⌉ = a_j`. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD

open Ratio

/-- The shift maps the event into the crossing event, proof of Proposition 6.8. -/
private theorem mem_crossing_of_shift {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℕ}
    (hw : ∀ i, 1 ≤ w i) {f H : C(Plane, ℝ)} (hf : ∀ i : Fin m, annulusNorm γ ((i : ℤ) + 1) f ≤ w i)
    (hH0 : H 0 = 0) {Γ : ℤˣ → ℝ → Plane}
    (hΓ : ∀ σ, ContinuousOn (Γ σ) (Icc 1 (3 ^ m)))
    (hΓn : ∀ σ, ∀ s ∈ Icc (1 : ℝ) (3 ^ m), ‖Γ σ s‖ = s)
    (hH : ∀ σ : ℤˣ, ∀ s ∈ Icc (1 : ℝ) (3 ^ m), ∀ j ∈ Icc 1 m, 3 ^ (j - 1) ≤ s → s ≤ 3 ^ j →
      2 * pad w (j - 1) * ((3 : ℝ) ^ j) ^ γ ≤ ((σ : ℤ) : ℝ) * H (Γ σ s)) :
    f + H ∈ crossingAt 0 1 (3 ^ m) 0 := by
  have h3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  refine mem_crossingAt_iff.2 fun σ => ⟨Γ σ 1, Γ σ (3 ^ m), ?_, ?_,
    joinedIn_curve h3 (hΓ σ) fun s hs => ?_⟩
  · rw [sub_zero, hΓn σ 1 (left_mem_Icc.2 h3)]
  · rw [sub_zero, hΓn σ _ (right_mem_Icc.2 h3)]
  have hn := hΓn σ s hs
  refine ⟨⟨by rw [sub_zero, hn]; exact hs.1, by rw [sub_zero, hn]; exact hs.2⟩, ?_⟩
  obtain ⟨j, hj, h1, h2⟩ := exists_index hm hs.1 hs.2
  have hjm : j - 1 < m := by have := hj.1; have := hj.2; lia
  have hp : (0 : ℝ) < ((3 : ℝ) ^ j) ^ γ := by positivity
  have hpad := one_le_pad hw (j - 1)
  have hX : annulusNorm γ j f ≤ ENNReal.ofReal (pad w (j - 1)) := by
    have h4 := hf ⟨j - 1, hjm⟩
    have h5 : ((⟨j - 1, hjm⟩ : Fin m) : ℤ) + 1 = j := by
      have := hj.1
      simp only
      lia
    rw [h5] at h4
    rwa [pad, dite_eq_left hjm, ENNReal.ofReal_natCast]
  have h6 := (abs_sub_le hγ (by linarith) hj.1 hX (x := Γ σ s) (by rwa [hn]) (by rwa [hn])).1
  have h7 := sign_pos (σ := σ) (h := H (Γ σ s)) h6 (mul_pos hp (by linarith)) (by
    linarith [hH σ s hs j hj h1 h2])
  simp only [signAbove, mem_ofPred_eq, ContinuousMap.add_apply, hH0, add_zero]
  rwa [show f (Γ σ s) + H (Γ σ s) - f 0 = f (Γ σ s) - f 0 + H (Γ σ s) by ring]

/-- Integers `a_j ≥ X_j` of positive probability, proof of Proposition 6.8. -/
private theorem exists_good_family {γ c Cn v : ℝ} (hγ0 : 0 < γ) (hc : 0 < c) (hCn : 0 < Cn)
    (hv : v = Real.log 2 / c) (hv0 : 0 < v) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (htail : ∀ (J : Finset ℤ) (v : ℝ), 0 ≤ v →
      P {ω | ENNReal.ofReal (Cn * J.card + v) < ∑ j ∈ J, (1 + annulusNorm γ j (ψ ω)) ^ 2} ≤
        ENNReal.ofReal (Real.exp (-(c * v)))) (m : ℕ) :
    ∃ w : Fin m → ℕ, (∀ i, 1 ≤ w i) ∧ ∑ i, (w i : ℝ) ^ 2 ≤ Cn * m + v ∧
      MeasurableSet {f : C(Plane, ℝ) | ∀ i : Fin m, annulusNorm γ ((i : ℤ) + 1) f ≤ w i} ∧
      1 / 2 / Real.exp (Cn * m + v) ≤
        P.real {ω | ∀ i : Fin m, annulusNorm γ ((i : ℤ) + 1) (ψ ω) ≤ w i} := by
  set V := Cn * m + v with hV
  have hV0 : 0 ≤ V := by positivity
  -- the event that the norms are bounded
  have hE := htail (indices m) v hv0.le
  rw [card_indices, show c * v = Real.log 2 by rw [hv]; field_simp, Real.exp_neg,
    Real.exp_log two_pos] at hE
  have hE' : 1 / 2 ≤ P.real {ω | ∑ j ∈ indices m, (1 + annulusNorm γ j (ψ ω)) ^ 2 ≤
      ENNReal.ofReal V} := by
    refine le_trans (by norm_num) (one_sub_le (q := 2⁻¹) ?_)
    rw [show {ω | ∑ j ∈ indices m, (1 + annulusNorm γ j (ψ ω)) ^ 2 ≤ ENNReal.ofReal V}ᶜ =
      {ω | ENNReal.ofReal V < ∑ j ∈ indices m, (1 + annulusNorm γ j (ψ ω)) ^ 2} by
        ext ω; simp]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hE
  obtain ⟨W, hW, hWc⟩ := exists_families m hV0
  let B : (Fin m → ℕ) → Set C(Plane, ℝ) := fun w =>
    {f | ∀ i : Fin m, annulusNorm γ ((i : ℤ) + 1) f ≤ w i}
  have hBm : ∀ w, MeasurableSet (B w) := fun w => by
    simp only [B, ofPred_forall]
    exact .iInter fun i => measurableSet_le (AnnulusNormFacts.proof γ _ hγ0).1 measurable_const
  obtain ⟨w, hwW, hwP⟩ := exists_large (P := P) W (B := fun w => {ω | ψ ω ∈ B w})
    (fun ω hω => by
      obtain ⟨w, h1, h2⟩ := exists_family hV0 hω
      exact mem_iUnion₂.2 ⟨w, (hW w).2 h1, h2⟩) one_half_pos hE' (Real.exp_pos V) hWc
  exact ⟨w, ((hW w).1 hwW).1, ((hW w).1 hwW).2, hBm w, hwP⟩

/-- The function of the proof of Proposition 6.8 for given integers. -/
private theorem exists_shift {a b Cc C' : ℝ} (hCc : 0 < Cc)
    (hcurve : ∀ γ ∈ Icc a b, ∀ (k : ℕ) (r : ℝ) (w : ℕ → ℝ) (x y : ℤˣ → Plane), 2 ≤ k → 0 < r →
      (∀ j ∈ Icc 1 k, 1 ≤ w j) → (∀ σ, ‖x σ‖ = r ∧ ‖y σ‖ = 3 ^ k * r) →
      1 / 4 * r ≤ ‖x 1 - x (-1)‖ → 1 / 4 * (3 ^ k * r) ≤ ‖y 1 - y (-1)‖ →
      ∃ (H : C(Plane, ℝ)) (Γ : ℤˣ → ℝ → Plane), ContDiff ℝ (⊤ : ℕ∞) H ∧ HasCompactSupport H ∧
        (∀ z, ‖z‖ ≤ r ∨ 3 ^ k * r ≤ ‖z‖ → H z = 0) ∧
        homSobolevSq (1 + γ) H ≤
          ENNReal.ofReal (C' * (w 1 ^ 2 + w k ^ 2) + Cc * ∑ j ∈ Finset.Ioo 1 k, w j ^ 2) ∧
        ∀ σ, ContinuousOn (Γ σ) (Icc r (3 ^ k * r)) ∧ Γ σ r = x σ ∧ Γ σ (3 ^ k * r) = y σ ∧
          ∀ s ∈ Icc r (3 ^ k * r), ‖Γ σ s‖ = s ∧ 0 ≤ ((σ : ℤ) : ℝ) * H (Γ σ s) ∧
            ∀ j ∈ Icc 1 k, 3 ^ (j - 1) * r ≤ s → s ≤ 3 ^ j * r → 1 / 4 * r ≤ ‖Γ σ s - x σ‖ →
              1 / 4 * (3 ^ k * r) ≤ ‖Γ σ s - y σ‖ →
              2 * w j * (3 ^ j * r) ^ γ ≤ ((σ : ℤ) : ℝ) * H (Γ σ s))
    {γ V : ℝ} (hγ : γ ∈ Icc a b) (hγ0 : 0 < γ) {m : ℕ} (hm : 1 ≤ m) {w : Fin m → ℕ}
    (hw1 : ∀ i, 1 ≤ w i) (hwV : ∑ i, (w i : ℝ) ^ 2 ≤ V) :
    ∃ H : C(Plane, ℝ), ContDiff ℝ (⊤ : ℕ∞) H ∧ HasCompactSupport H ∧ H 0 = 0 ∧
      homSobolevSq (1 + γ) H ≤ ENNReal.ofReal (2 * C' + Cc * V) ∧
      ∀ f : C(Plane, ℝ), (∀ i : Fin m, annulusNorm γ ((i : ℤ) + 1) f ≤ w i) →
        f + H ∈ crossingAt 0 1 (3 ^ m) 0 := by
  let w' : ℕ → ℝ := fun j => if j = 1 then 1 else pad w (j - 2)
  have hw' : ∀ j ∈ Icc 1 (m + 2), 1 ≤ w' j := fun j _ => by
    simp only [w']
    split_ifs
    · exact le_rfl
    · exact one_le_pad hw1 _
  have h3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have h3m : (3 : ℝ) ^ (m + 2) * (1 / 3) = 3 * 3 ^ m := by ring
  obtain ⟨H, Γ, hHs, hHc, hHz, hHn, hΓ⟩ := hcurve γ hγ (m + 2) (1 / 3) w' (opp (1 / 3))
    (opp (3 ^ (m + 2) * (1 / 3))) (by lia) (by norm_num) hw'
    (fun σ => ⟨norm_opp (by norm_num) σ, norm_opp (by positivity) σ⟩)
    (by rw [norm_opp_sub (by norm_num)]; norm_num) (by
      rw [norm_opp_sub (by positivity)]
      nlinarith)
  have hH0 : H 0 = 0 := hHz 0 (Or.inl (by simp))
  have hsum : ∑ j ∈ Finset.Ioo 1 (m + 2), w' j ^ 2 ≤ V := by
    refine le_trans (le_of_eq ?_) hwV
    rw [← sum_pad w, Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range]
    have h4 : Finset.Ioo 1 (m + 2) = (Finset.range m).image (· + 2) := by
      ext j
      simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
      exact ⟨fun h => ⟨j - 2, by lia, by lia⟩, by rintro ⟨i, h, rfl⟩; lia⟩
    rw [h4, Finset.sum_image fun i _ j _ h => by simpa using h]
    refine Finset.sum_congr (by simp) fun i _ => ?_
    simp [w']
  have hw'1 : w' 1 = 1 := by simp [w']
  have hw'2 : w' (m + 2) = 1 := by simp [w', pad]
  rw [hw'1, hw'2] at hHn
  refine ⟨H, hHs, hHc, hH0, hHn.trans (ENNReal.ofReal_le_ofReal
    (by linarith [mul_le_mul_of_nonneg_left hsum hCc.le])), fun f hf => ?_⟩
  have hmem : ∀ s ∈ Icc (1 : ℝ) (3 ^ m), s ∈ Icc (1 / 3 : ℝ) (3 ^ (m + 2) * (1 / 3)) :=
    fun s hs => ⟨by linarith [hs.1], by rw [h3m]; linarith [hs.2]⟩
  refine mem_crossing_of_shift hγ0 hm hw1 hf hH0 (Γ := Γ)
    (fun σ => (hΓ σ).1.mono fun s hs => hmem s hs)
    (fun σ s hs => ((hΓ σ).2.2.2 s (hmem s hs)).1) fun σ s hs j hj h1 h2 => ?_
  have hn := ((hΓ σ).2.2.2 s (hmem s hs)).1
  have h5 := ((hΓ σ).2.2.2 s (hmem s hs)).2.2 (j + 1) ⟨by lia, by have := hj.2; lia⟩ (by
    have h6 : (3 : ℝ) ^ j = 3 ^ (j - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hj.1]
    rw [Nat.add_sub_cancel, h6]
    linarith) (by rw [pow_succ]; linarith) (by
      have h6 := norm_sub_norm_le (Γ σ s) (opp (1 / 3) σ)
      rw [hn, norm_opp (by norm_num)] at h6
      linarith [hs.1]) (by
      have h6 := norm_sub_norm_le (opp (3 ^ (m + 2) * (1 / 3)) σ) (Γ σ s)
      rw [hn, norm_opp (by positivity), norm_sub_rev] at h6
      rw [h3m] at h6 ⊢
      linarith [hs.2])
  have h7 : w' (j + 1) = pad w (j - 1) := by
    have := hj.1
    simp only [w']
    rw [ite_eq_right (by lia)]
    rfl
  rwa [h7, show (3 : ℝ) ^ (j + 1) * (1 / 3) = 3 ^ j by rw [pow_succ]; ring] at h5

private theorem exp_eq (V : ℝ) :
    (1 / 2 / Real.exp V) ^ 2 = Real.exp (-(2 * Real.log 2 + 2 * V)) := by
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, two_mul (Real.log 2),
    Real.exp_add, Real.exp_log two_pos, two_mul V, Real.exp_add]
  field_simp

/-- **Step `u.firstlower`**, proof of Proposition 6.8. -/
theorem FirstLower.proof : FirstLower.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  obtain ⟨c, Cn, hc, hCn, htail⟩ := NormTail.proof φ μ hφ hμ a b ha hb
  obtain ⟨Cc, hCc, hcurve⟩ := CurveShift.proof a b ha hb
  obtain ⟨C', hC', hcurve⟩ := hcurve (1 / 4) ⟨by norm_num, le_rfl⟩
  obtain ⟨Cs, hCs, hshift⟩ := shift_real hφ hμ ha hb
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set v := Real.log 2 / c with hv
  have hv0 : 0 < v := by positivity
  refine ⟨2 * (Cn + v) + 2 * Real.log 2 + Cs * (2 * C' + Cc * (Cn + v)), by positivity, ?_⟩
  intro γ hγ Ω _ P _ ψ hψ m hm
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set V := Cn * m + v with hV
  have hV0 : 0 ≤ V := by positivity
  obtain ⟨w, hw1, hwV, hBm, hwP⟩ :=
    exists_good_family hγ0 hc hCn hv hv0 (htail γ hγ Ω P ψ hψ) m
  obtain ⟨H, hHs, hHc, hH0, hHn, hHT⟩ := exists_shift hCc hcurve hγ hγ0 hm hw1 hwV
  have hsize := hshift γ hγ Ω P ψ hψ H (2 * C' + Cc * V) hHs hHc hH0 (by positivity) hHn
    _ univ (crossingAt 0 1 (3 ^ m) 0) hBm .univ (fun f => by simp) (subset_univ _)
    fun f hf => hHT f hf
  have hu : P.real {ω | ψ ω ∈ (univ : Set C(Plane, ℝ))} = 1 := by simp
  rw [hu, mul_one] at hsize
  have hcp : crossProb P ψ m 0 = P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0} := by
    rw [crossProb, ite_eq_right (by lia)]
  rw [hcp]
  set p := P.real {ω | ψ ω ∈ crossingAt 0 1 (3 ^ m) 0} with hp
  have h8 := exp_eq V
  have h9 := (pow_le_pow_left₀ (by positivity) hwP 2).trans hsize
  rw [h8] at h9
  have h10 : Real.exp (-(2 * Real.log 2 + 2 * V) - Cs * (2 * C' + Cc * V)) ≤ p := by
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm p]
    exact h9
  refine le_trans (Real.exp_le_exp.2 ?_) h10
  have hVm : V ≤ (Cn + v) * m := by rw [hV]; nlinarith
  have h11 : 2 * C' + Cc * V ≤ (2 * C' + Cc * (Cn + v)) * m := by
    nlinarith [mul_le_mul_of_nonneg_left hVm hCc.le]
  nlinarith [mul_le_mul_of_nonneg_left h11 hCs]

end PlanarASD
