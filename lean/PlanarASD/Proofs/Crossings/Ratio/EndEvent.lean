module

public import PlanarASD.Statements.Crossings.Access
public import PlanarASD.Statements.Crossings.Ratio
import Mathlib.Tactic.Linarith
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.Ratio.ShiftTools
import PlanarASD.Proofs.Topology.Thresholds
import PlanarASD.Proofs.Topology.Visits

/-! # Crossings that end at given points, and their extension

The deterministic part of "The extension of a crossing", proof of Proposition 6.8: the event (6.18),
and the shift of Lemma 6.7 that extends the two paths to the circle of radius `3 ^ k`. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD.Ratio

/-- (6.18), proof of Proposition 6.8: for each sign a path crosses `K(r,1)` and ends at `z σ`. -/
@[expose] def endEvent (κ r : ℝ) (z : ℤˣ → Plane) : Set C(Plane, ℝ) :=
  {f | ∀ σ, (∃ x, ‖x‖ = r ∧ JoinedIn (annulus 0 r 1 ∩ signAbove 0 σ f 0) x (z σ)) ∧
    z σ ∈ signAbove 0 σ f (2 * κ)}

theorem measurableSet_endEvent (κ r : ℝ) (z : ℤˣ → Plane) : MeasurableSet (endEvent κ r z) := by
  refine IsOpen.measurableSet ?_
  simp only [endEvent, ofPred_forall]
  refine isOpen_iInter_of_finite fun σ => IsOpen.inter ?_ ?_
  · have h1 := PathEventsOpen.proof (annulus 0 r 1) {x | ‖x‖ = r} {z σ}
    have h2 : Continuous fun f : C(Plane, ℝ) => ((((σ : ℤ) : ℝ) • f, ((σ : ℤ) : ℝ) * f 0) :
        C(Plane, ℝ) × ℝ) :=
      (continuous_const_smul _).prodMk (continuous_const.mul (continuous_eval_const _))
    refine (congrArg IsOpen ?_).mpr (h1.preimage h2)
    ext f
    have h3 : signAbove 0 σ f 0 = {w | ((σ : ℤ) : ℝ) * f 0 < (((σ : ℤ) : ℝ) • f) w} := by
      ext w
      simp [signAbove, mul_sub]
    change (∃ x, ‖x‖ = r ∧ JoinedIn (annulus 0 r 1 ∩ signAbove 0 σ f 0) x (z σ)) ↔ _
    rw [h3]
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, exists_eq_left]
  · exact isOpen_lt continuous_const (continuous_const.mul
      ((continuous_eval_const _).sub (continuous_eval_const _)))

/-- On the event of `AccessList` the ends of a crossing can be moved to the finite set, §6.3. -/
theorem exists_end {κ r : ℝ} (hκ : 0 < κ) (hr : r ≤ 1 / 3) {Z : Finset Plane} {f : C(Plane, ℝ)}
    (hG : ∀ (σ : ℤˣ) (h : ℝ), |h| ≤ κ → ∀ x y : Plane, ‖x‖ = 1 / 3 → ‖y‖ = 1 →
      JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x y →
      ∃ y' ∈ Z, JoinedIn (annulus 0 (1 / 3) 1 ∩ signAbove 0 σ f h) x y' ∧
        y' ∈ signAbove 0 σ f (2 * κ)) (hf : f ∈ crossingAt 0 r 1 0) :
    ∃ z : ℤˣ → Plane, (∀ σ, z σ ∈ Z) ∧ f ∈ endEvent κ r z := by
  have key : ∀ σ : ℤˣ, ∃ y ∈ Z, (∃ x, ‖x‖ = r ∧
      JoinedIn (annulus 0 r 1 ∩ signAbove 0 σ f 0) x y) ∧ y ∈ signAbove 0 σ f (2 * κ) := by
    intro σ
    obtain ⟨x, y, hx, hy, hxy⟩ := mem_crossingAt_iff.1 hf σ
    rw [sub_zero] at hx hy
    obtain ⟨x₁, y₁, hx₁, hy₁, h1, h2, -⟩ := CrossingPart.proof _ 0 x y (1 / 3) 1 (by norm_num)
      (by rwa [dist_zero_right, hx]) (by rw [dist_zero_right, hy]) hxy
    rw [dist_zero_right] at hx₁ hy₁
    obtain ⟨y', hy', h3, h4⟩ := hG σ 0 (by rw [abs_zero]; exact hκ.le) x₁ y₁ hx₁ hy₁
      (h2.mono fun w hw => ⟨by simpa [annulus] using hw.2, hw.1.2⟩)
    exact ⟨y', hy', ⟨x, hx, h1.trans (h3.mono fun w hw =>
      ⟨⟨hr.trans hw.1.1, hw.1.2⟩, hw.2⟩)⟩, h4⟩
  choose z hz h using key
  exact ⟨z, hz, h⟩

/-- Near a point of the unit circle the stream changes by at most `κ`, proof of Proposition 6.8. -/
theorem abs_sub_le_of_near {a γ κ M ρ : ℝ} (ha : 0 < a) (hγ : a ≤ γ) (hγ1 : γ ≤ 1) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hMρ : 3 * M * ρ ^ (a / 2) ≤ κ) {f : C(Plane, ℝ)}
    (hf : annulusNorm γ 1 f ≤ ENNReal.ofReal M) {x y : Plane} (hx : 1 ≤ ‖x‖) (hx3 : ‖x‖ ≤ 3)
    (hy : 1 ≤ ‖y‖) (hy3 : ‖y‖ ≤ 3) (hxy : ‖x - y‖ ≤ ρ) : |f x - f y| ≤ κ := by
  have h1 := (abs_sub_le (ha.trans_le hγ) hM (j := 1) le_rfl (by simpa using hf) (x := x)
    (by simpa using hx) (by simpa using hx3)).2 y (by simpa using hy) (by simpa using hy3)
  rw [pow_one] at h1
  refine h1.trans (le_trans ?_ hMρ)
  have h2 : (3 : ℝ) ^ γ ≤ 3 := by
    calc (3 : ℝ) ^ γ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
      _ = 3 := Real.rpow_one 3
  have h3 : ((3 : ℝ)⁻¹ * ‖x - y‖) ^ (γ / 2) ≤ ρ ^ (a / 2) := by
    refine (Real.rpow_le_rpow (by positivity) (?_ : _ ≤ ρ) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
    linarith [norm_nonneg (x - y)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hM) h3 (by positivity) (by positivity)

/-- The two end points are not close to each other, proof of Proposition 6.8. -/
theorem le_norm_sub {a γ κ M ρ r : ℝ} (ha : 0 < a) (hγ : a ≤ γ) (hγ1 : γ ≤ 1) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hκ : 0 < κ) (hMρ : 3 * M * ρ ^ (a / 2) ≤ κ) {f : C(Plane, ℝ)}
    (hf : annulusNorm γ 1 f ≤ ENNReal.ofReal M) {z : ℤˣ → Plane} (hz : ∀ σ, ‖z σ‖ = 1)
    (hfz : f ∈ endEvent κ r z) : ρ ≤ ‖z 1 - z (-1)‖ := by
  by_contra! h
  have h1 := abs_sub_le_of_near ha hγ hγ1 hM hρ hρ1 hMρ hf (hz 1).ge (by rw [hz]; norm_num)
    (hz (-1)).ge (by rw [hz]; norm_num) h.le
  have h2 := (hfz 1).2
  have h3 := (hfz (-1)).2
  simp only [signAbove, mem_ofPred_eq, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one] at h2 h3
  linarith [(abs_le.1 h1).2]

/-- The shift extends the two paths, proof of Proposition 6.8. -/
theorem exists_extension {a b Cc C' ρ : ℝ} (ha : 0 < a) (hb : b < 1) (hCc : 0 < Cc)
    (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hcurve : ∀ γ ∈ Icc a b, ∀ (k : ℕ) (r : ℝ) (w : ℕ → ℝ) (x y : ℤˣ → Plane), 2 ≤ k → 0 < r →
      (∀ j ∈ Icc 1 k, 1 ≤ w j) → (∀ σ, ‖x σ‖ = r ∧ ‖y σ‖ = 3 ^ k * r) →
      ρ * r ≤ ‖x 1 - x (-1)‖ → ρ * (3 ^ k * r) ≤ ‖y 1 - y (-1)‖ →
      ∃ (H : C(Plane, ℝ)) (Γ : ℤˣ → ℝ → Plane), ContDiff ℝ (⊤ : ℕ∞) H ∧ HasCompactSupport H ∧
        (∀ z, ‖z‖ ≤ r ∨ 3 ^ k * r ≤ ‖z‖ → H z = 0) ∧
        homSobolevSq (1 + γ) H ≤
          ENNReal.ofReal (C' * (w 1 ^ 2 + w k ^ 2) + Cc * ∑ j ∈ Finset.Ioo 1 k, w j ^ 2) ∧
        ∀ σ, ContinuousOn (Γ σ) (Icc r (3 ^ k * r)) ∧ Γ σ r = x σ ∧ Γ σ (3 ^ k * r) = y σ ∧
          ∀ s ∈ Icc r (3 ^ k * r), ‖Γ σ s‖ = s ∧ 0 ≤ ((σ : ℤ) : ℝ) * H (Γ σ s) ∧
            ∀ j ∈ Icc 1 k, 3 ^ (j - 1) * r ≤ s → s ≤ 3 ^ j * r → ρ * r ≤ ‖Γ σ s - x σ‖ →
              ρ * (3 ^ k * r) ≤ ‖Γ σ s - y σ‖ →
              2 * w j * (3 ^ j * r) ^ γ ≤ ((σ : ℤ) : ℝ) * H (Γ σ s))
    {γ V κ M : ℝ} (hγ : γ ∈ Icc a b) (hκ : 0 < κ) (hM : 0 ≤ M)
    (hMρ : 3 * M * ρ ^ (a / 2) ≤ κ) {k : ℕ} (hk : 1 ≤ k) {w : Fin k → ℕ} (hw1 : ∀ i, 1 ≤ w i)
    (hwV : ∑ i, (w i : ℝ) ^ 2 ≤ V) {z : ℤˣ → Plane} (hz : ∀ σ, ‖z σ‖ = 1)
    (hzz : ρ ≤ ‖z 1 - z (-1)‖) :
    ∃ H : C(Plane, ℝ), ContDiff ℝ (⊤ : ℕ∞) H ∧ HasCompactSupport H ∧ (∀ x, ‖x‖ ≤ 1 → H x = 0) ∧
      homSobolevSq (1 + γ) H ≤ ENNReal.ofReal (C' * ((M + 1) ^ 2 + 1) + Cc * V) ∧
      ∀ (r : ℝ) (f : C(Plane, ℝ)), r ≤ 1 → f ∈ endEvent κ r z →
        annulusNorm γ 1 f ≤ ENNReal.ofReal M →
        (∀ i : Fin k, annulusNorm γ ((i : ℤ) + 1) f ≤ w i) → f + H ∈ crossingAt 0 r (3 ^ k) 0 := by
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  have hγ1 : γ ≤ 1 := hγ.2.trans hb.le
  let w' : ℕ → ℝ := fun j => if j = 1 then M + 1 else pad w (j - 1)
  have hw' : ∀ j ∈ Icc 1 (k + 1), 1 ≤ w' j := fun j _ => by
    simp only [w']
    split_ifs
    · linarith
    · exact one_le_pad hw1 _
  have h3 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have h3k : (3 : ℝ) ^ (k + 1) * 1 = 3 * 3 ^ k := by ring
  obtain ⟨H, Γ, hHs, hHc, hHz, hHn, hΓ⟩ := hcurve γ hγ (k + 1) 1 w' z (opp (3 ^ (k + 1) * 1))
    (by lia) one_pos hw' (fun σ => ⟨hz σ, norm_opp (by positivity) σ⟩) (by rwa [mul_one]) (by
      rw [norm_opp_sub (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hsum : ∑ j ∈ Finset.Ioo 1 (k + 1), w' j ^ 2 ≤ V := by
    refine le_trans ?_ hwV
    rw [← sum_pad w]
    have h4 : ∑ j ∈ Finset.Ioo 1 (k + 1), w' j ^ 2 =
        ∑ j ∈ Finset.Ioo 1 (k + 1), pad w (j - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := (Finset.mem_Ioo.1 hj).1
      simp only [w']
      rw [ite_eq_right (by lia)]
    have h5 : ∑ j ∈ Finset.Ico 1 (k + 1), pad w (j - 1) ^ 2 =
        ∑ i ∈ Finset.range k, pad w i ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by simp) fun i _ => ?_
      rw [Nat.add_sub_cancel_left]
    rw [h4, ← h5]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => sq_nonneg _
    have := Finset.mem_Ioo.1 hj
    exact Finset.mem_Ico.2 ⟨by lia, this.2⟩
  have hw'1 : w' 1 = M + 1 := by simp [w']
  have hw'2 : w' (k + 1) = 1 := by
    simp only [w']
    rw [ite_eq_right (by lia)]
    simp [pad]
  rw [hw'1, hw'2, one_pow] at hHn
  have hH1 : ∀ x, ‖x‖ ≤ 1 → H x = 0 := fun x hx => hHz x (Or.inl hx)
  have hH0 : H 0 = 0 := hH1 0 (by simp)
  refine ⟨H, hHs, hHc, hH1, hHn.trans (ENNReal.ofReal_le_ofReal
    (by linarith [mul_le_mul_of_nonneg_left hsum hCc.le])), fun r f hr hfz hfM hfw => ?_⟩
  refine mem_crossingAt_iff.2 fun σ => ?_
  obtain ⟨⟨x, hx, hxz⟩, hzσ⟩ := hfz σ
  obtain ⟨hΓc, hΓ1, -, hΓs⟩ := hΓ σ
  have hmem : ∀ s ∈ Icc (1 : ℝ) (3 ^ k), s ∈ Icc (1 : ℝ) (3 ^ (k + 1) * 1) :=
    fun s hs => ⟨hs.1, by rw [h3k]; linarith [hs.2]⟩
  have hpath : JoinedIn (annulus 0 r (3 ^ k) ∩ signAbove 0 σ ⇑(f + H) 0) (Γ σ 1) (Γ σ (3 ^ k)) := by
    refine joinedIn_curve h3 (hΓc.mono hmem) fun s hs => ?_
    obtain ⟨hn, hs0, hsj⟩ := hΓs s (hmem s hs)
    refine ⟨⟨by rw [sub_zero, hn]; exact hr.trans hs.1, by rw [sub_zero, hn]; exact hs.2⟩, ?_⟩
    simp only [signAbove, mem_ofPred_eq, ContinuousMap.add_apply, hH0, add_zero]
    rw [show f (Γ σ s) + H (Γ σ s) - f 0 = f (Γ σ s) - f 0 + H (Γ σ s) by ring]
    rcases lt_or_ge ‖Γ σ s - z σ‖ ρ with hnear | hfar
    · have h4 := norm_sub_norm_le (Γ σ s) (z σ)
      rw [hn, hz] at h4
      have h5 := abs_le.1 (abs_sub_le_of_near ha hγ.1 hγ1 hM hρ (by linarith) hMρ hfM
        (x := Γ σ s) (y := z σ) (by rw [hn]; exact hs.1) (by rw [hn]; linarith)
        (hz σ).ge (by rw [hz]; norm_num) hnear.le)
      simp only [signAbove, mem_ofPred_eq] at hzσ
      rw [mul_add]
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hzσ hs0 ⊢ <;>
        linarith [h5.1, h5.2]
    obtain ⟨j, hj, h1, h2⟩ := exists_index hk hs.1 hs.2
    have hjk : j - 1 < k := by have := hj.1; have := hj.2; lia
    have hw'j := hw' j ⟨hj.1, by have := hj.2; lia⟩
    have hX : annulusNorm γ j f ≤ ENNReal.ofReal (w' j) := by
      by_cases hj1 : j = 1
      · subst hj1
        rw [hw'1]
        exact (by simpa using hfM : annulusNorm γ ((1 : ℕ) : ℤ) f ≤ ENNReal.ofReal M).trans
          (ENNReal.ofReal_le_ofReal (by linarith))
      · have h4 := hfw ⟨j - 1, hjk⟩
        have h5 : ((⟨j - 1, hjk⟩ : Fin k) : ℤ) + 1 = j := by
          have := hj.1
          simp only
          lia
        rw [h5] at h4
        simp only [w']
        rwa [ite_eq_right hj1, pad, dite_eq_left hjk, ENNReal.ofReal_natCast]
    have h6 := (abs_sub_le hγ0 (by linarith) hj.1 hX (x := Γ σ s) (by rwa [hn]) (by rwa [hn])).1
    have hp : (0 : ℝ) < ((3 : ℝ) ^ j) ^ γ := by positivity
    have h7 := hsj j ⟨hj.1, by have := hj.2; lia⟩ (by rwa [mul_one]) (by rwa [mul_one])
      (by rwa [mul_one]) (by
        have h8 := norm_sub_norm_le (opp (3 ^ (k + 1) * 1) σ) (Γ σ s)
        rw [hn, norm_opp (by positivity), norm_sub_rev] at h8
        rw [h3k] at h8 ⊢
        nlinarith [hs.2])
    rw [mul_one] at h7
    exact sign_pos h6 (mul_pos hp (by linarith)) (by linarith)
  rw [hΓ1] at hpath
  refine ⟨x, Γ σ (3 ^ k), by rwa [sub_zero], ?_, JoinedIn.trans (hxz.mono fun y hy => ?_) hpath⟩
  · rw [sub_zero, (hΓs _ (hmem _ (right_mem_Icc.2 h3))).1]
  · refine ⟨⟨hy.1.1, hy.1.2.trans h3⟩, ?_⟩
    have h4 : ‖y‖ ≤ 1 := by simpa using hy.1.2
    have h5 := hy.2
    simp only [signAbove, mem_ofPred_eq, ContinuousMap.add_apply, hH0, add_zero, hH1 y h4]
      at h5 ⊢
    exact h5

end PlanarASD.Ratio
