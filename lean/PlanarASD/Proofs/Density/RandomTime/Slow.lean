module

public import PlanarASD.Statements.Density.SmallBalls
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.RandomTime.TwoTimes
import PlanarASD.Proofs.Density.StreamTools
import PlanarASD.Proofs.Main.StartingPoints

/-! # Streams that are not fast

Proof of `SlowStay.Stmt`, (12.34), proof of Proposition 12.10. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- The exit from a disk around the starting point, seen from the starting point. -/
private theorem translate_reaches {P : Kernel Plane Path} (z : Plane) (ρ : ℝ) (T : ℝ≥0) :
    translateLaw P z 0 (reaches 0 ρ T) = P z (reaches z ρ T) := by
  have hm := measurableSet_reaches 0 ρ T
  rw [translateLaw, Kernel.map_apply' _ (measurable_translatePath z) _ hm, Kernel.comap_apply,
    add_zero]
  congr 1
  ext X
  change (∃ s ≤ T, ρ ≤ ‖X s - z - 0‖) ↔ ∃ s ≤ T, ρ ≤ ‖X s - z‖
  simp only [sub_zero]

theorem SlowStay.proof : SlowStay.Stmt := by
  obtain ⟨C, hC, hocc⟩ := TwoTimesOccupation.proof
  refine ⟨2 * C, by positivity, fun γ hγ ν hν b hb ψ P p hψ hP hp F hF hslow t ht1 ht2 y => ?_⟩
  have := hP.isMarkovKernel
  have hb0 := hb.1
  set h := b ^ (2 - γ) with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos hb0 _
  have hh1 : h ≤ 1 := Real.rpow_le_one hb0.le hb.2 (by linarith [hγ.2])
  set ρ := b ^ (1 - γ / 8) with hρ
  have hbρ : b ≤ ρ := by
    have := Real.rpow_le_rpow_of_exponent_ge hb0 hb.2 (by linarith [hγ.1] : 1 - γ / 8 ≤ 1)
    rwa [Real.rpow_one] at this
  have hρ0 : 0 < ρ := hb0.trans_le hbρ
  set A : Set Path := {X | ‖X t - y‖ ≤ b ∧ recentre (X t) ψ ∉ F} with hA
  set B : Set Plane := Metric.ball y (3 * ρ) with hB
  have hBm : MeasurableSet B := measurableSet_ball
  have hD : MeasurableSet {z : Plane | ‖z - y‖ ≤ b ∧ recentre z ψ ∉ F} := by
    refine (measurableSet_le (measurable_id.sub_const y).norm measurable_const).inter ?_
    exact ((continuous_recentre.comp (continuous_id.prodMk continuous_const)).measurable hF).compl
  have hAt : MeasurableSet[pathFiltration t] A := by
    have h1 : Measurable[pathFiltration t] fun X : Path => X t :=
      Measurable.of_comap_le (le_iSup₂_of_le t le_rfl le_rfl)
    exact h1 hD
  -- after the time `t`
  have hstay : ∀ X ∈ A, ∀ s : ℝ≥0, s ≤ h.toNNReal → 2⁻¹ ≤ P (X t) {Z | Z s ∈ B} := by
    intro X hX s hs
    have h1 := hslow (X t) hX.2 _
      (DiffusionTranslate.proof ν (ψ (X t)) (X t) ψ P hν.1 ψ.continuous hP)
    rw [translate_reaches] at h1
    have h2 := prob_add_prob_compl (μ := P (X t)) (measurableSet_reaches (X t) ρ h.toNNReal)
    have h3 : 2⁻¹ ≤ P (X t) (reaches (X t) ρ h.toNNReal)ᶜ := by
      by_contra h4
      have h5 := ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (by simp) h1) h1 (not_le.1 h4)
      rw [h2, ENNReal.inv_two_add_inv_two] at h5
      exact lt_irrefl _ h5
    refine h3.trans (measure_mono fun Z hZ => ?_)
    have h4 : ‖Z s - X t‖ < ρ := by
      by_contra h5
      exact hZ ⟨s, hs, not_lt.1 h5⟩
    change dist (Z s) y < 3 * ρ
    rw [dist_eq_norm]
    have h6 : Z s - y = (Z s - X t) + (X t - y) := by abel
    rw [h6]
    refine (norm_add_le _ _).trans_lt ?_
    linarith [hX.1]
  have hpt : ∀ s : ℝ≥0, s ≤ h.toNNReal → 2⁻¹ * P 0 A ≤ P 0 {X | X (t + s) ∈ B} := by
    intro s hs
    have hBs : MeasurableSet {Z : Path | Z s ∈ B} := measurable_eval_path s hBm
    have h1 := hP.markov 0 t A _ hAt hBs
    have hle : (P 0) (A ∩ shift t ⁻¹' {Z | Z s ∈ B}) ≤ P 0 {X | X (t + s) ∈ B} :=
      measure_mono fun X hX => hX.2
    refine le_trans ?_ (h1.symm.trans_le hle)
    have hAm : MeasurableSet A := pathFiltration.le t _ hAt
    calc 2⁻¹ * P 0 A = ∫⁻ _ in A, 2⁻¹ ∂(P 0) := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' hAm fun X hX => hstay X hX s hs
  -- integration in time
  have ht1' : (1 / 9 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht2' : (t : ℝ) ≤ 1 := by exact_mod_cast ht2
  have hint : ENNReal.ofReal h * (2⁻¹ * P 0 A) ≤
      ∫⁻ s in Icc (1 / 9 : ℝ) 4, P 0 {X | X s.toNNReal ∈ B} := by
    have h1 : ∫⁻ _ in Icc (t : ℝ) (t + h), 2⁻¹ * P 0 A = ENNReal.ofReal h * (2⁻¹ * P 0 A) := by
      rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, mul_comm]
    rw [← h1]
    refine (setLIntegral_mono' measurableSet_Icc fun s hs => ?_).trans
      (lintegral_mono_set (Icc_subset_Icc ht1' (by linarith)))
    have h2 := hpt (s - t).toNNReal (Real.toNNReal_le_toNNReal (by linarith [hs.2]))
    have h3 : t + (s - t).toNNReal = s.toNNReal := by
      rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ (by linarith [hs.1]),
        Real.coe_toNNReal _ (by linarith [hs.1])]
      ring
    rwa [h3] at h2
  have hfin := hint.trans (hocc ν hν ψ P p hψ hP hp 0 B hBm)
  calc ENNReal.ofReal h * P 0 A = 2 * (ENNReal.ofReal h * (2⁻¹ * P 0 A)) := by
        rw [mul_left_comm (ENNReal.ofReal h), ← mul_assoc, ENNReal.mul_inv_cancel (by simp)
          (by simp), one_mul]
    _ ≤ 2 * (ENNReal.ofReal C * _) := mul_le_mul_right hfin _
    _ = _ := by
        rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, mul_assoc]

end PlanarASD
