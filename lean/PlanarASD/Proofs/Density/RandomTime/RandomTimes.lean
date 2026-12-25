module

public import PlanarASD.Statements.Density.RandomTime
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.RandomTime.First
import PlanarASD.Proofs.Density.RandomTime.Recursion
import PlanarASD.Proofs.Density.RandomTime.SquareStep
import PlanarASD.Proofs.Density.RandomTime.Sums
import PlanarASD.Proofs.Density.RandomTime.Times
import PlanarASD.Proofs.Density.RandomTime.Tools
import PlanarASD.Proofs.Density.RandomTime.TwoTimes
import PlanarASD.Proofs.Density.RandomTime.Weights
import PlanarASD.Proofs.Density.StreamTools

/-! # The density at a random time

Lemma 12.8. Proofs of `RandomTimeDensity.Stmt` and, with it,
`TwoTimesMoments.Stmt` (Lemma 12.9). -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

open RandomTime

/-- The recursion for one stream, iterated, proof of Lemma 12.8. -/
private theorem exists_sum_bound {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : ℝ) (n : ℕ) (ψ : C(Plane, ℝ)) (P : Kernel Plane Path)
      (p : ℝ → Plane → Plane → ℝ) (x : Plane), 0 < ν → (4 : ℝ)⁻¹ ^ n ≤ ν → IsSublinear ψ →
      IsDiffusion ν ψ P → IsTransitionDensity P p →
      ∫⁻ y, timeDensity p (timeFrom 0 (n + 1)) x y ^ 2 ≤ ENNReal.ofReal C + ENNReal.ofReal C *
        ∑ k ∈ Finset.range n, (4⁻¹ : ℝ≥0∞) ^ k *
          ∫⁻ y, originWeight γ ν (recentre y ψ) * timeDensity p (timeFrom k (n - k + 1)) x y := by
  obtain ⟨C₁, hC₁, hrec⟩ := DensityRecursion.proof
  have hθ := cellPower_pos hγ
  set T : ℝ := 4 ^ (2 / cellPower γ) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (by positivity)
  set κ : ℝ := min 1 (1 / (16 * C₁ * T)) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκT : C₁ * κ * T ≤ 1 / 16 := by
    calc C₁ * κ * T ≤ C₁ * (1 / (16 * C₁ * T)) * T := by gcongr; exact min_le_right _ _
      _ = 1 / 16 := by field_simp
  have hκ1 : C₁ * κ ≤ 1 / 16 := (le_mul_of_one_le_right (by positivity) hT1).trans hκT
  obtain ⟨C₂, hC₂, hrec⟩ := hrec γ hγ κ ⟨hκ0, min_le_left _ _⟩
  obtain ⟨C₃, hC₃, hfirst⟩ := exists_first_density
  refine ⟨C₂ + C₃, by positivity, fun ν n ψ P p x hν hn hψ hP hp => ?_⟩
  set a : ℕ → ℝ≥0∞ := fun k => ∫⁻ y, timeDensity p (timeFrom k (n - k + 1)) x y ^ 2 with ha
  set Y : ℕ → ℝ≥0∞ := fun k =>
    ∫⁻ y, originWeight γ ν (recentre y ψ) * timeDensity p (timeFrom k (n - k + 1)) x y with hY
  have hstep : ∀ k < n, a k ≤ ENNReal.ofReal (C₁ * κ) * a (k + 1) +
      ENNReal.ofReal (C₂ * ((4 : ℝ) ^ k) ^ (2 / cellPower γ)) * Y k := by
    intro k hk
    have e : n - k = n - (k + 1) + 1 := by omega
    have e1 : timeFrom k (n - k + 1) =
        (expTime (4 ^ k)).conv (timeFrom (k + 1) (n - (k + 1) + 1)) := by rw [timeFrom, ← e]
    have := isProbabilityMeasure_timeFrom (k + 1) (n - (k + 1) + 1)
    have h1 := hrec ν (4 ^ k) ψ P p x (timeFrom (k + 1) (n - (k + 1) + 1)) hν hψ hP hp
      (one_le_pow₀ (by norm_num)) (timeFrom_zero _ _)
    rw [← e1] at h1
    exact h1
  have h0 := iterate_le n hstep
  have hlast : a n ≤ ENNReal.ofReal (C₃ * 16 ^ n) := by
    have := isProbabilityMeasure_expTime (r := 4 ^ n) (by positivity)
    have e1 : timeFrom n (n - n + 1) = expTime (4 ^ n) := by
      rw [Nat.sub_self, timeFrom, timeFrom, Measure.conv_dirac_zero]
    simp only [ha, e1]
    refine (hfirst ν (4 ^ n) ψ P p x hν hψ hP hp (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ hC₃.le
    rw [div_le_iff₀ hν]
    calc (4 : ℝ) ^ n = 16 ^ n * 4⁻¹ ^ n := by rw [← mul_pow]; norm_num
      _ ≤ 16 ^ n * ν := by gcongr
  have h1 : ENNReal.ofReal (C₁ * κ) ^ n * a n ≤ ENNReal.ofReal (C₂ + C₃) := by
    refine (mul_le_mul_right hlast _).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (C₁ * κ) ^ n * (C₃ * 16 ^ n) ≤ (1 / 16) ^ n * (C₃ * 16 ^ n) := by gcongr
      _ = C₃ := by
        rw [mul_left_comm, ← mul_pow]; norm_num
      _ ≤ _ := by linarith
  have h2 : ∀ k, ENNReal.ofReal (C₁ * κ) ^ k *
      (ENNReal.ofReal (C₂ * ((4 : ℝ) ^ k) ^ (2 / cellPower γ)) * Y k) ≤
        ENNReal.ofReal (C₂ + C₃) * ((4⁻¹ : ℝ≥0∞) ^ k * Y k) := by
    intro k
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left ?_ _
    have e4 : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [e4, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e5 : ((4 : ℝ) ^ k) ^ (2 / cellPower γ) = T ^ k := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [e5]
    calc (C₁ * κ) ^ k * (C₂ * T ^ k) = C₂ * (C₁ * κ * T) ^ k := by rw [mul_pow _ T]; ring
      _ ≤ (C₂ + C₃) * (1 / 4) ^ k := by
        gcongr
        · linarith
        · linarith
  refine h0.trans (add_le_add h1 ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => h2 k

/-- **Lemma 12.8**. -/
theorem RandomTimeDensity.proof : RandomTimeDensity.Stmt := by
  intro φ μ _ hφ hμ γ hγ hb q hq
  set r := max q 1 with hr
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr0 : 0 < r := by linarith
  obtain ⟨C, hC, hsum⟩ := exists_sum_bound hγ
  obtain ⟨M, hM, hmom⟩ := exists_weight_moment hφ hμ hγ hb hr1
  set c := ENNReal.ofReal C with hc
  set K : ℝ≥0∞ := 2 ^ (r - 1) * (c ^ r + c ^ r * (2 ^ r * (2 * ENNReal.ofReal M))) with hK
  have hKt : K ≠ ⊤ := by
    have h1 : c ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top
    have h2 : (2 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr0.le (by simp)
    have h3 : (2 : ℝ≥0∞) ^ (r - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
    exact ENNReal.mul_ne_top h3 (ENNReal.add_ne_top.2 ⟨h1, ENNReal.mul_ne_top h1
      (ENNReal.mul_ne_top h2 (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))⟩)
  refine ⟨1 + K.toReal, by positivity, fun Ω _ Pr _ ψ hψ ν hν Q p hQ x => ?_⟩
  have hS := StreamSublinear.proof φ μ hφ hμ γ hγ Ω Pr ψ hψ
  have := isProbabilityMeasure_timeLaw ν
  have hmeas : AEMeasurable (fun ω => ∫⁻ y, timeDensity (p ω) (timeLaw ν) x y ^ 2) Pr := by
    obtain ⟨g, hg, hgd⟩ := exists_streamDensity (θ := timeLaw ν) hν.1 (timeLaw_zero ν)
    refine ⟨fun ω => ∫⁻ y, g (ψ ω, x, y) ^ 2, ?_, ?_⟩
    · exact Measurable.lintegral_prod_right' (f := fun a : Ω × Plane => g (ψ a.1, x, a.2) ^ 2)
        ((hg.comp ((hψ.measurable.comp measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))).pow_const 2)
    · filter_upwards [hS, hQ] with ω h1 h2
      simp only [hgd _ _ _ h1 h2.1 h2.2]
  refine ⟨hmeas, ?_⟩
  set n := sInf {n : ℕ | (4 : ℝ)⁻¹ ^ n ≤ ν} with hn
  have hn' : (4 : ℝ)⁻¹ ^ n ≤ ν := by
    have hne : {n : ℕ | (4 : ℝ)⁻¹ ^ n ≤ ν}.Nonempty := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hν.1 (by norm_num : (4 : ℝ)⁻¹ < 1)
      exact ⟨m, hm.le⟩
    exact Nat.sInf_mem hne
  set Y : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ y, originWeight γ ν (recentre y (ψ ω)) *
    timeDensity (p ω) (timeFrom k (n - k + 1)) x y with hY
  have hYk : ∀ k, AEMeasurable (Y k) Pr ∧ ∫⁻ ω, Y k ω ^ r ∂Pr ≤ ENNReal.ofReal M := fun k => by
    have := isProbabilityMeasure_timeFrom k (n - k + 1)
    have h1 := lintegral_mass_rpow hφ hμ hγ hψ hν.1 hQ (θ := timeFrom k (n - k + 1))
      (timeFrom_zero _ _) x (measurable_originWeight hγ hν.1) hr1
    exact ⟨h1.1, h1.2.trans (hmom Ω Pr ψ hψ ν hν)⟩
  have hpt : ∀ᵐ ω ∂Pr, (∫⁻ y, timeDensity (p ω) (timeLaw ν) x y ^ 2) ^ r ≤
      2 ^ (r - 1) * (c ^ r + c ^ r * (2 ^ r *
        ∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ k * Y k ω ^ r)) := by
    filter_upwards [hS, hQ] with ω h1 h2
    have h3 := hsum ν n (ψ ω) (Q ω) (p ω) x hν.1 hn' h1 h2.1 h2.2
    refine (ENNReal.rpow_le_rpow h3 hr0.le).trans
      ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr1).trans ?_)
    refine mul_le_mul_right (add_le_add le_rfl ?_) _
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    exact mul_le_mul_right (sum_quarter_rpow_le (fun k => Y k ω) n hr1) _
  have hmain : ∫⁻ ω, (∫⁻ y, timeDensity (p ω) (timeLaw ν) x y ^ 2) ^ r ∂Pr ≤ K := by
    refine (lintegral_mono_ae hpt).trans ?_
    have h2r : (2 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr0.le (by simp)
    have h2r' : (2 : ℝ≥0∞) ^ (r - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
    have hcr : c ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' _ _ h2r', lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_const_mul' _ _ hcr, lintegral_const_mul' _ _ h2r,
      lintegral_finsetSum' _ fun k _ => ((hYk k).1.pow_const r).const_mul _]
    refine mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right ?_ _) _)) _
    calc ∑ k ∈ Finset.range n, ∫⁻ ω, (2⁻¹ : ℝ≥0∞) ^ k * Y k ω ^ r ∂Pr
        ≤ ∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ k * ENNReal.ofReal M := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by simp))]
          exact mul_le_mul_right (hYk k).2 _
      _ = (∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ k) * ENNReal.ofReal M :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_left (sum_half_le n) _
  calc _ ≤ ∫⁻ ω, (1 + (∫⁻ y, timeDensity (p ω) (timeLaw ν) x y ^ 2) ^ r) ∂Pr :=
        lintegral_mono fun ω => rpow_le_one_add _ hq.le (le_max_left _ _)
    _ = 1 + ∫⁻ ω, (∫⁻ y, timeDensity (p ω) (timeLaw ν) x y ^ 2) ^ r ∂Pr := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + K := add_le_add le_rfl hmain
    _ = _ := by
        rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal hKt]

/-- **Lemma 12.9**, the moments. -/
theorem TwoTimesMoments.proof : TwoTimesMoments.Stmt :=
  TwoTimesMoments.proof_of RandomTimeDensity.proof

end PlanarASD
