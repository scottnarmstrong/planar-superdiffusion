module

public import PlanarASD.Statements.Density.SmallBalls
public import PlanarASD.Statements.Exits.Spreading
public import PlanarASD.Statements.Exits.Units
public import PlanarASD.Statements.Main
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.StreamTools
import PlanarASD.Proofs.Exits.AssemblySpread
import PlanarASD.Proofs.Main.MotionMoments
import PlanarASD.Proofs.Main.PathLimit
import PlanarASD.Proofs.Main.StartingPoints
import PlanarASD.Proofs.Process.PathSpace
import Mathlib.Analysis.PSeries

/-! # The spreading for `F < 0`

Proofs of `SpreadAtTimes.Stmt` and `SpreadBetween.Stmt`, proof of Proposition 3.7. The
sums over the times `t_k` converge because `t_k ≥ k`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Spread

theorem tendsto_spreadTimes {η : ℝ} (hη : η ≤ 1) : Tendsto (spreadTimes η) atTop atTop :=
  tendsto_atTop_mono (le_spreadTimes hη) tendsto_natCast_atTop_atTop

/-- `∑ t_k^{-2} < ∞`, proof of Proposition 3.7. -/
theorem summable_spreadTimes {η : ℝ} (hη : η ≤ 1) (C : ℝ) :
    Summable fun k => C * spreadTimes η k ^ (-2 : ℝ) := by
  refine Summable.mul_left C ?_
  have h : Summable fun k : ℕ => 4 * (((k : ℝ) + 1) ^ 2)⁻¹ := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
    simpa using h1.mul_left 4
  refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg
    (zero_le_one.trans (one_le_spreadTimes η k)) _) (fun k => ?_) h
  have h1 := one_le_spreadTimes η k
  have h2 := le_spreadTimes hη k
  have h3 : ((k : ℝ) + 1) / 2 ≤ spreadTimes η k := by linarith
  rw [Real.rpow_neg (by linarith), Real.rpow_two]
  calc (spreadTimes η k ^ 2)⁻¹ ≤ ((((k : ℝ) + 1) / 2) ^ 2)⁻¹ := by gcongr
    _ = _ := by field_simp; norm_num

/-- The paths that move by at least `a` up to the time `S`. -/
def moves (a S : ℝ) : Set Path := {X | ∃ s : ℝ≥0, (s : ℝ) ≤ S ∧ a ≤ ‖X s - X 0‖}

theorem moves_eq (a : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    moves a S = (fun X : Path => X - ContinuousMap.const _ (X 0)) ⁻¹' reaches 0 a S.toNNReal := by
  ext X
  simp only [moves, reaches, mem_ofPred_eq, mem_preimage]
  refine exists_congr fun s => and_congr ?_ ?_
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS]
  · simp

theorem measurableSet_moves (a : ℝ) {S : ℝ} (hS : 0 ≤ S) : MeasurableSet (moves a S) := by
  rw [moves_eq a hS]
  have h : Continuous fun X : Path => X - ContinuousMap.const ℝ≥0 (X 0) := by fun_prop
  exact h.measurable (measurableSet_reaches _ _ _)

end PlanarASD.Spread

namespace PlanarASD

open Spread

/-- **(13.38)**, proof of Proposition 3.7: the probability of a small ball at the times `t_k`. -/
theorem SpreadAtTimes.proof_of (hS : SmallBalls.Stmt) (hB : TheoremB.Stmt) :
    SpreadAtTimes.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα hF ν ε hν hε hε4 Ω _ P _ ψ hψ
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  have hz : walkExponent γ α = 2 - γ := by rw [walkExponent, max_eq_right hF.le, add_zero]
  rw [hz]
  set η := 2 * (2 - γ) * ε with hη
  have hη1 : η ≤ 1 := by rw [hη]; nlinarith
  set κ := γ * ε / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨C, hC, h⟩ := hS φ μ hφ hμ γ hγ
    (fun Ω _ P _ ψ hψ => ((hB φ μ hφ hμ γ hγ α hα).2 Ω P ψ hψ).2.2.2 hF) (2 / κ) (by positivity)
  have h := h Ω P ψ hψ ν
  have ht1 := one_le_spreadTimes η
  have ht0 : ∀ k, 0 < spreadTimes η k := fun k => one_pos.trans_le (ht1 k)
  set k₀ : ℕ → Prop := fun k => ν ^ ((2 - γ) / γ) ≤ spreadTimes η k with hk₀
  have hex : ∀ k, ∃ A : Ω → ℝ, k₀ k → Measurable A ∧
      ∫⁻ ω, ENNReal.ofReal (A ω ^ (2 / κ)) ∂P ≤ ENNReal.ofReal C ∧ (∀ ω, 1 ≤ A ω) ∧
      ∀ᵐ ω ∂P, ∀ L, IsDiffusion ν (ψ ω) L → ∀ y : Plane, ∀ b ∈ Ioc (0 : ℝ) 1,
        L 0 {X | ‖X (spreadTimes η k).toNNReal - y‖ ≤ b * spreadTimes η k ^ (1 / (2 - γ))} ≤
          ENNReal.ofReal (A ω * b ^ (γ / 2)) := by
    intro k
    by_cases hk : k₀ k
    · obtain ⟨A, a1, a2, a3, a4⟩ := h (spreadTimes η k).toNNReal hν
        (by rwa [Real.coe_toNNReal _ (ht0 k).le])
      rw [Real.coe_toNNReal _ (ht0 k).le] at a4
      exact ⟨A, fun _ => ⟨a1, a3, a2, a4⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose A hA using hex
  have hlarge : ∀ᶠ k in atTop, k₀ k := (tendsto_spreadTimes hη1).eventually_ge_atTop _
  -- Markov's inequality and the Borel–Cantelli lemma
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, k₀ k → A k ω ≤ spreadTimes η k ^ κ := by
    refine (ae_eventually_notMem_of_le (s := fun k => {ω | k₀ k ∧ spreadTimes η k ^ κ < A k ω})
      (summable_spreadTimes hη1 C) ?_).mono fun ω hω => hω.mono fun k hk h0 =>
        not_lt.1 fun h1 => hk ⟨h0, h1⟩
    filter_upwards [hlarge] with k hk
    obtain ⟨a1, a2, a3, -⟩ := hA k hk
    have hx : 0 < spreadTimes η k ^ (2 : ℝ) := Real.rpow_pos_of_pos (ht0 k) _
    have hsub : {ω | k₀ k ∧ spreadTimes η k ^ κ < A k ω} ⊆
        {ω | ENNReal.ofReal (spreadTimes η k ^ (2 : ℝ)) ≤ ENNReal.ofReal (A k ω ^ (2 / κ))} := by
      rintro ω ⟨-, h1⟩
      refine ENNReal.ofReal_le_ofReal ?_
      calc spreadTimes η k ^ (2 : ℝ) = (spreadTimes η k ^ κ) ^ (2 / κ) := by
            rw [← Real.rpow_mul (ht0 k).le]; congr 1; field_simp
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (ht0 k).le _) h1.le (by positivity)
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
      (a1.pow_const _).ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.2 hx).ne'
      ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right a2 _).trans ?_))
    rw [← ENNReal.ofReal_div_of_pos hx, Real.rpow_neg (ht0 k).le, div_eq_mul_inv]
  have hall : ∀ᵐ ω ∂P, ∀ k, k₀ k → ∀ L, IsDiffusion ν (ψ ω) L → ∀ y : Plane, ∀ b ∈ Ioc (0 : ℝ) 1,
        L 0 {X | ‖X (spreadTimes η k).toNNReal - y‖ ≤ b * spreadTimes η k ^ (1 / (2 - γ))} ≤
          ENNReal.ofReal (A k ω * b ^ (γ / 2)) := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : k₀ k
    · filter_upwards [(hA k hk).2.2.2] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hk
  have hb1 : ∀ᶠ k in atTop, 3 * spreadTimes η k ^ (-ε) ≤ 1 := by
    have h1 := ((tendsto_rpow_neg_atTop hε).comp (tendsto_spreadTimes hη1)).const_mul 3
    rw [mul_zero] at h1
    exact h1.eventually_le_const one_pos
  have hc1 : ∀ᶠ k in atTop, 3 ^ (γ / 2) * spreadTimes η k ^ (-(γ * ε / 8)) ≤ 1 := by
    have h1 := ((tendsto_rpow_neg_atTop (by positivity : 0 < γ * ε / 8)).comp
      (tendsto_spreadTimes hη1)).const_mul ((3 : ℝ) ^ (γ / 2))
    rw [mul_zero] at h1
    exact h1.eventually_le_const one_pos
  filter_upwards [hbc, hall] with ω h1 h2 L hL
  filter_upwards [h1, hlarge, hb1, hc1] with k h3 hk h4 h5
  intro t y
  have ht : 0 < t := ht0 k
  have h6 := h2 k hk L hL y (3 * t ^ (-ε)) ⟨by positivity, h4⟩
  have e1 : 3 * t ^ (-ε) * t ^ (1 / (2 - γ)) = 3 * t ^ (1 / (2 - γ) - ε) := by
    rw [mul_assoc, ← Real.rpow_add ht]; congr 2; ring
  change L 0 {X | ‖X t.toNNReal - y‖ ≤ 3 * t ^ (-ε) * t ^ (1 / (2 - γ))} ≤ _ at h6
  rw [e1] at h6
  refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
  have h7 : A k ω ≤ t ^ κ := h3 hk
  have h8 : 3 ^ (γ / 2) * t ^ (-(γ * ε / 8)) ≤ 1 := h5
  calc A k ω * (3 * t ^ (-ε)) ^ (γ / 2) ≤ t ^ κ * (3 * t ^ (-ε)) ^ (γ / 2) := by gcongr
    _ = 3 ^ (γ / 2) * t ^ (-(γ * ε / 8)) * t ^ (-(γ * ε / 8)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht.le, mul_left_comm,
          ← Real.rpow_add ht, mul_assoc, ← Real.rpow_add ht]
        congr 2
        rw [hκ]; ring
    _ ≤ 1 * t ^ (-(γ * ε / 8)) := by gcongr
    _ = _ := one_mul _

/-- Between two of the times `t_k` the particle does not move far, proof of Proposition 3.7. -/
theorem SpreadBetween.proof_of (hE : ExitCrude.Stmt) : SpreadBetween.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα hF ν ε hν hε hε4
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  have hF0 : max (excess γ α) 0 = 0 := max_eq_right hF.le
  have hz : walkExponent γ α = 2 - γ := by rw [walkExponent, hF0, add_zero]
  obtain ⟨C, hC, h⟩ := hE φ μ hφ hμ γ hγ α hα ν (ε / 2) (6 / ε) hν (by positivity) (by positivity)
  rw [hF0, hz, add_zero] at h
  rw [hz]
  intro Ω _ P _ ψ hψ
  set z := 2 - γ with hzdef
  have hz0 : 0 < z := by linarith
  set η := 2 * z * ε with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by rw [hη]; nlinarith
  have hψm := hψ.measurable
  have hsub := StreamSublinear.proof φ μ hφ hμ γ hγ Ω P ψ hψ
  obtain ⟨K, hK⟩ := StreamKernelExists.proof ν hν
  have := hK.isMarkovKernel
  have hQ : ∀ᵐ ω ∂P, IsDiffusion ν (ψ ω) (streamLaw K (ψ ω)) := by
    filter_upwards [hsub] with ω hω using hK.isDiffusion _ hω
  have ht1 := one_le_spreadTimes η
  -- the mean of the probability, by the invariance of the environment
  have key : ∀ k, let t := spreadTimes η k
      ∫⁻ ω, streamLaw K (ψ ω) 0 (shift t.toNNReal ⁻¹' moves (t ^ (1 / z - ε)) (t ^ (1 - η))) ∂P ≤
        ENNReal.ofReal (C * t ^ (-3 : ℝ)) := by
    intro k t
    have ht1 : 1 ≤ t := ht1 k
    have ht0 : 0 < t := by linarith
    set a := t ^ (1 / z - ε) with ha
    set S := t ^ (1 - η) with hS
    have ha0 : 0 < a := by positivity
    have hS1 : 1 ≤ S := Real.one_le_rpow ht1 (by linarith)
    have hS0 : 0 < S := by positivity
    have hm := measurableSet_moves a hS0.le
    set G : C(Plane, ℝ) → ℝ≥0∞ := fun f => K (f, 0) (moves a S) with hG
    have hGm : Measurable G := (K.measurable_coe hm).comp (by fun_prop)
    have e1 : ∀ᵐ ω ∂P, streamLaw K (ψ ω) 0 (shift t.toNNReal ⁻¹' moves a S) =
        ∫⁻ X, G (recentre (X t.toNNReal) (ψ ω)) ∂(streamLaw K (ψ ω) 0) := by
      filter_upwards [hsub, hQ] with ω h1 h2
      have h3 := h2.markov 0 t.toNNReal univ (moves a S) MeasurableSet.univ hm
      rw [univ_inter, Measure.restrict_univ] at h3
      rw [h3]
      refine lintegral_congr fun X => ?_
      generalize X t.toNNReal = x
      have h4 : translateLaw (streamLaw K (ψ ω)) x = streamLaw K (recentre x (ψ ω)) :=
        DiffusionUnique.proof ν _ _ _ hν (recentre x (ψ ω)).continuous
          ((DiffusionScaling.proof ν 0 _ _ hν (ψ ω).continuous h2).2 x)
          (hK.isDiffusion _ (h1.recentre x))
      change _ = streamLaw K (recentre x (ψ ω)) 0 (moves a S)
      rw [← h4, translateLaw, Kernel.map_apply' _ (measurable_translatePath x) _ hm,
        Kernel.comap_apply, add_zero]
      congr 1
      ext Y
      simp [moves, translatePath]
    rw [lintegral_congr_ae e1, DiffusionEnvironment.proof φ μ hφ hμ γ hγ Ω P ψ hψ ν hν _ hQ
      t.toNNReal G hGm]
    have hST : (1 : ℝ≥0) ≤ S.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0.le]; exact hS1
    have h5 := (h Ω P ψ hψ S.toNNReal a 0 hST ha0 _ hQ).2
    refine (lintegral_mono_ae ?_).trans (h5.trans (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [hQ] with ω h1
      refine measure_mono_ae ?_
      filter_upwards [h1.start 0] with X hX hXm
      obtain ⟨s, hs, hs2⟩ := hXm
      rw [hX] at hs2
      exact ⟨s, by rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0.le], hs2⟩
    · rw [Real.coe_toNNReal _ hS0.le]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      have e2 : S ^ (1 / z + ε / 2) / a ≤ t ^ (-(ε / 2)) := by
        rw [hS, ha, ← Real.rpow_mul ht0.le, ← Real.rpow_sub ht0]
        refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
        have e3 : (1 - η) * (1 / z + ε / 2) - (1 / z - ε) = -(ε / 2) - η * (ε / 2) := by
          rw [hη]; field_simp; ring
        rw [e3]
        have : 0 ≤ η * (ε / 2) := by positivity
        linarith
      calc (S ^ (1 / z + ε / 2) / a) ^ (6 / ε) ≤ (t ^ (-(ε / 2))) ^ (6 / ε) := by gcongr
        _ = t ^ (-3 : ℝ) := by
            rw [← Real.rpow_mul ht0.le]; congr 1; field_simp; norm_num
  have hbc := ae_eventually_notMem_of_le (μ := P) (s := fun k => {ω |
      ENNReal.ofReal (spreadTimes η k)⁻¹ ≤ streamLaw K (ψ ω) 0 (shift (spreadTimes η k).toNNReal ⁻¹'
        moves (spreadTimes η k ^ (1 / z - ε)) (spreadTimes η k ^ (1 - η)))})
      (summable_spreadTimes hη1 C) (Eventually.of_forall fun k => by
    have ht0 : 0 < spreadTimes η k := one_pos.trans_le (ht1 k)
    have hm := (Process.measurable_shift (spreadTimes η k).toNNReal) (measurableSet_moves
      (spreadTimes η k ^ (1 / z - ε)) (Real.rpow_nonneg ht0.le (1 - η)))
    have hme : Measurable fun ω => streamLaw K (ψ ω) 0 (shift (spreadTimes η k).toNNReal ⁻¹'
        moves (spreadTimes η k ^ (1 / z - ε)) (spreadTimes η k ^ (1 - η))) :=
      (K.measurable_coe hm).comp (hψm.prodMk measurable_const)
    have hi : 0 < (spreadTimes η k)⁻¹ := inv_pos.2 ht0
    refine (meas_ge_le_lintegral_div hme.aemeasurable (by simpa using hi)
      ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right (key k) _).trans ?_)
    rw [← ENNReal.ofReal_div_of_pos hi]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [div_inv_eq_mul, mul_assoc]
    congr 1
    nth_rewrite 2 [← Real.rpow_one (spreadTimes η k)]
    rw [← Real.rpow_add ht0]
    norm_num)
  filter_upwards [hbc, hsub] with ω h1 h2 L hL
  have hLK : L = streamLaw K (ψ ω) :=
    DiffusionUnique.proof ν _ _ _ hν (ψ ω).continuous hL (hK.isDiffusion _ h2)
  filter_upwards [h1] with k hk
  rw [hLK]
  refine le_trans (le_of_eq ?_) (not_le.1 hk).le
  congr 1
  ext X
  simp [moves, shift]

end PlanarASD
