module

public import PlanarASD.Proofs.Density.StreamTools
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Density.LargeSquares
public import PlanarASD.Statements.Exits.Units
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Exits.Spread.Band
import PlanarASD.Proofs.Exits.Spread.Rebase
import PlanarASD.Proofs.Exits.UnitsTools
import PlanarASD.Proofs.Main.TheoremC

/-! # Exit with a loss

Proof of `ExitCrude.Stmt`, Lemma 13.1, from
Proposition 12.6 in the units of scale `n`. The scale `n` is the paper's smallest integer with
`3^{nz} ≥ T` plus a fixed number, so that all `T ≥ 1` are treated at once. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Spread

/-- The hypothesis of Proposition 12.6 is monotone in the constants. -/
theorem hasInverseMoments_mono {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : Ω → C(Plane, ℝ)} {ν H H' σ : ℝ} {K : ℝ → ℝ} (h : HasInverseMoments P ψ ν H σ K)
    (hH0 : 0 ≤ H) (hH : H ≤ H') : HasInverseMoments P ψ ν H' σ fun q => max (K q) 0 := by
  intro q hq z l hl hl1
  have hl0 : 0 < l := by obtain ⟨n, rfl⟩ := hl; positivity
  refine (h q hq z l hl hl1).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : K q * H ≤ max (K q) 0 * H' :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0).trans
      (mul_le_mul_of_nonneg_left hH (le_max_right _ _))
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- In the units `(z, R)` the event `sup_{s ≤ T} |X_s - z| ≥ ρ` is contained in the event with
`ρ / R` and any later time. -/
theorem reaches_subset_rebase {γ R ρ : ℝ} (hR : 0 < R) (z : Plane) {T T' : ℝ≥0}
    (hT : (T : ℝ) ≤ R ^ (2 - γ) * T') :
    reaches z ρ T ⊆ rebasePath γ z R ⁻¹' reaches 0 (ρ / R) T' := by
  rintro X ⟨s, hst, hX⟩
  have hc0 : 0 < R ^ (2 - γ) := by positivity
  have hc : (0 : ℝ≥0) < (R ^ (2 - γ)).toNNReal := Real.toNNReal_pos.2 hc0
  refine ⟨s / (R ^ (2 - γ)).toNNReal, ?_, ?_⟩
  · rw [div_le_iff₀ hc, ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hc0.le, mul_comm]
    exact (NNReal.coe_le_coe.2 hst).trans hT
  · rw [rebasePath_apply, mul_div_cancel₀ _ hc.ne', sub_zero, norm_smul, norm_inv,
      Real.norm_of_nonneg hR.le, inv_mul_eq_div]
    gcongr

/-- The arithmetic of the proof of Lemma 13.1. -/
theorem crude_arith {z F ζ ζ' A B rs T x : ℝ} (hz : 1 < z) (hF : 0 ≤ F) (hF1 : F ≤ 1)
    (hζ' : 0 < ζ') (hζ1 : ζ' ≤ 1) (hζζ : 3 * ζ' ≤ ζ) (hA : 0 < A) (hB : 0 < B) (hrs : 0 < rs)
    (hT : 1 ≤ T) (hx : 0 < x) (hxT : x ≤ B * T ^ (1 / z)) :
    (A * (x ^ (F + ζ') * rs ^ (-(F + ζ')))) ^ (1 + ζ') * x ≤
      (A * (B ^ (F + ζ') * rs ^ (-(F + ζ')))) ^ (1 + ζ') * B * T ^ ((1 + F) / z + ζ) := by
  have hT0 : 0 < T := by linarith
  have hz0 : 0 < z := by linarith
  set b := F + ζ' with hb
  have hb0 : 0 < b := by linarith
  have h1 : x ^ b ≤ B ^ b * T ^ (b / z) := by
    calc x ^ b ≤ (B * T ^ (1 / z)) ^ b := by gcongr
      _ = _ := by
        rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_mul hT0.le, one_div_mul_eq_div]
  calc _ ≤ (A * (B ^ b * T ^ (b / z) * rs ^ (-b))) ^ (1 + ζ') * (B * T ^ (1 / z)) := by gcongr
    _ = (A * (B ^ b * rs ^ (-b))) ^ (1 + ζ') * B * T ^ (b / z * (1 + ζ') + 1 / z) := by
        rw [show A * (B ^ b * T ^ (b / z) * rs ^ (-b)) = A * (B ^ b * rs ^ (-b)) * T ^ (b / z) by
          ring, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hT0.le,
          Real.rpow_add hT0]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT ?_) (by positivity)
        have e : b / z * (1 + ζ') + 1 / z = (1 + F) / z + (F * ζ' + ζ' + ζ' ^ 2) / z := by
          rw [hb]; ring
        rw [e]
        have : (F * ζ' + ζ' + ζ' ^ 2) / z ≤ ζ := by
          rw [div_le_iff₀ hz0]
          nlinarith
        linarith

end PlanarASD.Spread

namespace PlanarASD

open Spread

/-- **Lemma 13.1**. -/
theorem ExitCrude.proof_of (hB : BandMoments.Stmt) (hE : ExitLarge.Stmt)
    (hD : DimensionGtOne.Stmt) : ExitCrude.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα ν ζ N hν hζ hN
  have hF0 : 0 ≤ max (excess γ α) 0 := le_max_right _ _
  have hFγ := max_excess_lt hγ (hD φ μ hφ hμ γ hγ α hα)
  have hz : walkExponent γ α = 2 - γ + max (excess γ α) 0 := rfl
  have hz1 : 1 < walkExponent γ α := by rw [hz]; linarith [hγ.2]
  have hz0 : 0 < walkExponent γ α := by linarith
  obtain ⟨ζ', hζ', hζ1, hζζ⟩ : ∃ ζ' : ℝ, 0 < ζ' ∧ ζ' ≤ 1 ∧ 3 * ζ' ≤ ζ :=
    ⟨min 1 (ζ / 3), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ζ / 3)]⟩
  obtain ⟨K, hK⟩ := hB φ μ hφ hμ γ hγ α hα ζ' hζ'
  obtain ⟨C₁, hC₁, h⟩ := hE φ μ hφ hμ γ hγ (timeGap γ α) ⟨sub_pos.2 hFγ, sub_le_self _ hF0⟩
    (fun q => max (K q) 0) N ζ' hN hζ'
  have hpow := fun n => pow_eq_unitTime γ α ν n
  simp only [unitTime] at hpow hK
  set F := max (excess γ α) 0 with hFdef
  set z := walkExponent γ α
  set rs := physicalScale γ ν with hrs
  have hrs0 : 0 < rs := physicalScale_pos γ ν
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((tendsto_unitScale γ ν).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3))
  set A := max 1 (rs ^ F) with hA
  have hA0 : 0 < A := by positivity
  set B : ℝ := 3 ^ (n₀ + 1) with hBdef
  have hB0 : 0 < B := by positivity
  set D := (A * (B ^ (F + ζ') * rs ^ (-(F + ζ')))) ^ (1 + ζ') with hDdef
  refine ⟨max C₁ 1 * (max 1 D * B) ^ N, by positivity,
    fun Ω _ P _ ψ hψ T ρ y hT hρ Q hQ => ⟨?_, ?_⟩⟩
  · exact aemeasurable_prob StreamKernelExists.proof DiffusionUnique.proof hν hψ.measurable
      (StreamSublinear.proof φ μ hφ hμ γ hγ Ω P ψ hψ) hQ
      (E := {q | q.2 ∈ reaches y ρ T}) (measurable_snd (measurableSet_reaches y ρ T)) y
  have hT1 : (1 : ℝ) ≤ T := hT
  have hT0 : (0 : ℝ) < T := by linarith
  -- the scale
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (Real.one_le_rpow hT1 (by positivity : 0 ≤ 1 / z))
    (by norm_num : (1 : ℝ) < 3)
  set n := m + 1 + n₀ with hn
  set x : ℝ := (3 : ℝ) ^ n with hx
  have hx0 : 0 < x := by positivity
  have hxB : x ≤ B * T ^ (1 / z) := by
    calc x = 3 ^ m * B := by rw [hx, hBdef, ← pow_add]; congr 1; omega
      _ ≤ _ := by rw [mul_comm]; gcongr
  have hTx : (T : ℝ) ≤ x ^ z := by
    have h1 : (T : ℝ) ^ (1 / z) ≤ x :=
      hm2.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    calc (T : ℝ) = ((T : ℝ) ^ (1 / z)) ^ z := by
          rw [← Real.rpow_mul hT0.le, one_div_mul_cancel hz0.ne', Real.rpow_one]
      _ ≤ _ := by gcongr
  set r := unitScale γ ν n with hr
  have hr0 : 0 < r := unitScale_pos γ ν n
  have hr3 : r ≤ 1 / 3 := hn₀ n (by omega)
  have hr1 : r ≤ 1 := by linarith
  have hband := unitVisc_mem_band hγ.1 hν n
  have hν1 : unitVisc γ ν n ≤ 1 :=
    hband.2.le.trans (Real.rpow_le_one (by positivity) (by linarith) hγ.1.le)
  set H := A * (r ^ (-ζ') * r ^ (-F)) with hH
  have e1 : 1 ≤ r ^ (-ζ') := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
  have e2 : 1 ≤ r ^ (-F) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
  have e3 : 1 ≤ r ^ (-ζ') * r ^ (-F) := one_le_mul_of_one_le_of_one_le e1 e2
  have hA1 : 1 ≤ A := le_max_left _ _
  have hH1 : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA1 e3
  have hH0 : 0 < H := by linarith
  have hHx : H = A * (x ^ (F + ζ') * rs ^ (-(F + ζ'))) := by
    rw [hH, ← Real.rpow_add hr0, show -ζ' + -F = -(F + ζ') by ring, hr, unitScale_rpow]
  -- the bound of the paper, for both cases
  have hD0 : 0 < D := by positivity
  have hfin : H ^ (1 + ζ') * x ≤ max 1 D * B * T ^ ((1 + F) / z + ζ) := by
    rw [hHx]
    refine (crude_arith hz1 hF0 (by linarith [hγ.2]) hζ' hζ1 hζζ hA0 hB0 hrs0 hT1 hx0 hxB).trans ?_
    gcongr
    exact le_max_right _ _
  have hC : ∀ c d : ℝ, 0 ≤ c → c ≤ max C₁ 1 → 0 ≤ d → d * ρ ≤ max 1 D * B * T ^ ((1 + F) / z + ζ) →
      c * d ^ N ≤ max C₁ 1 * (max 1 D * B) ^ N * ((T : ℝ) ^ ((1 + F) / z + ζ) / ρ) ^ N := by
    intro c d hc0 hc hd0 hd
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), ← mul_div_assoc]
    gcongr
    rwa [le_div_iff₀ hρ]
  rcases le_or_gt x ρ with hxρ | hxρ
  · have hstr := (StreamRebase.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 y (n : ℤ)
    have hx' : ((3 : ℝ) ^ (n : ℤ)) = x := by rw [zpow_natCast]
    rw [hx'] at hstr
    have hmom := hasInverseMoments_mono (H' := H)
      (hK Ω P _ hstr r (unitScale_triadic hν n) hr1 _ hband) (by positivity)
      (le_mul_of_one_le_left (by positivity) hA1)
    have h1 := h Ω P _ hstr _ ⟨unitVisc_pos γ hν n, hν1⟩ H hH1 hmom (ρ / x)
      ((one_le_div hx0).2 hxρ)
    have hE' : MeasurableSet (reaches 0 (ρ / x) H.toNNReal) := measurableSet_reaches _ _ _
    have h2 := MeanProbLE.of_rebase DiffusionScaling.proof hν hx0 y hE' rfl h1
    have hsub : reaches y ρ T ⊆ rebasePath γ y x ⁻¹' reaches 0 (ρ / x) H.toNNReal := by
      refine reaches_subset_rebase hx0 y ?_
      rw [Real.coe_toNNReal _ hH0.le]
      calc (T : ℝ) ≤ x ^ z := hTx
        _ = x ^ (2 - γ) * (rs ^ F * r ^ (-F)) := by rw [hz, Real.rpow_add hx0, hpow n]
        _ ≤ x ^ (2 - γ) * (A * (r ^ (-ζ') * r ^ (-F))) := by
            gcongr
            · exact le_max_right _ _
            · exact le_mul_of_one_le_left (by positivity) e1
    refine ((lintegral_mono fun ω => measure_mono hsub).trans (h2 Q hQ).2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine hC C₁ _ hC₁.le (le_max_left _ _) (by positivity) ?_
    calc H ^ (1 + ζ') / (ρ / x) * ρ = H ^ (1 + ζ') * x := by field_simp
      _ ≤ _ := hfin
  · calc ∫⁻ ω, Q ω y (reaches y ρ T) ∂P ≤ ∫⁻ _, 1 ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQ] with ω hω
          have := hω.isMarkovKernel
          exact prob_le_one
      _ = ENNReal.ofReal (1 * 1 ^ N) := by simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (hC 1 1 zero_le_one (le_max_right _ _) zero_le_one ?_)
          have : 1 ≤ H ^ (1 + ζ') := Real.one_le_rpow hH1 (by linarith)
          nlinarith

end PlanarASD
