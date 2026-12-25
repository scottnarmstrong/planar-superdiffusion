module

public import PlanarASD.Proofs.Exits.Moments
public import PlanarASD.Proofs.Exits.UnitsTools
public import PlanarASD.Proofs.Main.PathLimit
public import PlanarASD.Proofs.Main.TheoremC
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Exits.Ring
public import PlanarASD.Statements.Section3.Motion

/-! The assembly of Proposition 3.7(ii), from Lemmas 13.1 and 13.5. Every hypothesis is a statement
by name. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- (13.21) from Lemma 13.5. -/
theorem ExitPower.proof_of (hD : DimensionGtOne.Stmt) (h : Enclosure.Stmt) : ExitPower.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα Ω _ P _ ψ hψ ν ε hν hε
  obtain ⟨hz0, hz2⟩ := walkExponent_mem hγ (hD φ μ hφ hμ γ hγ α hα)
  have h := h φ μ hφ hμ γ hγ α hα ν hν
  set z := walkExponent γ α with hz
  have hβ : 0 < 1 / z := by positivity
  set θ := min 1 (z * ε / 4) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθz : 1 / z * (1 + θ) ≤ 1 / z + ε / 4 := by
    have : θ ≤ z * ε / 4 := min_le_right _ _
    have h2 : 1 / z * θ ≤ 1 / z * (z * ε / 4) := by gcongr
    have h3 : 1 / z * (z * ε / 4) = ε / 4 := by field_simp
    linarith
  have H := fun N : ℕ => h θ (N + 1) hθ0 (min_le_left _ _) (by positivity) Ω P ψ hψ
  filter_upwards [ae_all_iff.2 H] with ω hω L hL N
  filter_upwards [exists_three_pow hβ (hω N L hL), eventually_ge_atTop 1,
    eventually_mul_rpow_le 10 (1 / z + ε / 4) (1 / z + ε / 2) (by linarith)] with t ht h1 h2 y hy
  obtain ⟨n, hn, hn1, hn2⟩ := ht
  have h1 : (1 : ℝ) ≤ t := h1
  have ht0 : (0 : ℝ) < t := by linarith
  have a1 : (3 : ℝ) ^ ((n : ℝ) * (1 + θ)) ≤ 9 * (t : ℝ) ^ (1 / z + ε / 4) := by
    calc (3 : ℝ) ^ ((n : ℝ) * (1 + θ)) = ((3 : ℝ) ^ n) ^ (1 + θ) := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (3 * (t : ℝ) ^ (1 / z)) ^ (1 + θ) := by gcongr
      _ = 3 ^ (1 + θ) * (t : ℝ) ^ (1 / z * (1 + θ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht0.le]
      _ ≤ 3 ^ (2 : ℝ) * (t : ℝ) ^ (1 / z + ε / 4) := by
          have : θ ≤ 1 := min_le_left _ _
          gcongr
          · norm_num
          · linarith
      _ = _ := by norm_num
  have a2 : (t : ℝ) ^ (1 / z) ≤ (t : ℝ) ^ (1 / z + ε / 4) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have a3 : t ≤ ((3 : ℝ) ^ ((n : ℝ) * z)).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    calc (t : ℝ) = ((t : ℝ) ^ (1 / z)) ^ z := by
          rw [← Real.rpow_mul ht0.le, one_div_mul_cancel hz0.ne', Real.rpow_one]
      _ ≤ ((3 : ℝ) ^ n) ^ z := by gcongr
      _ = _ := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  refine (measure_mono ?_).trans ((hn y (hy.trans hn1)).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro X ⟨s, hs, hX⟩
    refine ⟨s, hs.trans a3, ?_⟩
    rw [sub_zero]
    have := norm_sub_le (X s) y
    linarith
  · have hzN : (N : ℝ) / 2 ≤ 1 / z * (N + 1) := by
      have : 1 / 2 ≤ 1 / z := one_div_le_one_div_of_le hz0 hz2.le
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    calc (3 : ℝ) ^ (-((n : ℝ) * (N + 1))) = ((3 : ℝ) ^ n) ^ (-((N : ℝ) + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ ((t : ℝ) ^ (1 / z)) ^ (-((N : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hn1
            (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
      _ = (t : ℝ) ^ (-(1 / z * (N + 1))) := by rw [← Real.rpow_mul ht0.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- Polynomial growth of the moments, from Lemma 13.1, proof of Proposition 3.7. -/
theorem MomentsPolynomial.proof_of (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hS : StreamSublinear.Stmt) (h : ExitCrude.Stmt) : MomentsPolynomial.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα Ω _ P _ ψ hψ ν hν
  have hs := hS φ μ hφ hμ γ hγ Ω P ψ hψ
  obtain ⟨K, hK⟩ := hK ν hν
  have hKm := hK.isMarkovKernel
  set e := (1 + max (excess γ α) 0) / walkExponent γ α + 1 with he
  have key : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      ∫⁻ X, ENNReal.ofReal (runMax (2 ^ k) X ^ ((m : ℝ) + 1)) ∂(K (ψ ω, 0)) ≤
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (e * (m + 1) + 1)) := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨C, hC, hc⟩ := h φ μ hφ hμ γ hγ α hα ν 1 ((m : ℝ) + 1 + 1) hν one_pos (by positivity)
    have hb : ∀ k : ℕ, ∫⁻ ω, (∫⁻ X, ENNReal.ofReal (runMax (2 ^ k) X ^ ((m : ℝ) + 1))
        ∂(K (ψ ω, 0))) ∂P ≤
        ENNReal.ofReal ((1 + ((m : ℝ) + 1) * C) * (((2 : ℝ) ^ k) ^ e) ^ ((m : ℝ) + 1)) := by
      intro k
      refine lintegral_runMax_le hK hψ.measurable hs hm (by positivity) hC.le fun a ha => ?_
      have := hc Ω P ψ hψ (2 ^ k) a 0 (one_le_pow₀ one_le_two) ha
      simpa using this
    have hme : ∀ k : ℕ, Measurable fun ω =>
        ∫⁻ X, ENNReal.ofReal (runMax (2 ^ k) X ^ ((m : ℝ) + 1)) ∂(K (ψ ω, 0)) := fun k =>
      (((measurable_runMax _).pow_const _).ennreal_ofReal.lintegral_kernel (κ := K)).comp
        (hψ.measurable.prodMk measurable_const)
    have hsum := (summable_two_pow_rpow one_pos).mul_left (1 + ((m : ℝ) + 1) * C)
    have hbad : ∀ k : ℕ, P {ω | ENNReal.ofReal (((2 : ℝ) ^ k) ^ (e * (m + 1) + 1)) ≤
        ∫⁻ X, ENNReal.ofReal (runMax (2 ^ k) X ^ ((m : ℝ) + 1)) ∂(K (ψ ω, 0))} ≤
        ENNReal.ofReal ((1 + ((m : ℝ) + 1) * C) * ((2 : ℝ) ^ k) ^ (-1 : ℝ)) := by
      intro k
      have hT : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have ha : 0 < ((2 : ℝ) ^ k) ^ (e * (m + 1) + 1) := by positivity
      refine (meas_ge_le_lintegral_div (hme k).aemeasurable (by simpa using ha)
        ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right (hb k) _).trans ?_)
      rw [← ENNReal.ofReal_div_of_pos ha]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [div_eq_iff ha.ne', mul_assoc, ← Real.rpow_mul hT.le, ← Real.rpow_add hT]
      congr 2
      ring
    filter_upwards [ae_eventually_notMem_of_le hsum (Eventually.of_forall hbad)] with ω hω
    filter_upwards [hω] with k hk using (not_le.1 hk).le
  filter_upwards [hs, ae_all_iff.2 key] with ω h1 h2 L hL p hp
  have hLm := hL.isMarkovKernel
  have hLK : L 0 = K (ψ ω, 0) := by
    rw [hU ν _ _ _ hν (ψ ω).continuous hL (hK.isDiffusion _ h1)]; rfl
  obtain ⟨m, hm⟩ := exists_nat_ge p
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨2 * max (e * (m + 1) + 1) 0 / (m + 1), ?_⟩
  filter_upwards [eventually_dyadic (h2 m), eventually_ge_atTop 2] with t ht ht2
  obtain ⟨k, -, hk, hk1, hk2⟩ := ht
  have ht2 : (2 : ℝ) ≤ t := ht2
  have hk1 : (2 : ℝ) ^ k ≤ t := hk1
  refine (maximal_mono_exponent L (by linarith : p ≤ (m : ℝ) + 1) t).trans ?_
  have e0 : ENNReal.ofReal ((m : ℝ) + 1) ≠ 0 := by simpa using hm0
  rw [maximal_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal e0 ENNReal.ofReal_ne_top
      (measurable_runMax t).aestronglyMeasurable,
    ENNReal.toReal_ofReal hm0.le, lintegral_enorm_rpow_runMax _ hm0, hLK]
  have h3 : ∫⁻ X, ENNReal.ofReal (runMax t X ^ ((m : ℝ) + 1)) ∂(K (ψ ω, 0)) ≤
      ENNReal.ofReal ((t : ℝ) ^ (2 * max (e * (m + 1) + 1) 0)) := by
    refine (lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_).trans (hk.trans
      (ENNReal.ofReal_le_ofReal ?_))
    · exact Real.rpow_le_rpow (runMax_nonneg _ _) (runMax_mono hk2 X) hm0.le
    · have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
      calc ((2 : ℝ) ^ (k + 1)) ^ (e * (m + 1) + 1) ≤
            ((2 : ℝ) ^ (k + 1)) ^ max (e * (m + 1) + 1) 0 :=
            Real.rpow_le_rpow_of_exponent_le h4 (le_max_left _ _)
        _ ≤ ((t : ℝ) ^ (2 : ℝ)) ^ max (e * (m + 1) + 1) 0 := by
            refine Real.rpow_le_rpow (by positivity) ?_ (le_max_right _ _)
            rw [Real.rpow_two, pow_succ]; nlinarith
        _ = _ := by rw [← Real.rpow_mul (by linarith)]
  refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul (by linarith),
    mul_one_div]

/-- **Proposition 3.7(ii)**. -/
theorem MotionExit.proof_of (h1 : ExitPower.Stmt) (h2 : MomentsPolynomial.Stmt) :
    MotionExit.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα Ω _ P _ ψ hψ ν ε hν hε
  filter_upwards [h1 φ μ hφ hμ γ hγ α hα Ω P ψ hψ ν ε hν hε,
    h2 φ μ hφ hμ γ hγ α hα Ω P ψ hψ ν hν] with ω h1 h2 L hL
  have hLm := hL.isMarkovKernel
  have h1 := h1 L hL
  have h2 := h2 L hL
  have hβ0 : 0 ≤ 1 / walkExponent γ α := by
    have := le_max_right (excess γ α) 0
    rw [walkExponent]
    exact one_div_nonneg.2 (by linarith [hγ.2])
  set β := 1 / walkExponent γ α
  refine ⟨?_, fun p hp => ?_⟩
  · filter_upwards [h1 2, eventually_ge_atTop 1] with t ht ht1 y hy
    have ht1 : (1 : ℝ) ≤ t := ht1
    refine (measure_mono ?_).trans ((ht y hy).trans (le_of_eq ?_))
    · rintro X ⟨s, hs, hX⟩
      exact ⟨s, hs, (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans hX⟩
    · norm_num [Real.rpow_neg_one]
  · set r := max p 1 with hr
    have hr1 : 1 ≤ r := le_max_right _ _
    have hr0 : 0 < r := by linarith
    obtain ⟨a, ha⟩ := h2 (2 * r) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_ge (4 * r * a)
    filter_upwards [ha, h1 N, eventually_ge_atTop 1,
      eventually_mul_rpow_le 2 (β + ε / 2) (β + ε) (by linarith),
      eventually_mul_rpow_le 1 0 (β + ε / 2) (by linarith)] with t h3 h4 ht1 h5 h6
    have ht1 : (1 : ℝ) ≤ t := ht1
    have ht0 : (0 : ℝ) < t := by linarith
    refine (maximal_mono_exponent L (le_max_left p 1) t).trans ?_
    set A := (t : ℝ) ^ (β + ε / 2) with hA
    have hA0 : 0 < A := by positivity
    have hD : MeasurableSet (reaches 0 A t) := measurableSet_reaches 0 A t
    have hm := measurable_runMax t
    have hrE : 1 ≤ ENNReal.ofReal r := by simpa using hr1
    have b1 : eLpNorm ((reaches 0 A t).indicator (runMax t)) (ENNReal.ofReal r) (L 0) ≤ 1 := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hD]
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal
        (by linarith : r ≤ 2 * r)) hm.aestronglyMeasurable).trans ?_
      rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hr0.le,
        ENNReal.toReal_ofReal (by linarith)]
      have c1 : eLpNorm (runMax t) (ENNReal.ofReal (2 * r)) ((L 0).restrict (reaches 0 A t)) ≤
          ENNReal.ofReal ((t : ℝ) ^ a) := by
        refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
        rw [← maximal_eq]; exact h3
      have c2 := h4 0 (by simpa using Real.rpow_nonneg t.2 β)
      have e1 : 1 / r - 1 / (2 * r) = 1 / (2 * r) := by field_simp; norm_num
      rw [e1]
      refine (mul_le_mul' c1 (ENNReal.rpow_le_rpow c2 (by positivity))).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      refine ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos ht1 ?_)
      have : a ≤ (N : ℝ) / 2 * (1 / (2 * r)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    have b2 : eLpNorm (runMax t) (ENNReal.ofReal r) (L 0) ≤
        ENNReal.ofReal A + eLpNorm ((reaches 0 A t).indicator (runMax t)) (ENNReal.ofReal r)
          (L 0) := by
      calc _ ≤ eLpNorm ((fun _ => A) + (reaches 0 A t).indicator (runMax t)) (ENNReal.ofReal r)
              (L 0) := by
            refine eLpNorm_mono_real hm.aestronglyMeasurable fun X => ?_
            rw [Real.norm_of_nonneg (runMax_nonneg t X), Pi.add_apply]
            by_cases hX : X ∈ reaches 0 A t
            · rw [indicator_of_mem hX]; exact le_add_of_nonneg_left hA0.le
            · rw [indicator_of_notMem hX, add_zero]
              rw [reaches_zero_eq] at hX
              exact (not_le.1 hX).le
        _ ≤ eLpNorm (fun _ => A) (ENNReal.ofReal r) (L 0) + _ :=
            eLpNorm_add_le hrE
        _ = _ := by
            rw [eLpNorm_const A (by simpa using hr0) (NeZero.ne _), measure_univ, ENNReal.one_rpow,
              mul_one, Real.enorm_of_nonneg hA0.le]
    rw [maximal_eq]
    refine b2.trans ((add_le_add_right b1 _).trans ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hA0.le one_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_zero] at h6
    linarith

end PlanarASD
