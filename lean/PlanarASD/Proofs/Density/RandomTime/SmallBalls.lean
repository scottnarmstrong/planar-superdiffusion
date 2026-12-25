module

public import PlanarASD.Statements.Density.RandomTime
public import PlanarASD.Statements.Density.SmallBalls
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.RandomTime.Fast
import PlanarASD.Proofs.Density.RandomTime.OneScale
import PlanarASD.Proofs.Density.RandomTime.RandomTimes
import PlanarASD.Proofs.Density.StreamTools

/-! # Small balls at a given time

Proposition 12.10(ii). Proof of `SmallBallsUnit.Stmt`, from
(12.22). The random constant is a supremum over the scales, whose power `q` is at most the sum
of the powers. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

open RandomTime

namespace RandomTime

/-- One scale of the random constant, proof of Proposition 12.10: the power `q` of the bound at the
scale `b`, divided by `b^{γq/2}`. Here `I` is the integral of `h^q` and `Z` the probability of the
bad event. -/
noncomputable def scaleTerm (D γ q b : ℝ) (I Z : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (D ^ q * b ^ (γ * q / 4 - 2)) * I + ENNReal.ofReal (b ^ (-(γ * q / 2))) * Z

theorem le_scaleTerm {D γ q b : ℝ} (hD : 0 < D) (hb : 0 < b) (hq : 1 < q) {x I Z : ℝ≥0∞}
    (hx : x ≤ 1) (h : x ≤ ENNReal.ofReal (D * b ^ (3 * γ / 4 - 2 / q)) * I ^ (1 / q) + Z) :
    x ≤ ENNReal.ofReal (2 * b ^ (γ / 2)) * scaleTerm D γ q b I Z ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  set u := ENNReal.ofReal (D * b ^ (3 * γ / 4 - 2 / q)) * I ^ (1 / q) with hu
  have h1 : x ≤ u + min Z 1 := by
    rcases le_total Z 1 with h2 | h2
    · rwa [min_eq_left h2]
    · rw [min_eq_right h2]
      exact hx.trans le_add_self
  have h2 : (min Z 1) ^ q ≤ Z := by
    have h3 := ENNReal.rpow_le_rpow_of_exponent_ge (min_le_right Z 1) hq.le
    rw [ENNReal.rpow_one] at h3
    exact h3.trans (min_le_left _ _)
  have h4 : u ^ q = ENNReal.ofReal (b ^ (γ * q / 2)) *
      (ENNReal.ofReal (D ^ q * b ^ (γ * q / 4 - 2)) * I) := by
    rw [hu, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul hb.le, mul_left_comm,
      ← Real.rpow_add hb]
    congr 2
    field_simp
    ring
  have h5 : ENNReal.ofReal (b ^ (γ * q / 2)) * (ENNReal.ofReal (b ^ (-(γ * q / 2))) * Z) = Z := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hb, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have h6 : x ^ q ≤ 2 ^ (q - 1) * (ENNReal.ofReal (b ^ (γ * q / 2)) * scaleTerm D γ q b I Z) := by
    refine (ENNReal.rpow_le_rpow h1 hq0.le).trans
      ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq.le).trans (mul_le_mul_right ?_ _))
    rw [scaleTerm, mul_add, h5, ← h4]
    exact add_le_add le_rfl h2
  have h7 := ENNReal.rpow_le_rpow h6 (by positivity : 0 ≤ 1 / q)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hb.le,
    ← ENNReal.rpow_mul, ← mul_assoc] at h7
  refine h7.trans (mul_le_mul_left ?_ _)
  have e1 : γ * q / 2 * (1 / q) = γ / 2 := by field_simp
  rw [e1, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  refine mul_le_mul_left ?_ _
  have h8 : (q - 1) * (1 / q) ≤ 1 := by
    rw [mul_one_div, div_le_one hq0]; linarith
  simpa using ENNReal.rpow_le_rpow_of_exponent_le (by simp : (1 : ℝ≥0∞) ≤ 2) h8

end RandomTime

/-- **Proposition 12.10(ii)** in the units, from (12.22). -/
theorem SmallBallsUnit.proof_of (hE : ExitOne.Stmt) : SmallBallsUnit.Stmt := by
  intro φ μ _ hφ hμ γ hγ hb q₀ hq₀
  have hγ0 := hγ.1
  set q := max q₀ (32 / γ) with hq
  have hqγ : 32 ≤ γ * q := by
    have := le_max_right q₀ (32 / γ)
    rw [← hq, div_le_iff₀ hγ0] at this
    linarith
  have hq1 : 1 < q := by nlinarith [hγ.2]
  have hq0 : 0 < q := by linarith
  set N := γ * q / 2 + 1 with hN
  have hN0 : 0 < N := by positivity
  obtain ⟨D, hD, hslow⟩ := exists_slow_ball
  obtain ⟨C₂, hC₂, hnash⟩ := exists_nash_ball
  obtain ⟨C₃, hC₃, hmom⟩ := TwoTimesMoments.proof φ μ hφ hμ γ hγ hb q hq0
  obtain ⟨C₄, hC₄, hfast⟩ := FastRare.proof_of hE φ μ hφ hμ γ hγ hb N hN0
  obtain ⟨C₅, hC₅, hexit⟩ := hE φ μ hφ hμ γ hγ hb N hN0
  set G : ℝ := D ^ q * (Real.pi * 16 * C₃) + (C₄ + C₅ * 2 ^ N) with hG
  have hG0 : 0 < G := by positivity
  set M : ℝ≥0∞ := ENNReal.ofReal G * ∑' n : ℕ, (3⁻¹ : ℝ≥0∞) ^ n with hM
  have hMt : M ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (ENNReal.inv_lt_one.2 (by norm_num))).ne'
  set c₀ : ℝ := 10 + C₂ with hc₀
  set K : ℝ≥0∞ := 2 ^ (q - 1) * (ENNReal.ofReal c₀ ^ q + ENNReal.ofReal 6 ^ q * M) with hK
  have h6t : ENNReal.ofReal 6 ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
  have h2t : (2 : ℝ≥0∞) ^ (q - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top h2t (ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top, ENNReal.mul_ne_top h6t hMt⟩)
  refine ⟨1 + K.toReal, by positivity, fun Ω _ Pr _ ψ hψ ν hν t ht1 ht2 => ?_⟩
  -- the particle
  have hS := StreamSublinear.proof φ μ hφ hμ γ hγ Ω Pr ψ hψ
  obtain ⟨S, hSk⟩ := StreamKernelExists.proof ν hν.1
  set Q : Ω → Kernel Plane Path := fun ω => streamLaw S (ψ ω) with hQdef
  have hQ : ∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω) := hS.mono fun ω h => hSk.isDiffusion _ h
  obtain ⟨p, hp⟩ := exists_particleFamily DiffusionDensity.proof hν.1 hS hQ
  obtain ⟨hm, hmom⟩ := hmom Ω Pr ψ hψ ν hν Q p hp 0
  set θ := (timeLaw ν).conv (timeLaw ν) with hθ
  -- the scales
  set b : ℕ → ℝ := fun n => (3 : ℝ)⁻¹ ^ n with hbdef
  have hb0 : ∀ n, 0 < b n := fun n => by positivity
  have hb1 : ∀ n, b n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  have hF : ∀ n, ν ^ (1 / γ) < b n → ∃ F : Set C(Plane, ℝ), MeasurableSet F ∧
      (∀ f : C(Plane, ℝ), IsSublinear f → f ∉ F → ∀ L, IsDiffusion ν f L →
        L 0 (reaches 0 (b n ^ (1 - γ / 8)) (b n ^ (2 - γ)).toNNReal) ≤ 2⁻¹) ∧
      EveryStream φ μ γ fun Pr ψ => ∀ t : ℝ≥0,
        MeanProbLE Pr ν ψ 0 (fun ω => {X | recentre (X t) (ψ ω) ∈ F})
          (ENNReal.ofReal (C₄ * b n ^ N)) := fun n hn =>
    hfast ν hν (b n) ⟨-(n : ℤ), by simp [hbdef]⟩ hn (hb1 n)
  choose F hFm hFs hFr using hF
  classical
  set I : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ∫⁻ v in Metric.ball 0 (4 * (b n)⁻¹), timeDensity (p ω) θ 0 v ^ q with hI
  set Z : ∀ n, ν ^ (1 / γ) < b n → Ω → ℝ≥0∞ := fun n hn ω =>
    Q ω 0 {X | recentre (X t) (ψ ω) ∈ F n hn} + Q ω 0 (reaches 0 ((b n)⁻¹ / 2) 1) with hZ
  set T : ℕ → Ω → ℝ≥0∞ := fun n ω => if hn : ν ^ (1 / γ) < b n ∧ n ≠ 0 then
    scaleTerm D γ q (b n) (I n ω) (Z n hn.1 ω) else 0 with hT
  have hIm : ∀ n, AEMeasurable (I n) Pr ∧
      ∫⁻ ω, I n ω ∂Pr ≤ ENNReal.ofReal (Real.pi * 16 * C₃ * (b n) ^ (-2 : ℝ)) := by
    intro n
    have hm' : AEMeasurable (Function.uncurry fun ω v => timeDensity (p ω) θ 0 v ^ q)
        (Pr.prod (volume.restrict (Metric.ball 0 (4 * (b n)⁻¹)))) :=
      (hm.pow_const q).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    refine ⟨hm'.lintegral_prod_right', ?_⟩
    simp only [hI]
    rw [lintegral_lintegral_swap hm']
    refine (lintegral_mono fun v => hmom v).trans (le_of_eq ?_)
    have := hb0 n
    rw [setLIntegral_const, volume_ball_plane 0 (by positivity), ← ENNReal.ofReal_mul hC₃.le]
    congr 1
    rw [Real.rpow_neg (hb0 n).le, Real.rpow_two, mul_pow, inv_pow]
    ring
  have hTm : ∀ n, AEMeasurable (T n) Pr ∧
      ∫⁻ ω, T n ω ∂Pr ≤ ENNReal.ofReal G * (3⁻¹ : ℝ≥0∞) ^ n := by
    intro n
    by_cases hn : ν ^ (1 / γ) < b n ∧ n ≠ 0
    swap
    · have e : T n = fun _ => 0 := funext fun ω => dite_eq_right hn
      rw [e]
      exact ⟨aemeasurable_const, by simp⟩
    have e : T n = fun ω => scaleTerm D γ q (b n) (I n ω) (Z n hn.1 ω) :=
      funext fun ω => dite_eq_left hn
    have hbn := hb0 n
    have hR : 1 ≤ (b n)⁻¹ / 2 := by
      have h1 : b n ≤ 3⁻¹ := by
        have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)
          (Nat.one_le_iff_ne_zero.2 hn.2)
        rwa [pow_one] at this
      have h2 := inv_anti₀ hbn h1
      rw [inv_inv] at h2
      linarith
    have hf := hFr n hn.1 Ω Pr ψ hψ t Q hQ
    have hx := hexit Ω Pr ψ hψ ν hν _ hR Q hQ
    have hZm : AEMeasurable (Z n hn.1) Pr := hf.1.add hx.1
    have e1 : C₅ * ((b n)⁻¹ / 2) ^ (-N) = C₅ * 2 ^ N * b n ^ N := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) two_pos.le,
        Real.inv_rpow hbn.le, inv_div, div_inv_eq_mul, mul_assoc]
    have hZi : ∫⁻ ω, Z n hn.1 ω ∂Pr ≤ ENNReal.ofReal ((C₄ + C₅ * 2 ^ N) * b n ^ N) := by
      simp only [hZ]
      rw [lintegral_add_left' hf.1, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
        ← e1]
      exact add_le_add hf.2 hx.2
    rw [e]
    refine ⟨((hIm n).1.const_mul _).add (hZm.const_mul _), ?_⟩
    simp only [scaleTerm]
    rw [lintegral_add_left' ((hIm n).1.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h3 : (3⁻¹ : ℝ≥0∞) ^ n = ENNReal.ofReal (b n) := by
      rw [hbdef, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    refine (add_le_add (mul_le_mul_right (hIm n).2 _) (mul_le_mul_right hZi _)).trans ?_
    rw [h3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hG0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : b n ^ (γ * q / 4 - 2) * b n ^ (-2 : ℝ) ≤ b n := by
      rw [← Real.rpow_add hbn]
      have := Real.rpow_le_rpow_of_exponent_ge hbn (hb1 n)
        (by linarith : 1 ≤ γ * q / 4 - 2 + (-2 : ℝ))
      rwa [Real.rpow_one] at this
    have h5 : b n ^ (-(γ * q / 2)) * b n ^ N = b n := by
      rw [← Real.rpow_add hbn, hN, neg_add_cancel_left, Real.rpow_one]
    calc _ = D ^ q * (Real.pi * 16 * C₃) * (b n ^ (γ * q / 4 - 2) * b n ^ (-2 : ℝ)) +
          (C₄ + C₅ * 2 ^ N) * (b n ^ (-(γ * q / 2)) * b n ^ N) := by ring
      _ ≤ D ^ q * (Real.pi * 16 * C₃) * b n + (C₄ + C₅ * 2 ^ N) * b n := by
          rw [h5]; gcongr
      _ = _ := by rw [hG]; ring
  -- the random constant
  set V₀ : Ω → ℝ≥0∞ := fun ω => ∑' n, T n ω with hV₀
  have hV₀m : AEMeasurable V₀ Pr := AEMeasurable.tsum fun n => (hTm n).1
  set V := hV₀m.mk V₀ with hV
  have hVm : Measurable V := hV₀m.measurable_mk
  have hVe : V₀ =ᵐ[Pr] V := hV₀m.ae_eq_mk
  have hVi : ∫⁻ ω, V ω ∂Pr ≤ M := by
    rw [← lintegral_congr_ae hVe, hV₀, lintegral_tsum fun n => (hTm n).1, hM,
      ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => (hTm n).2
  have hVt : ∀ᵐ ω ∂Pr, V ω < ⊤ := ae_lt_top hVm (ne_top_of_le_ne_top hMt hVi)
  have hA1 : ∀ ω, 1 ≤ c₀ + 6 * (V ω).toReal ^ (1 / q) := fun ω => by
    have : 0 ≤ (V ω).toReal ^ (1 / q) := by positivity
    rw [hc₀]; linarith
  refine ⟨fun ω => c₀ + 6 * (V ω).toReal ^ (1 / q),
    ((hVm.ennreal_toReal.pow_const _).const_mul _).const_add _, hA1, ?_, ?_⟩
  · -- the moments
    have hpt : ∀ ω, ENNReal.ofReal ((c₀ + 6 * (V ω).toReal ^ (1 / q)) ^ q₀) ≤
        2 ^ (q - 1) * (ENNReal.ofReal c₀ ^ q + ENNReal.ofReal 6 ^ q * V ω) := by
      intro ω
      have h1 := hA1 ω
      have h2 : ENNReal.ofReal (c₀ + 6 * (V ω).toReal ^ (1 / q)) ≤
          ENNReal.ofReal c₀ + ENNReal.ofReal 6 * V ω ^ (1 / q) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
        exact add_le_add le_rfl (mul_le_mul_right
          (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by positivity)) _)
      calc ENNReal.ofReal ((c₀ + 6 * (V ω).toReal ^ (1 / q)) ^ q₀)
          ≤ ENNReal.ofReal ((c₀ + 6 * (V ω).toReal ^ (1 / q)) ^ q) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _))
        _ = ENNReal.ofReal (c₀ + 6 * (V ω).toReal ^ (1 / q)) ^ q :=
            (ENNReal.ofReal_rpow_of_nonneg (by linarith) hq0.le).symm
        _ ≤ (ENNReal.ofReal c₀ + ENNReal.ofReal 6 * V ω ^ (1 / q)) ^ q :=
            ENNReal.rpow_le_rpow h2 hq0.le
        _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq1.le
        _ = _ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ h2t, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_const_mul' _ _ h6t]
    refine (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right hVi _)) _).trans ?_
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKt]
    exact le_add_self
  · -- the bound
    filter_upwards [hS, hp, hVe, hVt] with ω hω1 hω2 hω3 hω4 L hL y β hβ
    rw [DiffusionUnique.proof ν (ψ ω) L (Q ω) hν.1 (ψ ω).continuous hL hω2.1]
    have := hω2.1.isMarkovKernel
    have hβ0 := hβ.1
    set A := c₀ + 6 * (V ω).toReal ^ (1 / q) with hA
    have hVq : 0 ≤ (V ω).toReal ^ (1 / q) := by positivity
    have hβγ : 0 < β ^ (γ / 2) := Real.rpow_pos_of_pos hβ0 _
    rcases le_or_gt β (ν ^ (1 / γ)) with h1 | h1
    · refine (hnash γ hγ ν hν β hβ h1 (ψ ω) (Q ω) hω1 hω2.1 t ht1 y).trans
        (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_right ?_ hβγ.le
      rw [hA, hc₀]; linarith
    have h3γ : (3 : ℝ) ^ (γ / 2) ≤ 3 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by linarith [hγ.2] : γ / 2 ≤ 1)
      rwa [Real.rpow_one] at this
    rcases lt_or_ge (1 / 3) β with h2 | h2
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 1 ≤ 3 * β ^ (γ / 2) := by
        have h4 : (1 : ℝ) ≤ (3 * β) ^ (γ / 2) := Real.one_le_rpow (by linarith) (by positivity)
        rw [Real.mul_rpow (by norm_num) hβ0.le] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right h3γ hβγ.le)
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ hβγ.le)
      rw [hA, hc₀]; linarith
    -- the choice of the scale
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hβ0 hβ.2 (by norm_num : (0 : ℝ) < 3⁻¹)
      (by norm_num)
    have hn3 : b n < 3 * β := by
      rw [pow_succ] at hn1
      change (3 : ℝ)⁻¹ ^ n < 3 * β
      linarith
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp only [hbdef, pow_zero] at hn3
      linarith
    have hn4 : ν ^ (1 / γ) < b n := h1.trans_le hn2
    have hbn := hb0 n
    have hTn : T n ω = scaleTerm D γ q (b n) (I n ω) (Z n hn4 ω) := dite_eq_left ⟨hn4, hn0⟩
    have hb3 : b n ≤ 1 / 3 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)
        (Nat.one_le_iff_ne_zero.2 hn0)
      rw [pow_one] at this
      change (3 : ℝ)⁻¹ ^ n ≤ 1 / 3
      linarith
    have hscale : Q ω 0 {X | ‖X t - y‖ ≤ b n} ≤
        ENNReal.ofReal (D * b n ^ (3 * γ / 4 - 2 / q)) * I n ω ^ (1 / q) + Z n hn4 ω := by
      rcases le_or_gt ‖y‖ (b n)⁻¹ with hy | hy
      · have h3 := hslow γ hγ ν hν (b n) ⟨hbn, hb1 n⟩ q hq1 (ψ ω) (Q ω) (p ω) hω1 hω2.1 hω2.2
          (F n hn4) (hFm n hn4) (hFs n hn4) t ht1 ht2 y hy
        have h4 : {X : Path | ‖X t - y‖ ≤ b n} ⊆
            {X | ‖X t - y‖ ≤ b n ∧ recentre (X t) (ψ ω) ∉ F n hn4} ∪
              {X | recentre (X t) (ψ ω) ∈ F n hn4} := fun X hX => by
          by_cases h5 : recentre (X t) (ψ ω) ∈ F n hn4
          · exact Or.inr h5
          · exact Or.inl ⟨hX, h5⟩
        exact (measure_mono h4).trans ((measure_union_le _ _).trans
          (add_le_add h3 le_self_add))
      · have h4 : {X : Path | ‖X t - y‖ ≤ b n} ⊆ reaches 0 ((b n)⁻¹ / 2) 1 := fun X hX => by
          refine ⟨t, ht2, ?_⟩
          have h5 : ‖y‖ ≤ ‖X t‖ + ‖X t - y‖ := by
            have := norm_sub_le (X t) (X t - y)
            rwa [sub_sub_cancel] at this
          have h6 : ‖X t - y‖ ≤ b n := hX
          have h7 : 3 ≤ (b n)⁻¹ := by
            have := inv_anti₀ hbn hb3
            rwa [one_div, inv_inv] at this
          rw [sub_zero]
          linarith
        exact (measure_mono h4).trans (le_add_self.trans le_add_self)
    have h5 := le_scaleTerm hD hbn hq1 prob_le_one hscale
    rw [← hTn] at h5
    have h6 : T n ω ≤ V ω := by
      rw [← hω3]
      exact ENNReal.le_tsum (f := fun n => T n ω) n
    have h7 : Q ω 0 {X | ‖X t - y‖ ≤ β} ≤ Q ω 0 {X | ‖X t - y‖ ≤ b n} :=
      measure_mono fun X (hX : ‖X t - y‖ ≤ β) => hX.trans hn2
    refine h7.trans (h5.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow h6 (by positivity)) _).trans
      ?_))
    nth_rw 1 [← ENNReal.ofReal_toReal hω4.ne]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : b n ^ (γ / 2) ≤ 3 * β ^ (γ / 2) := by
      refine (Real.rpow_le_rpow hbn.le hn3.le (by positivity)).trans ?_
      rw [Real.mul_rpow (by norm_num) hβ0.le]
      exact mul_le_mul_of_nonneg_right h3γ hβγ.le
    calc 2 * b n ^ (γ / 2) * (V ω).toReal ^ (1 / q)
        ≤ 2 * (3 * β ^ (γ / 2)) * (V ω).toReal ^ (1 / q) := by gcongr
      _ = 6 * (V ω).toReal ^ (1 / q) * β ^ (γ / 2) := by ring
      _ ≤ A * β ^ (γ / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hβγ.le
          rw [hA, hc₀]; linarith

end PlanarASD
