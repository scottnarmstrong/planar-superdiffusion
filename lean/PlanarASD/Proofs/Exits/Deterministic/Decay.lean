module

public import PlanarASD.Statements.Exits.Density
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.PDE.Spaces.Test
import PlanarASD.Proofs.Process.Square.Basics
import PlanarASD.Proofs.Exits.Deterministic.Iteration
import PlanarASD.Proofs.Exits.Decay.Halving

/-! # The deterministic part of Proposition 13.7

Proof of `DensityDecay.Stmt`, proof of Proposition 13.7, from (13.25) (`DensityHalving.proof`) and
(13.33) (`DensityLongAverage.Stmt`, taken as a hypothesis). -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

namespace DensityDecayProof

open DensityDecayTools

variable {γ α δ r ν : ℝ} {ψ : C(Plane, ℝ)} {P : Kernel Plane Path} {x : Plane}
  {u : ℝ → Plane → ℝ}

private theorem measurableSet_bigSquare (r : ℝ) : MeasurableSet (bigSquare r) :=
  (Spaces.isOpen_openSquare _ _).measurableSet

private theorem memLp (hd : IsDensityData γ α δ r ν ψ P x u) {s : ℝ} (hs : 0 < s) :
    MemLp (u s) 2 (volume.restrict (bigSquare r)) := by
  obtain ⟨p, hp⟩ := hd.isKilledDensity.evolution s hs
  have h := hp.memLp 0 le_rfl
  rwa [add_zero] at h

/-- The norm of the density does not increase (proof of Proposition 13.7). -/
private theorem eLpNorm_anti (hd : IsDensityData γ α δ r ν ψ P x u) (hν : 0 < ν) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) : eLpNorm (u t) 2 (volume.restrict (bigSquare r)) ≤
      eLpNorm (u s) 2 (volume.restrict (bigSquare r)) := by
  obtain ⟨p, hp⟩ := hd.isKilledDensity.evolution s hs
  have h := EvolutionEnergy.proof ν (2 * (r ^ 2)⁻¹) (fun y => -ψ y) (u s)
    (fun τ => u (s + τ)) p 0 hν ψ.continuous.neg (memLp hd hs) hp (t - s) (sub_nonneg.2 hst)
  rw [add_sub_cancel] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (le_self_add.trans_eq h)

/-- The bound of Nash for the killed density, proof of Proposition 13.7. -/
private theorem nash : ∃ C : ℝ, 0 < C ∧ ∀ (γ α δ r ν : ℝ) (ψ : C(Plane, ℝ))
    (P : Kernel Plane Path) (x : Plane) (u : ℝ → Plane → ℝ), IsDensityData γ α δ r ν ψ P x u →
    0 < ν → ∀ s : ℝ, 0 < s →
    eLpNorm (u s) 2 (volume.restrict (bigSquare r)) ^ 2 ≤ ENNReal.ofReal (C / (ν * s)) := by
  obtain ⟨C, hC, h⟩ := DiffusionDensity.proof
  refine ⟨C, hC, fun γ α δ r ν ψ P x u hd hν s hs => ?_⟩
  obtain ⟨p, hp, hpt⟩ := h ν ψ P hν hd.sublinear hd.isDiffusion
  have := hd.isDiffusion.isMarkovKernel
  have hK := hd.isKilledDensity
  set t : ℝ≥0 := s.toNNReal with ht
  have ht0 : 0 < t := Real.toNNReal_pos.2 hs
  have hts : (t : ℝ) = s := Real.coe_toNNReal _ hs.le
  have hum : AEStronglyMeasurable (u s) (volume.restrict (bigSquare r)) :=
    (memLp hd hs).aestronglyMeasurable
  have heval : Measurable fun ω : Path => ω t :=
    (continuous_eval_const (F := Path) t).measurable
  have hle : ∀ A : Set Plane, MeasurableSet A →
      ∫⁻ y in A, ENNReal.ofReal (u s y) ≤ (P x) ((fun ω => ω t) ⁻¹' A) := by
    intro A hA
    have h1 := congrArg (fun m : Measure Plane => m A) (hK.law t ht0)
    simp only [withDensity_apply _ hA, Measure.map_apply heval hA, hts] at h1
    rw [← h1]
    exact Measure.restrict_apply_le _ _
  have hmass : ∫⁻ y in bigSquare r, ENNReal.ofReal (u s y) ≤ 1 :=
    (hle _ (measurableSet_bigSquare r)).trans prob_le_one
  have hbound : ∀ᵐ y ∂(volume.restrict (bigSquare r)),
      ENNReal.ofReal (u s y) ≤ ENNReal.ofReal (C / (ν * s)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hum.aemeasurable.ennreal_ofReal
      fun A hA _ => ?_
    rw [Measure.restrict_restrict hA]
    have hA' := hA.inter (measurableSet_bigSquare r)
    refine (hle _ hA').trans ?_
    have h1 := congrArg (fun m : Measure Plane => m (A ∩ bigSquare r)) (hp.law t ht0 x)
    simp only [withDensity_apply _ hA', Measure.map_apply heval hA', hts] at h1
    rw [h1, lintegral_const, Measure.restrict_apply_univ, ← setLIntegral_const]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal ((hpt s hs).1 x y)
  rw [sq_eLpNorm_two hum]
  calc ∫⁻ y in bigSquare r, ENNReal.ofReal (u s y ^ 2)
      ≤ ∫⁻ y in bigSquare r, ENNReal.ofReal (C / (ν * s)) * ENNReal.ofReal (u s y) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbound] with y hy
        rw [sq, ENNReal.ofReal_mul (hK.nonneg s hs y)]
        exact mul_le_mul_left hy _
    _ = ENNReal.ofReal (C / (ν * s)) * ∫⁻ y in bigSquare r, ENNReal.ofReal (u s y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C / (ν * s)) := mul_le_of_le_one_right' hmass

/-- One step: `‖u(t)‖` in terms of `‖u(t/2)‖`, proof of Proposition 13.7, from the two bounds on the
interval `[t/2, 3t/4]`. -/
private theorem step (hd : IsDensityData γ α δ r ν ψ P x u) (hν : 0 < ν) (hδ : 0 < δ)
    (hr : 0 < r) (hr1 : r ≤ 1) {t C₁ C₂ w : ℝ} (ht : 0 < t) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hw : 0 ≤ w)
    (hhalf : ∀ h : ℝ, 0 < h → h ≤ r ^ δ * t →
      ∫⁻ s in Icc (t / 2) (3 * t / 4), ∫⁻ y in bigSquare r,
          ENNReal.ofReal ((timeMean h u s y - timeMean (2 * h) u s y) ^ 2) ≤
        ENNReal.ofReal (C₁ * t * r ^ (-(δ / 3)) * (h / t) ^ (2 / 3 : ℝ) *
          ∫ y in bigSquare r, u (t / 2) y ^ 2))
    (hlong : ∀ s ∈ Icc (t / 2) (3 * t / 4),
      ∫⁻ y in bigSquare r, ENNReal.ofReal (timeMean (r ^ δ * t) u s y ^ 2) ≤
        ENNReal.ofReal (C₂ * (r ^ (2 * δ - δ / 9) * (∫ y in bigSquare r, u (t / 2) y ^ 2) +
          r ^ (-(10 * δ)) * w ^ 2))) :
    (eLpNorm (u t) 2 (volume.restrict (bigSquare r))).toReal ≤
      (8 * √C₁ + √C₂) * r ^ (δ / 6) *
          (eLpNorm (u (t / 2)) 2 (volume.restrict (bigSquare r))).toReal +
        √C₂ * r ^ (-(5 * δ)) * w := by
  set Λ := bigSquare r with hΛ
  set J : Set ℝ := Icc (t / 2) (3 * t / 4) with hJdef
  set μΛ := volume.restrict Λ with hμΛ
  set μJ := volume.restrict J with hμJ
  have hΛm : MeasurableSet Λ := measurableSet_bigSquare r
  have hJm : MeasurableSet J := measurableSet_Icc
  have hJ0 : J ⊆ Ioi 0 := fun s hs => (half_pos ht).trans_le hs.1
  have hcont := hd.isKilledDensity.continuousOn
  have hzero := hd.isKilledDensity.eq_zero
  set a₂ : ℝ := (eLpNorm (u (t / 2)) 2 μΛ).toReal with ha₂
  have ha₂0 : 0 ≤ a₂ := ENNReal.toReal_nonneg
  have hY : ∫ y in Λ, u (t / 2) y ^ 2 = a₂ ^ 2 := by
    have hm := memLp hd (half_pos ht)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => sq_nonneg _)
      (hm.aestronglyMeasurable.pow 2), ← sq_eLpNorm_two hm.aestronglyMeasurable,
      ENNReal.toReal_pow]
  set h₀ : ℝ := r ^ δ * t with hh₀
  have hrδ : 0 < r ^ δ := Real.rpow_pos_of_pos hr _
  have hh₀0 : 0 < h₀ := mul_pos hrδ ht
  have hmean : ∀ h : ℝ,
      AEStronglyMeasurable (fun q : ℝ × Plane => timeMean h u q.1 q.2) (μJ.prod μΛ) := fun h =>
    aestronglyMeasurable_timeMean hΛm hJm hΛm hJ0 hcont hzero
  have hum : AEStronglyMeasurable (Function.uncurry u) (μJ.prod μΛ) := by
    rw [hμJ, hμΛ, Measure.prod_restrict]
    exact (hcont.mono (prod_mono hJ0 Subset.rfl)).aestronglyMeasurable (hJm.prod hΛm)
  set r6 : ℝ := r ^ (δ / 6) with hr6
  have hr60 : 0 < r6 := Real.rpow_pos_of_pos hr _
  -- the sum of the dyadic differences
  set M : ℝ := √(C₁ * t) * r6 * a₂ with hM
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr60.le) ha₂0
  have hsmall : eLpNorm (fun q : ℝ × Plane => u q.1 q.2 - timeMean h₀ u q.1 q.2) 2 (μJ.prod μΛ) ≤
      ENNReal.ofReal (4 * M) := by
    refine eLpNorm_sub_timeMean_le hΛm hJm hJ0 hcont hzero hh₀0 hM0 fun h hh hhh => ?_
    have hm : AEStronglyMeasurable
        (fun q : ℝ × Plane => timeMean h u q.1 q.2 - timeMean (2 * h) u q.1 q.2) (μJ.prod μΛ) :=
      (hmean h).sub (hmean (2 * h))
    refine eLpNorm_two_le hm (mul_nonneg hM0 (by positivity)) ?_
    rw [← sq_eLpNorm_two hm, sq_eLpNorm_two_prod _ _ hm]
    refine (hhalf h hh hhh).trans_eq (congrArg _ ?_)
    rw [hY]
    have hq : 0 ≤ h / h₀ := div_nonneg hh.le hh₀0.le
    have e1 : h / t = h / h₀ * r ^ δ := by
      rw [hh₀]
      field_simp
    have e2 : ((h / h₀) ^ (1 / 3 : ℝ)) ^ 2 = (h / h₀) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul_natCast hq]
      norm_num
    have e3 : r ^ (-(δ / 3)) * (r ^ δ) ^ (2 / 3 : ℝ) = r6 ^ 2 := by
      rw [hr6, ← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_mul_natCast hr.le]
      congr 1
      push_cast
      ring
    rw [e1, Real.mul_rpow hq hrδ.le, hM, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), e2, ← e3]
    ring
  -- the long average
  set D : ℝ := √C₂ * (r6 * a₂ + r ^ (-(5 * δ)) * w) with hD
  have hD0 : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (mul_nonneg hr60.le ha₂0) (mul_nonneg (Real.rpow_nonneg hr.le _) hw))
  have hDsq : C₂ * (r ^ (2 * δ - δ / 9) * a₂ ^ 2 + r ^ (-(10 * δ)) * w ^ 2) ≤ D ^ 2 := by
    have h1 : r ^ (2 * δ - δ / 9) ≤ r6 ^ 2 := by
      rw [hr6, ← Real.rpow_mul_natCast hr.le]
      refine Real.rpow_le_rpow_of_exponent_ge hr hr1 ?_
      push_cast
      linarith
    have h2 : r ^ (-(10 * δ)) = (r ^ (-(5 * δ))) ^ 2 := by
      rw [← Real.rpow_mul_natCast hr.le]
      congr 1
      push_cast
      ring
    rw [hD, mul_pow, Real.sq_sqrt hC₂.le, h2]
    refine mul_le_mul_of_nonneg_left ?_ hC₂.le
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg a₂)
    have h4 : 0 ≤ (r6 * a₂) * (r ^ (-(5 * δ)) * w) :=
      mul_nonneg (mul_nonneg hr60.le ha₂0) (mul_nonneg (Real.rpow_nonneg hr.le _) hw)
    linear_combination h3 + 2 * h4
  set c : ℝ := √(t / 4) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hcsq : c ^ 2 = t / 4 := Real.sq_sqrt (by positivity)
  have hJvol : volume J = ENNReal.ofReal (c ^ 2) := by
    rw [hJdef, Real.volume_Icc, hcsq]
    ring_nf
  have hlongn : eLpNorm (fun q : ℝ × Plane => timeMean h₀ u q.1 q.2) 2 (μJ.prod μΛ) ≤
      ENNReal.ofReal (c * D) := by
    refine eLpNorm_two_le (hmean h₀) (mul_nonneg hc0.le hD0) ?_
    rw [← sq_eLpNorm_two (hmean h₀), sq_eLpNorm_two_prod _ _ (hmean h₀)]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (D ^ 2)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem hJm] with s hs
      refine (hlong s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hY]
      exact hDsq
    · rw [lintegral_const, hμJ, Measure.restrict_apply_univ, hJvol,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring
  -- the norm at the time `t` is at most the mean over the interval
  have htime : ENNReal.ofReal c * eLpNorm (u t) 2 μΛ ≤
      eLpNorm (Function.uncurry u) 2 (μJ.prod μΛ) := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, sq_eLpNorm_two_prod _ _ hum, ← ENNReal.ofReal_pow hc0.le, ← hJvol, mul_comm,
      ← Measure.restrict_apply_univ J, ← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hJm] with s hs
    have hs0 : 0 < s := hJ0 hs
    change _ ≤ ∫⁻ y, ENNReal.ofReal (u s y ^ 2) ∂μΛ
    rw [← sq_eLpNorm_two (memLp hd hs0).aestronglyMeasurable]
    have hst : s ≤ t := hs.2.trans (by linarith)
    exact pow_le_pow_left' (eLpNorm_anti hd hν hs0 hst) 2
  have htri : eLpNorm (Function.uncurry u) 2 (μJ.prod μΛ) ≤
      ENNReal.ofReal (4 * M) + ENNReal.ofReal (c * D) := by
    have e : Function.uncurry u = (fun q : ℝ × Plane => u q.1 q.2 - timeMean h₀ u q.1 q.2) +
        fun q => timeMean h₀ u q.1 q.2 := by
      funext q
      exact (sub_add_cancel _ _).symm
    rw [e]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hsmall hlongn)
  have hfin := htime.trans htri
  rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hM0) (mul_nonneg hc0.le hD0)] at hfin
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le, ENNReal.toReal_ofReal
    (add_nonneg (mul_nonneg (by norm_num) hM0) (mul_nonneg hc0.le hD0))] at hreal
  have hsq : √(C₁ * t) = 2 * √C₁ * c := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have h1 := Real.sq_sqrt hC₁.le
    linear_combination (-4 * c ^ 2) * h1 - 4 * C₁ * hcsq
  refine le_of_mul_le_mul_left (hreal.trans_eq ?_) hc0
  rw [hM, hD, hsq]
  ring

end DensityDecayProof

open DensityDecayProof DensityDecayTools

/-- The deterministic part of Proposition 13.7. -/
theorem DensityDecay.proof_of (hL : DensityLongAverage.Stmt) : DensityDecay.Stmt := by
  intro γ hγ α hF hα C₀ δ hC₀ hδ hδ1
  obtain ⟨C₁, r₁, hC₁, hr₁, H1⟩ := DensityHalving.proof γ hγ α hF hα C₀ δ hC₀ hδ hδ1
  obtain ⟨C₂, r₂, hC₂, hr₂, H2⟩ := hL γ hγ α hF hα C₀ δ hC₀ hδ hδ1
  obtain ⟨CN, hCN, hnash⟩ := nash
  set A : ℝ := 8 * √C₁ + √C₂ with hA
  have hA0 : 0 < A := by
    have := Real.sqrt_pos.2 hC₁
    positivity
  set B : ℝ := √C₂ with hB
  have hB0 : 0 < B := Real.sqrt_pos.2 hC₂
  set r₃ : ℝ := (1 / (8 * A)) ^ (6 / δ) with hr₃
  have hr₃0 : 0 < r₃ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨2 * B, min (min r₁ r₂) (min r₃ 1), by positivity, by positivity, ?_⟩
  intro r hr hrr ν hν ψ P x u hd t ht htt
  have hr0 : 0 < r := by
    obtain ⟨n, hn⟩ := hr
    rw [hn]
    positivity
  have e1 := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hν0 : 0 < ν := (Real.rpow_pos_of_pos hr0 _).trans_le hν.1
  have hsmall : A * r ^ (δ / 6) ≤ 1 / 8 := by
    have h1 : r ^ (δ / 6) ≤ 1 / (8 * A) := by
      refine (Real.rpow_le_rpow hr0.le e3 (by positivity)).trans_eq ?_
      rw [hr₃, ← Real.rpow_mul (by positivity), show 6 / δ * (δ / 6) = 1 by field_simp,
        Real.rpow_one]
    refine (mul_le_mul_of_nonneg_left h1 hA0.le).trans_eq ?_
    field_simp
  set z := walkExponent γ α with hz
  have hz1 : 1 ≤ z := by
    have := le_max_right (excess γ α) 0
    rw [hz, walkExponent]
    linarith [hγ.2]
  have hz0 : 0 < z := by linarith
  set H := unitTime γ α r with hHdef
  have hH0 : 0 < H := Real.rpow_pos_of_pos hr0 _
  set w : ℝ → ℝ := fun s => (H / s) ^ (1 / z) with hw
  have htn : ∀ n : ℕ, 0 < t / 2 ^ n ∧ t / 2 ^ n ≤ C₀ * H := fun n =>
    ⟨div_pos ht (by positivity), (div_le_self ht.le (one_le_pow₀ one_le_two)).trans htt⟩
  set a : ℕ → ℝ := fun n =>
    (eLpNorm (u (t / 2 ^ n)) 2 (volume.restrict (bigSquare r))).toReal with ha
  set b : ℕ → ℝ := fun n => B * r ^ (-(5 * δ)) * w (t / 2 ^ n) with hb
  have hw0 : ∀ s, 0 < s → 0 ≤ w s := fun s hs => Real.rpow_nonneg (div_pos hH0 hs).le _
  have hstep : ∀ n, a n ≤ 1 / 8 * a (n + 1) + b n := by
    intro n
    obtain ⟨hs, hsC⟩ := htn n
    have h := step hd hν0 hδ hr0 e4 hs hC₁ hC₂ (hw0 _ hs)
      (fun h hh hhh => H1 r hr e1 ν hν ψ P x u hd _ hs hsC h hh hhh)
      (fun s hsI => by
        have h := H2 r hr e2 ν hν ψ P x u hd _ hs hsC s hsI
        have e : (H / (t / 2 ^ n)) ^ (2 / z) = w (t / 2 ^ n) ^ 2 := by
          rw [hw, ← Real.rpow_mul_natCast (div_pos hH0 hs).le]
          congr 1
          push_cast
          ring
        rwa [e] at h)
    have e : t / 2 ^ n / 2 = t / 2 ^ (n + 1) := by rw [pow_succ, div_div]
    rw [e] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hsmall ENNReal.toReal_nonneg) le_rfl)
  have hbn : ∀ n, b n ≤ 2 ^ n * b 0 := by
    intro n
    have h1 : w (t / 2 ^ n) ≤ 2 ^ n * w t := by
      have e : H / (t / 2 ^ n) = 2 ^ n * (H / t) := by
        rw [div_div_eq_mul_div]
        ring
      change (H / (t / 2 ^ n)) ^ (1 / z) ≤ 2 ^ n * (H / t) ^ (1 / z)
      rw [e, Real.mul_rpow (by positivity) (div_pos hH0 ht).le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_pos hH0 ht).le _)
      refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
        ((div_le_one hz0).2 hz1)).trans_eq (Real.rpow_one _)
    have h2 : b 0 = B * r ^ (-(5 * δ)) * w t := by simp [hb]
    rw [h2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hB0.le (Real.rpow_nonneg hr0.le _))
  set K : ℝ := √(CN / (ν * t)) with hK
  have htail : ∀ n, a n ≤ K * 2 ^ n := by
    intro n
    have h := hnash γ α δ r ν ψ P x u hd hν0 _ (htn n).1
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal
      (div_nonneg hCN.le (mul_nonneg hν0.le (htn n).1.le))] at h1
    have h2 : CN / (ν * (t / 2 ^ n)) = CN / (ν * t) * 2 ^ n := by field_simp
    rw [h2] at h1
    refine (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) two_ne_zero).1 (h1.trans ?_)
    rw [mul_pow, Real.sq_sqrt (div_nonneg hCN.le (mul_nonneg hν0.le ht.le))]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hCN.le (mul_nonneg hν0.le ht.le))
    exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero
  have hfinal := iteration (a := a) (b := b) (K := K)
    (mul_nonneg (mul_nonneg hB0.le (Real.rpow_nonneg hr0.le _)) (hw0 _ (htn 0).1))
    hstep hbn htail
  have h0 : t / 2 ^ 0 = t := by rw [pow_zero, div_one]
  simp only [ha, hb, h0] at hfinal
  rw [← ENNReal.ofReal_toReal (memLp hd ht).eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal (hfinal.trans_eq ?_)
  change 2 * (B * r ^ (-(5 * δ)) * (H / t) ^ (1 / z)) =
    2 * B * r ^ (-(5 * δ)) * (H / t) ^ (1 / z)
  ring

end PlanarASD
