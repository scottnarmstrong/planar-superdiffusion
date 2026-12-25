module

public import PlanarASD.Statements.Exits.Density
import PlanarASD.Proofs.Exits.Decay.Curve
import PlanarASD.Proofs.Exits.Decay.Link
import PlanarASD.Proofs.Exits.Decay.Local
import PlanarASD.Proofs.Exits.Decay.OneTime
import PlanarASD.Proofs.Exits.Decay.Scale
import PlanarASD.Proofs.Exits.Tests.Basic
import PlanarASD.Proofs.Process.Square.Setting
import PlanarASD.Proofs.Inverse.AssemblyBasic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Averages over `h` and over `2h`

Proof of `DensityHalving.Stmt`, (13.25), proof of Proposition 13.7. The bound at one time is
integrated over `s ∈ [t/2, 3t/4]`, and `l` is chosen with `T_l` comparable to `h (h/t)^{1/3}`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace PlanarASD.Decay

open SquareSemi

/-- The integral over `s` of the integrals of `G` over the intervals `(s, s + e]`. -/
private theorem sliding {G : ℝ → ℝ} {R e T : ℝ} (hG0 : ∀ τ, 0 ≤ G τ) (hR : 0 ≤ R) (he : 0 ≤ e)
    (hT : R + e ≤ T) (hG : IntegrableOn G (Ioc 0 T)) :
    ContinuousOn (fun s => ∫ τ in Ioc s (s + e), G τ) (Icc 0 R) ∧
      ∫ s in (0 : ℝ)..R, ∫ τ in Ioc s (s + e), G τ ≤ e * ∫ τ in Ioc 0 T, G τ := by
  set Φ : ℝ → ℝ := fun x => ∫ τ in Ioc 0 x, G τ with hΦ
  have hc : ContinuousOn Φ (Icc 0 T) := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 hG)
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => integral_nonneg fun τ => hG0 τ
  have hΦT : ∀ x ≤ T, Φ x ≤ Φ T := fun x hx =>
    setIntegral_mono_set hG (Eventually.of_forall hG0) (Ioc_subset_Ioc_right hx).eventuallyLE
  have e1 : ∀ s ∈ Icc 0 R, ∫ τ in Ioc s (s + e), G τ = Φ (s + e) - Φ s := fun s hs => by
    have h1 : Φ (s + e) = Φ s + ∫ τ in Ioc s (s + e), G τ := by
      rw [hΦ]
      dsimp only
      rw [← Ioc_union_Ioc_eq_Ioc hs.1 (by linarith : s ≤ s + e)]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hG.mono_set (Ioc_subset_Ioc_right (by linarith [hs.2])))
        (hG.mono_set (Ioc_subset_Ioc hs.1 (by linarith [hs.2])))
    linarith
  have c1 : ContinuousOn (fun s => Φ (s + e)) (Icc 0 R) :=
    hc.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have c2 : ContinuousOn Φ (Icc 0 R) := hc.mono (Icc_subset_Icc_right (by linarith))
  refine ⟨(c1.sub c2).congr e1, ?_⟩
  have hii : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → IntervalIntegrable Φ volume a b := fun a b h1 h2 h3 =>
    (hc.mono (by rw [uIcc_of_le h2]; exact Icc_subset_Icc h1 h3)).intervalIntegrable
  have e2 : ∫ s in (0 : ℝ)..R, ∫ τ in Ioc s (s + e), G τ = ∫ s in (0 : ℝ)..R, (Φ (s + e) - Φ s) :=
    intervalIntegral.integral_congr fun s hs => e1 s (by rwa [uIcc_of_le hR] at hs)
  have i1 : IntervalIntegrable (fun s => Φ (s + e)) volume 0 R :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hR])
  rw [e2, intervalIntegral.integral_sub i1 (hii 0 R le_rfl hR (by linarith)),
    intervalIntegral.integral_comp_add_right Φ, zero_add]
  have a1 := intervalIntegral.integral_add_adjacent_intervals (hii 0 e le_rfl he (by linarith))
    (hii e (R + e) he (by linarith) hT)
  have a2 := intervalIntegral.integral_add_adjacent_intervals (hii 0 R le_rfl hR (by linarith))
    (hii R (R + e) hR (by linarith) hT)
  have b1 : 0 ≤ ∫ s in (0 : ℝ)..e, Φ s := intervalIntegral.integral_nonneg he fun s _ => hΦ0 s
  have b2 : ∫ s in R..(R + e), Φ s ≤ ∫ _ in R..(R + e), Φ T :=
    intervalIntegral.integral_mono_on (by linarith) (hii R (R + e) hR (by linarith) hT)
      (by simp) fun s hs => hΦT s (hs.2.trans hT)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at b2
  linarith

/-- The arithmetic of the proof of Proposition 13.7. -/
private theorem choice_le {t η T Y : ℝ} (ht : 0 < t) (hη : 0 < η) (hηt : η ≤ t) (hY : 0 ≤ Y)
    (h1 : η * (η / t) ^ (1 / 3 : ℝ) / 9 ≤ T) (h2 : T ≤ η * (η / t) ^ (1 / 3 : ℝ)) :
    (8 * η / T + 3 * T / η) * (η * Y) + t / 4 * (12 * T ^ 2 / η ^ 2 * Y) ≤
      78 * t * (η / t) ^ (2 / 3 : ℝ) * Y := by
  have hq : 0 < η / t := by positivity
  set ρ := (η / t) ^ (1 / 3 : ℝ) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hq.le ((div_le_one ht).2 hηt) (by norm_num)
  have e1 : (η / t) ^ (2 / 3 : ℝ) = ρ ^ 2 := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
  have e2 : η = t * ρ ^ 3 := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num; field_simp
  have hT : 0 < T := lt_of_lt_of_le (by positivity) h1
  have a1 : 8 * η / T * η ≤ 72 * (t * ρ ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    calc 8 * η * η = 72 * (t * ρ ^ 2) * (η * ρ / 9) := by
          nth_rewrite 2 [e2]; ring
      _ ≤ _ := by gcongr
  have a2 : 3 * T / η * η ≤ 3 * (t * ρ ^ 2) := by
    rw [div_mul_cancel₀ _ hη.ne']
    have : η * ρ ≤ t * ρ ^ 2 := by
      rw [e2]
      calc t * ρ ^ 3 * ρ = t * ρ ^ 2 * ρ ^ 2 := by ring
        _ ≤ t * ρ ^ 2 * 1 := by gcongr; exact pow_le_one₀ hρ0.le hρ1
        _ = _ := mul_one _
    linarith
  have a3 : 12 * T ^ 2 / η ^ 2 ≤ 12 * ρ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc 12 * T ^ 2 ≤ 12 * (η * ρ) ^ 2 := by gcongr
      _ = _ := by ring
  rw [e1]
  calc _ = (8 * η / T * η + 3 * T / η * η + t / 4 * (12 * T ^ 2 / η ^ 2)) * Y := by ring
    _ ≤ (72 * (t * ρ ^ 2) + 3 * (t * ρ ^ 2) + t / 4 * (12 * ρ ^ 2)) * Y := by gcongr
    _ = _ := by ring

/-- Half the difference of two averages over adjacent intervals. -/
private theorem timeMean_sub {u : ℝ → Plane → ℝ} {y : Plane} {s η : ℝ} (hη : 0 < η)
    (hi : IntegrableOn (fun τ => u τ y) (Ioc s (s + 2 * η))) :
    timeMean η u s y - timeMean (2 * η) u s y =
      2⁻¹ * (η⁻¹ * (∫ τ in Ioc s (s + η), u τ y) -
        η⁻¹ * ∫ τ in Ioc (s + η) (s + 2 * η), u τ y) := by
  have e : ∫ τ in Ioc s (s + 2 * η), u τ y =
      (∫ τ in Ioc s (s + η), u τ y) + ∫ τ in Ioc (s + η) (s + 2 * η), u τ y := by
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith : s ≤ s + η) (by linarith : s + η ≤ s + 2 * η)]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi.mono_set (Ioc_subset_Ioc_right (by linarith)))
      (hi.mono_set (Ioc_subset_Ioc_left (by linarith)))
  rw [timeMean, timeMean, e]
  field_simp
  ring

end PlanarASD.Decay

namespace PlanarASD

open SquareSemi Decay

/-- **(13.25)**, proof of Proposition 13.7: the difference of the averages over intervals of the
lengths `h` and `2h`. -/
theorem DensityHalving.proof : DensityHalving.Stmt := by
  intro γ hγ α _ hα C₀ δ hC₀ hδ _
  obtain ⟨r₁, hr₁, hsmall⟩ := ExitTests.exists_threshold
    ((ExitTests.eventually_mul_rpow_le hδ 1 (by norm_num : (0 : ℝ) < 1 / 8)).and
      (ExitTests.eventually_mul_rpow_le hδ C₀ (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨78, min r₁ 1, by norm_num, by positivity,
    fun r hr hrr ν _ f P x u hD t ht htC η hη hηt => ?_⟩
  have hr0 : 0 < r := by obtain ⟨n, rfl⟩ := hr; positivity
  have hr1 : r ≤ 1 := hrr.trans (min_le_right _ _)
  obtain ⟨hs1, hs2⟩ := hsmall r hr0 (hrr.trans (min_le_left _ _))
  rw [one_mul] at hs1
  have hν : 0 < ν := by
    rename_i hb
    exact (Real.rpow_pos_of_pos hr0 γ).trans_le hb.1
  have hP := hD.isDiffusion.isMarkovKernel
  have hu := hD.isKilledDensity
  have ht2 : 0 < t / 2 := half_pos ht
  obtain ⟨M, hM⟩ := exists_stream (ψ := fun y => -f y) f.continuous.neg 0 (2 * (r ^ 2)⁻¹)
  have h : Setting (bigSquare r) ν (fun y => -f y) M := setting_square hν hM
  set F := (memLp_density hu ht2).toLp (u (t / 2)) with hF
  have hY : ∫ y in bigSquare r, u (t / 2) y ^ 2 = ‖F‖ ^ 2 :=
    (sq_norm_HU (memLp_density hu ht2).coeFn_toLp).symm
  have hη8 : η ≤ t / 8 := by nlinarith
  -- the choice of `l`
  have hH := unitTime_pos (γ := γ) (α := α) hr0
  have hρ1 : (η / t) ^ (1 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one ht).2 (by linarith)) (by norm_num)
  have hX0 : 0 < η * (η / t) ^ (1 / 3 : ℝ) := by positivity
  have hXH : η * (η / t) ^ (1 / 3 : ℝ) < unitTime γ α r := by
    calc η * (η / t) ^ (1 / 3 : ℝ) ≤ η * 1 := by gcongr
      _ ≤ r ^ δ * (C₀ * unitTime γ α r) := by
          rw [mul_one]; exact hηt.trans (by gcongr)
      _ = C₀ * r ^ δ * unitTime γ α r := by ring
      _ ≤ 1 / 2 * unitTime γ α r := by gcongr
      _ < _ := by linarith
  obtain ⟨l, hl, hl0, hl1, hT1, hT2⟩ := exists_scale hr0 hr1 (timeGap_nonneg hγ hα) hX0 hXH
  set T := relaxTime γ α r l
  have hT0 : 0 < T := relaxTime_pos hr0 hl0
  set L := r ^ (-(δ / 9)) with hL
  have hL0 : 0 < L := Real.rpow_pos_of_pos hr0 _
  have hL3 : L ^ 3 = r ^ (-(δ / 3)) := by
    rw [hL, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    ring
  set J : ℝ → ℝ := fun σ => ∫ τ in Ioc σ (σ + 2 * η), ‖gradOrbit h F τ‖ ^ 2 with hJ
  set B : ℝ → ℝ := fun σ => L ^ 3 * ((8 * η / T + 3 * T / η) * (ν * J σ) +
    12 * T ^ 2 / η ^ 2 * ‖F‖ ^ 2) with hB
  -- one time
  have hone : ∀ s ∈ Icc (t / 2) (3 * t / 4), ∫⁻ y in bigSquare r,
      ENNReal.ofReal ((timeMean η u s y - timeMean (2 * η) u s y) ^ 2) ≤
        ENNReal.ofReal (B (s - t / 2)) := by
    intro s hs
    obtain ⟨σ, hσ⟩ : ∃ σ, s = t / 2 + σ := ⟨s - t / 2, by ring⟩
    have hσ0 : 0 ≤ σ := by linarith [hs.1]
    have m1 := mean_ae_eq_avg h hu ht2 hσ0 (by linarith : σ ≤ σ + η)
    have m2 := mean_ae_eq_avg h hu ht2 (by linarith : 0 ≤ σ + η)
      (by linarith : σ + η ≤ σ + 2 * η)
    rw [← hF] at m1 m2
    have hae : (fun y => timeMean η u s y - timeMean (2 * η) u s y)
        =ᵐ[volume.restrict (bigSquare r)] (dif h F η σ).1 := by
      have c1 := Lp.coeFn_smul (2⁻¹ : ℝ) ((avg h F σ (σ + η)).1 - (avg h F (σ + η) (σ + 2 * η)).1)
      have c2 := Lp.coeFn_sub (avg h F σ (σ + η)).1 (avg h F (σ + η) (σ + 2 * η)).1
      filter_upwards [m1, m2, c1, c2, ae_restrict_mem (InverseAsm.measurableSet_openSquare _ _)]
        with y a1 a2 a3 a4 hy
      have a5 : (dif h F η σ).1 y =
          (2⁻¹ : ℝ) • ((avg h F σ (σ + η)).1 y - (avg h F (σ + η) (σ + 2 * η)).1 y) := by
        rw [Pi.smul_apply, a4, Pi.sub_apply] at a3
        exact a3
      rw [a5, ← a1, ← a2, timeMean_sub hη
        (integrableOn_density_time hu hy (ht2.trans_le hs.1) _), smul_eq_mul, hσ]
      rw [show σ + η - σ = η by ring, show σ + 2 * η - (σ + η) = η by ring,
        show t / 2 + σ + η = t / 2 + (σ + η) by ring,
        show t / 2 + σ + 2 * η = t / 2 + (σ + 2 * η) by ring]
    have e1 : ∫⁻ y in bigSquare r,
        ENNReal.ofReal ((timeMean η u s y - timeMean (2 * η) u s y) ^ 2) =
          ENNReal.ofReal (‖(dif h F η σ).1‖ ^ 2) := by
      rw [sq_norm_HU (ae_eq_refl _), ofReal_integral_eq_lintegral_ofReal
        (Lp.memLp _).integrable_sq (Eventually.of_forall fun y => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [← hy]
    rw [e1, show s - t / 2 = σ by rw [hσ]; ring]
    exact ENNReal.ofReal_le_ofReal (sq_norm_dif_le hr hr0 hr1 (by positivity) h F hD.relaxes
      hD.tests hl hl0 hl1 hη hσ0)
  -- the integral over the times
  obtain ⟨hJc, hJi⟩ := sliding (G := fun τ => ‖gradOrbit h F τ‖ ^ 2) (R := t / 4) (e := 2 * η)
    (T := t / 2) (fun τ => sq_nonneg _) (by positivity) (by positivity) (by linarith)
    (integrableOn_sq h F le_rfl _)
  have hJ0 : ∀ σ, 0 ≤ J σ := fun σ => integral_nonneg fun τ => sq_nonneg _
  have hB0 : ∀ σ, 0 ≤ B σ := fun σ => by
    have := hJ0 σ
    positivity
  have hBc : ContinuousOn (fun s => B (s - t / 2)) (Icc (t / 2) (3 * t / 4)) := by
    have : ContinuousOn B (Icc 0 (t / 4)) := continuousOn_const.mul
      ((continuousOn_const.mul (continuousOn_const.mul hJc)).add continuousOn_const)
    exact this.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine (setLIntegral_mono' measurableSet_Icc hone).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hBc.integrableOn_Icc
    (Eventually.of_forall fun s => hB0 _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hJii : IntervalIntegrable J volume 0 (t / 4) :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le (by positivity)])
  have e2 : ∫ s in Icc (t / 2) (3 * t / 4), B (s - t / 2) =
      L ^ 3 * ((8 * η / T + 3 * T / η) * (ν * ∫ σ in (0 : ℝ)..(t / 4), J σ) +
        t / 4 * (12 * T ^ 2 / η ^ 2 * ‖F‖ ^ 2)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right B, sub_self,
      show 3 * t / 4 - t / 2 = t / 4 by ring, hB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hJii.const_mul _).const_mul _) (by simp),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hen := energy_le h F ht2.le
  have hJν : ν * ∫ σ in (0 : ℝ)..(t / 4), J σ ≤ η * ‖F‖ ^ 2 := by
    calc ν * ∫ σ in (0 : ℝ)..(t / 4), J σ
        ≤ ν * (2 * η * ∫ τ in Ioc 0 (t / 2), ‖gradOrbit h F τ‖ ^ 2) := by gcongr
      _ = 2 * η * (ν * ∫ τ in Ioc 0 (t / 2), ‖gradOrbit h F τ‖ ^ 2) := by ring
      _ ≤ 2 * η * (‖F‖ ^ 2 / 2) := by gcongr
      _ = _ := by ring
  have hfin := choice_le ht hη (by linarith) (sq_nonneg ‖F‖) hT1 hT2
  rw [e2, hY, ← hL3]
  calc _ ≤ L ^ 3 * ((8 * η / T + 3 * T / η) * (η * ‖F‖ ^ 2) +
        t / 4 * (12 * T ^ 2 / η ^ 2 * ‖F‖ ^ 2)) := by gcongr
    _ ≤ L ^ 3 * (78 * t * (η / t) ^ (2 / 3 : ℝ) * ‖F‖ ^ 2) := by gcongr
    _ = _ := by ring

end PlanarASD
