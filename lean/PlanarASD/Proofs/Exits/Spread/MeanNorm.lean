module

public import PlanarASD.Statements.Exits.Density
public import PlanarASD.Statements.Exits.Spreading
import PlanarASD.Proofs.Closing.Close5
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.StreamTools
import PlanarASD.Proofs.Exits.Spread.Rebase
import PlanarASD.Proofs.Exits.UnitsTools
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Process.ExitTimes

/-! # The mean norm of the density on the whole plane

Proof of `MeanNorm.Stmt`, (13.37), §13.6, from Proposition 13.7
and (13.34) with `N = 2`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Spread

/-- §13.6 for one stream: the norm on the plane, the norm of the density of the killed
particle, and the exit probability. -/
theorem lintegral_sq_le {ν r A : ℝ} {f : Plane → ℝ} {L : Kernel Plane Path} [IsMarkovKernel L]
    {p : ℝ → Plane → Plane → ℝ} {u : ℝ → Plane → ℝ} (hp : IsTransitionDensity L p)
    (hu : IsKilledDensity ν f L (bigSquare r) 0 u) {s : ℝ} (hs : 0 < s)
    (hup : ∀ y, u s y ≤ p s 0 y) (hA : ∀ y, p s 0 y ≤ A) :
    ∫⁻ y, ENNReal.ofReal (p s 0 y) ^ 2 ≤
      eLpNorm (u s) 2 (volume.restrict (bigSquare r)) ^ 2 +
        ENNReal.ofReal (2 * A) * L 0 (stays (bigSquare r) s.toNNReal)ᶜ := by
  have hU : MeasurableSet (bigSquare r) := InverseAsm.measurableSet_openSquare _ _
  have hs' : 0 < s.toNNReal := Real.toNNReal_pos.2 hs
  have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
  have hst : MeasurableSet (stays (bigSquare r) s.toNNReal) :=
    measurableSet_stays (InverseAsm.isOpen_openSquare _ _) _
  have hu0 := hu.nonneg s hs
  have hA0 : 0 ≤ A := (hp.nonneg s hs 0 0).trans (hA 0)
  have hpm : Measurable (p s 0) :=
    (hp.continuousOn.comp_continuous (f := fun y : Plane => (s, (0 : Plane), y)) (by fun_prop)
      fun _ => ⟨hs, mem_univ _⟩).measurable
  have hum : Measurable (u s) := by
    have hc : ContinuousOn (u s) (bigSquare r) :=
      hu.continuousOn.comp (f := fun v => (s, v)) (by fun_prop) fun v hv => ⟨hs, hv⟩
    classical
    have e : u s = (bigSquare r).piecewise (u s) fun _ => 0 := by
      funext y
      by_cases hy : y ∈ bigSquare r
      · rw [piecewise_eq_of_mem _ _ _ hy]
      · rw [piecewise_eq_of_notMem _ _ _ hy, hu.eq_zero s y hy]
    rw [e]
    exact hc.measurable_piecewise continuousOn_const hU
  -- the masses
  have m1 : ∫⁻ y, ENNReal.ofReal (p s 0 y) = 1 := by
    have h := congrArg (fun m : Measure Plane => m univ) (hp.law _ hs' 0)
    simp only [hsc] at h
    rw [Measure.map_apply (measurable_eval_path _) MeasurableSet.univ, preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have m2 : ∫⁻ y, ENNReal.ofReal (u s y) = L 0 (stays (bigSquare r) s.toNNReal) := by
    have h := congrArg (fun m : Measure Plane => m univ) (hu.law _ hs')
    simp only [hsc] at h
    rw [Measure.map_apply (measurable_eval_path _) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have m3 : ∫⁻ y, ENNReal.ofReal (p s 0 y - u s y) =
      L 0 (stays (bigSquare r) s.toNNReal)ᶜ := by
    have h1 : (∫⁻ y, ENNReal.ofReal (p s 0 y - u s y)) +
        L 0 (stays (bigSquare r) s.toNNReal) = 1 := by
      rw [← m2, ← lintegral_add_right _ hum.ennreal_ofReal, ← m1]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_add (sub_nonneg.2 (hup y)) (hu0 y), sub_add_cancel]
    have h2 : L 0 (stays (bigSquare r) s.toNNReal)ᶜ + L 0 (stays (bigSquare r) s.toNNReal) = 1 := by
      rw [add_comm, measure_add_measure_compl hst, measure_univ]
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 (h1.trans h2.symm)
  have m4 : ∫⁻ y, ENNReal.ofReal (u s y) ^ 2 =
      eLpNorm (u s) 2 (volume.restrict (bigSquare r)) ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hum.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ),
      ENNReal.rpow_one]
    rw [← lintegral_indicator hU]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ bigSquare r
    · rw [indicator_of_mem hy, Real.enorm_of_nonneg (hu0 y), ENNReal.rpow_two]
    · rw [indicator_of_notMem hy, hu.eq_zero s y hy]; simp
  rw [← m3, ← m4, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (hum.ennreal_ofReal.pow_const 2)]
  refine lintegral_mono fun y => ?_
  have a1 := hu0 y
  have a2 := hup y
  have a3 := hA y
  rw [← ENNReal.ofReal_pow (a1.trans a2), ← ENNReal.ofReal_pow a1,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (sub_nonneg.2 a2))]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : p s 0 y + u s y ≤ 2 * A) (sub_nonneg.2 a2)]

/-- On the exceptional event, §13.6: the sup bound and the total mass. -/
theorem lintegral_sq_le_sup {A : ℝ} {p : Plane → ℝ} (h1 : ∫⁻ y, ENNReal.ofReal (p y) = 1)
    (hA : ∀ y, p y ≤ A) : ∫⁻ y, ENNReal.ofReal (p y) ^ 2 ≤ ENNReal.ofReal A := by
  calc ∫⁻ y, ENNReal.ofReal (p y) ^ 2 ≤ ∫⁻ y, ENNReal.ofReal A * ENNReal.ofReal (p y) := by
        refine lintegral_mono fun y => ?_
        rw [pow_two]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hA y)) _
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one]

end PlanarASD.Spread

namespace PlanarASD

open Spread

/-- **(13.37)**, §13.6: the mean of the integral of the square of the density over the plane. -/
theorem MeanNorm.proof_of (hE : DensityEveryTime.Stmt) (hfar : FarExit.Stmt) : MeanNorm.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα hF ν c₀ C₀ δ hν hc₀ hC₀ hδ hδ1
  obtain ⟨C, r₁, hC, hr₁, h1⟩ := hE φ μ hφ hμ γ hγ α hα hF (max 1 C₀) δ (le_max_left _ _) hδ hδ1
  obtain ⟨C₂, hC₂, h2⟩ := hfar φ μ hφ hμ γ hγ α hα hF ν C₀ 2 hν hC₀ two_pos
  obtain ⟨D, hD, h3⟩ := DiffusionDensity.proof
  have hz0 : 0 < walkExponent γ α := by
    rw [walkExponent]; linarith [hγ.2, le_max_right (excess γ α) 0]
  have hF0 : 0 ≤ max (excess γ α) 0 := le_max_right _ _
  set rs := physicalScale γ ν with hrs
  have hrs0 : 0 < rs := physicalScale_pos γ ν
  set z := walkExponent γ α
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((tendsto_unitScale γ ν).eventually_le_const (by positivity : 0 < min r₁ 1))
  refine ⟨(C * c₀⁻¹ ^ (1 / z)) ^ 2 + 2 * (D / c₀) * (C₂ / rs) + D / c₀, n₀, by positivity,
    fun Ω _ P _ ψ hψ n hn Q p hQp s hs1 hs2 => ?_⟩
  set r := unitScale γ ν n with hr
  have hr0 : 0 < r := unitScale_pos γ ν n
  have hrr : r ≤ r₁ := (hn₀ n hn).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (hn₀ n hn).trans (min_le_right _ _)
  set H := unitTime γ α r with hH
  have hH1 : 1 ≤ H := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
  have hH0 : 0 < H := by linarith
  have hs0 : 0 < s := (by positivity : 0 < c₀ * H).trans_le hs1
  have hνn := unitVisc_pos γ hν n
  have hband := unitVisc_mem_band hγ.1 hν n
  have hstr : IsStream φ μ γ P fun ω => rebase γ 0 ((3 : ℝ) ^ n) (ψ ω) := by
    simpa only [zpow_natCast] using (StreamRebase.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 0 (n : ℤ)
  have hsub := StreamSublinear.proof φ μ hφ hμ γ hγ Ω P _ hstr
  obtain ⟨B, hBm, hB, hgood⟩ := h1 Ω P _ hstr r (unitScale_triadic hν n) hrr _ hband
  obtain ⟨hEm, hEb⟩ := h2 Ω P ψ hψ n Q (hQp.mono fun ω h => h.1)
  -- the sup of the density
  set A := D / (unitVisc γ ν n * s) with hA
  have hA0 : 0 < A := by positivity
  have hAr : A * r ≤ D / c₀ := by
    have h4 : c₀ * r ≤ unitVisc γ ν n * s := by
      have h5 : r ≤ unitVisc γ ν n := by
        refine le_trans ?_ hband.1
        simpa using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hγ.2.le
      have h6 : c₀ ≤ s := (le_mul_of_one_le_right hc₀.le hH1).trans hs1
      rw [mul_comm]
      gcongr
    rw [hA, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hc₀]
    calc D * r * c₀ = D * (c₀ * r) := by ring
      _ ≤ _ := by gcongr
  set a := C * r ^ (-(5 * δ)) * (H / s) ^ (1 / z) with ha
  have ha0 : 0 ≤ a := by positivity
  set E : Ω → ℝ≥0∞ := fun ω => Q ω 0 (stays (bigSquare r) (C₀ * H).toNNReal)ᶜ with hEdef
  -- one stream
  have key : ∀ᵐ ω ∂P, ∫⁻ v, ENNReal.ofReal (p ω s 0 v) ^ 2 ≤ ENNReal.ofReal (a ^ 2) +
      ENNReal.ofReal (2 * A) * E ω + B.indicator (fun _ => ENNReal.ofReal A) ω := by
    filter_upwards [hQp, hsub] with ω h4 hω
    obtain ⟨hL, hp⟩ := h4
    have := hL.isMarkovKernel
    obtain ⟨p', hp', hb⟩ := h3 _ _ _ hνn hω hL
    have hpp : ∀ y, p ω s 0 y = p' s 0 y := RandomTime.density_unique hp hp' hs0 0
    obtain ⟨b1, b2, -⟩ := hb s hs0
    have hsup : ∀ y, p ω s 0 y ≤ A := fun y => (hpp y).trans_le (b1 0 y)
    by_cases hωB : ω ∈ B
    · rw [indicator_of_mem hωB]
      refine (lintegral_sq_le_sup ?_ hsup).trans le_add_self
      simp only [hpp]
      exact b2 0
    · have h0 : (0 : Plane) ∈ bigSquare r := by
        intro i
        simp only [sub_self, abs_zero]
        positivity
      obtain ⟨u, hu, hup⟩ := KilledDensity.proof _ (2 * (r ^ 2)⁻¹) _ _ _ 0 0 hνn hω hL hp
        (by positivity) h0
      refine (lintegral_sq_le hp hu hs0 (hup s hs0) hsup).trans ?_
      rw [indicator_of_notMem hωB, add_zero]
      refine add_le_add ?_ (mul_le_mul_right (measure_mono ?_) _)
      · rw [ENNReal.ofReal_pow ha0]
        refine pow_le_pow_left' (hgood ω hωB _ hL 0 h0 u hu s hs0 (hs2.trans ?_)) 2
        gcongr
        exact le_max_right _ _
      · refine compl_subset_compl.2 fun X hX t ht => hX t (ht.trans ?_)
        exact Real.toNNReal_le_toNNReal hs2
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator hBm), lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator_const hBm]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_right hEb _)) (mul_le_mul_right hB _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the three terms
  have hR : 1 ≤ r ^ (-(10 * δ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
  have t1 : a ^ 2 ≤ (C * c₀⁻¹ ^ (1 / z)) ^ 2 * r ^ (-(10 * δ)) := by
    have h4 : H / s ≤ c₀⁻¹ := by
      rw [div_le_iff₀ hs0, inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
      exact hs1
    have h5 : r ^ (-(10 * δ)) = (r ^ (-(5 * δ))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; push_cast; ring
    rw [h5, ← mul_pow, ha]
    refine pow_le_pow_left₀ ha0 ?_ 2
    calc C * r ^ (-(5 * δ)) * (H / s) ^ (1 / z) ≤ C * r ^ (-(5 * δ)) * c₀⁻¹ ^ (1 / z) := by gcongr
      _ = _ := by ring
  have t2 : 2 * A * (C₂ * (3 : ℝ) ^ (-((n : ℝ) * 2 / 2))) ≤ 2 * (D / c₀) * (C₂ / rs) := by
    have h4 : (3 : ℝ) ^ (-((n : ℝ) * 2 / 2)) = r / rs := by
      rw [show -((n : ℝ) * 2 / 2) = -(n : ℝ) by ring, Real.rpow_neg (by norm_num),
        Real.rpow_natCast, hr, unitScale, ← hrs]
      field_simp
    rw [h4]
    calc 2 * A * (C₂ * (r / rs)) = 2 * (A * r) * (C₂ / rs) := by ring
      _ ≤ _ := by gcongr
  have t3 : A * r ^ 2 ≤ D / c₀ := by
    calc A * r ^ 2 = A * r * r := by ring
      _ ≤ D / c₀ * 1 := by gcongr
      _ = _ := mul_one _
  have t4 : 0 ≤ 2 * (D / c₀) * (C₂ / rs) + D / c₀ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hR t4]

end PlanarASD
