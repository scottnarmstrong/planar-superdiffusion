module

public import PlanarASD.Defs.RandomTime
public import PlanarASD.Proofs.Density.RandomTime.KilledTime
import PlanarASD.Proofs.Density.RandomTime.CellStep
import PlanarASD.Proofs.Density.RandomTime.Times
import PlanarASD.Proofs.Density.Squares.Bound
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Resolvent.Properties
import PlanarASD.Proofs.PDE.Resolvent.Sobolev

/-! # The recursion in a large square

Tool for `DensityRecursion.Stmt`: the sum over the squares of side one and the energy identity
(12.25), proof of Lemma 12.8. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace PlanarASD.RandomTime

open InverseAsm Whole

theorem cellPower_pos {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) : 0 < cellPower γ := by
  have h : localGap γ ≤ (1 - γ) / 8 := by
    unfold localGap
    gcongr
    exact min_le_right _ _
  unfold cellPower
  linarith [hγ.2]

theorem localGap_pos {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) : 0 < localGap γ := by
  unfold localGap
  have := lt_min hγ.1 (sub_pos.2 hγ.2)
  positivity

/-- (12.25) and the sum over the squares, for real functions. -/
theorem exists_real_step : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (m : ℕ) (ν lam κ α : ℝ)
    (A : (Fin 2 → Fin (3 ^ m)) → ℝ) (ψ f u : Plane → ℝ), 0 < ν → 1 ≤ lam → κ ∈ Ioc (0 : ℝ) 1 →
    (∀ k, 1 ≤ A k) → 0 < 2 - 2 * α → Continuous ψ →
    MemLp f 2 (volume.restrict (openSquare z (3 ^ m))) →
    IsDirichletSolution ν (fun x => -ψ x) (openSquare z (3 ^ m)) lam (fun x => lam * f x) u →
    (∀ x, 0 ≤ u x) → ∫ x in openSquare z (3 ^ m), u x ≤ 1 →
    (∀ k (j : ℕ) (i : Fin 2 → Fin (3 ^ j)),
      cellSumK (subCentre (subCentre z (3 ^ m) (3 ^ m) k) 1 (3 ^ j) i) (1 / 3 ^ j) ν ψ ≤
        A k * ((3 : ℝ) ^ j) ^ α) →
    ∫ x in openSquare z (3 ^ m), u x ^ 2 ≤ C * κ * (∫ x in openSquare z (3 ^ m), f x ^ 2) +
      ∑ k, 9 * (A k ^ 2 * lam / κ) ^ (2 / (2 - 2 * α)) *
        ∫ x in openSquare (subCentre z (3 ^ m) (3 ^ m) k) 1, u x := by
  obtain ⟨C, hC, h⟩ := exists_square_bound
  refine ⟨2 * C, by positivity,
    fun z m ν lam κ α A ψ f u hν hlam hκ hA hα hψ hf hs hu0 hu1 hK => ?_⟩
  obtain ⟨p, hu, heq⟩ := hs
  set U := openSquare z (3 ^ m) with hU
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  have hside : (3 : ℝ) ^ m / 3 ^ m = 1 := div_self h3.ne'
  have hcell : ∀ k, cell z (3 ^ m) m k = openSquare (subCentre z (3 ^ m) (3 ^ m) k) 1 := fun k => by
    rw [cell, hside]
  have hsub : ∀ k, openSquare (subCentre z (3 ^ m) (3 ^ m) k) 1 ⊆ U := fun k => by
    rw [← hcell]
    exact cell_subset h3 k
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using (InverseAsm.volume_openSquare_ne_top z h3).lt_top⟩
  have hfL : MemLp (fun x => lam * f x) 2 (volume.restrict U) := hf.const_mul lam
  have huL := hu.memLp
  have hui : IntegrableOn u U := huL.integrable one_le_two
  have hlam0 : 0 < lam := by linarith
  -- the energy
  have he := Resolvent.solution_eqn hψ.neg hfL hu heq hu
  simp only [Resolvent.inner_flux_self, integral_const_mul] at he
  have i1 : IntegrableOn (fun x => ‖p x‖ ^ 2) U := hu.gradMemLp.integrable_norm_pow two_ne_zero
  have i2 : IntegrableOn (fun x => (lam * f x - lam * u x) ^ 2) U :=
    (hfL.sub (huL.const_mul lam)).integrable_sq
  have i3 : IntegrableOn (fun x => f x * u x) U := Resolvent.integrable_mul_of_memLp hf huL
  set a := ∫ x in U, f x ^ 2 with ha
  set b := ∫ x in U, f x * u x with hb
  set d := ∫ x in U, u x ^ 2 with hd
  set G := ν * ∫ x in U, ‖p x‖ ^ 2 with hG
  have hG0 : 0 ≤ G := mul_nonneg hν.le (integral_nonneg fun x => sq_nonneg _)
  have ha0 : 0 ≤ a := integral_nonneg fun x => sq_nonneg _
  have e1 : ∫ x in U, u x * u x = d := by simp only [hd, sq]
  have e2 : ∫ x in U, lam * f x * u x = lam * b := by
    rw [hb, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_assoc _ _ _)
  rw [e1, e2] at he
  have e3 : ∫ x in U, (lam * f x - lam * u x) ^ 2 = lam ^ 2 * (a - 2 * b + d) := by
    have e : ∀ x, (lam * f x - lam * u x) ^ 2 =
        lam ^ 2 * (f x ^ 2 - 2 * (f x * u x) + u x ^ 2) := fun x => by ring
    simp only [e]
    have i4 : IntegrableOn (fun x => f x ^ 2 - 2 * (f x * u x)) U :=
      hf.integrable_sq.sub (i3.const_mul 2)
    rw [integral_const_mul, integral_add i4 huL.integrable_sq,
      integral_sub hf.integrable_sq (i3.const_mul 2), integral_const_mul]
  have e4 : 0 ≤ a - 4 * b + 4 * d := by
    have e : a - 4 * b + 4 * d = ∫ x in U, (f x - 2 * u x) ^ 2 := by
      have e : ∀ x, (f x - 2 * u x) ^ 2 = f x ^ 2 - 4 * (f x * u x) + 4 * u x ^ 2 :=
        fun x => by ring
      simp only [e]
      have i4 : IntegrableOn (fun x => f x ^ 2 - 4 * (f x * u x)) U :=
        hf.integrable_sq.sub (i3.const_mul 4)
      rw [integral_add i4 (huL.integrable_sq.const_mul 4),
        integral_sub hf.integrable_sq (i3.const_mul 4), integral_const_mul, integral_const_mul]
    rw [e]
    exact integral_nonneg fun x => sq_nonneg _
  have hd0 : 0 ≤ d := integral_nonneg fun x => sq_nonneg _
  have hbd : d ≤ b := le_of_mul_le_mul_left (by linarith) hlam0
  -- the squares
  have hP := fun k => h z (subCentre z (3 ^ m) (3 ^ m) k) (3 ^ m) ν lam κ (A k) α ψ
    (fun x => lam * f x) u p hν hlam hκ (hA k) hα hψ hfL hu heq (hsub k)
    (Filter.Eventually.of_forall hu0)
    ((setIntegral_mono_set hui (Filter.Eventually.of_forall hu0)
      (hsub k).eventuallyLE).trans hu1) (hK k)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hP k
  have hcells : ∀ {g : Plane → ℝ}, IntegrableOn g U →
      ∑ k, ∫ x in openSquare (subCentre z (3 ^ m) (3 ^ m) k) 1, g x = ∫ x in U, g x := by
    intro g hg
    rw [hU, integral_cells h3 m hg]
    exact Finset.sum_congr rfl fun k _ => by rw [hcell]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hcells huL.integrable_sq, hcells i1, hcells i2, e3] at hsum
  refine hsum.trans (add_le_add ?_ le_rfl)
  have hκ0 := hκ.1
  have h5 : C * (κ / lam) * G ≤ C * κ * (a / 4) := by
    have h6 : G ≤ lam * (a / 4) := by nlinarith
    calc C * (κ / lam) * G ≤ C * (κ / lam) * (lam * (a / 4)) := by gcongr
      _ = _ := by field_simp
  have h7 : C * (κ / lam) ^ 2 * (lam ^ 2 * (a - 2 * b + d)) ≤ C * κ * a := by
    have e : C * (κ / lam) ^ 2 * (lam ^ 2 * (a - 2 * b + d)) = C * κ * (κ * (a - 2 * b + d)) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h8 : a - 2 * b + d ≤ a := by linarith
    calc κ * (a - 2 * b + d) ≤ κ * a := by gcongr
      _ ≤ a := mul_le_of_le_one_left ha0 hκ.2
  have h9 : 0 ≤ C * κ * a := by positivity
  change C * (κ / lam) * G + _ ≤ _
  linarith

/-- The recursion for the killed particle in a square of side `3^m`, proof of Lemma 12.8. -/
theorem exists_square_step : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ κ ∈ Ioc (0 : ℝ) 1,
    ∃ C : ℝ, 0 < C ∧ ∀ (ν lam : ℝ) (ψ : C(Plane, ℝ)) (P : Kernel Plane Path)
      (z x : Plane) (m : ℕ) (q : ℝ → Plane → ℝ) (θ : Measure ℝ≥0) [IsProbabilityMeasure θ],
      0 < ν → IsSublinear ψ → IsDiffusion ν ψ P → 1 ≤ lam → θ {0} = 0 →
      x ∈ openSquare z (3 ^ m) → IsKilledDensity ν ψ P (openSquare z (3 ^ m)) x q →
      ∫⁻ y, killedTime q θ y ^ 2 < ⊤ →
      ∫⁻ y, killedTime q ((expTime lam).conv θ) y ^ 2 ≤
        ENNReal.ofReal (C₁ * κ) * (∫⁻ y, killedTime q θ y ^ 2) +
        ∑ k, ENNReal.ofReal (C * lam ^ (2 / cellPower γ)) *
          (localBound ν 1 γ (localGap γ) (subCentre z (3 ^ m) (3 ^ m) k) ψ ^ (4 / cellPower γ) *
            ∫⁻ y in openSquare (subCentre z (3 ^ m) (3 ^ m) k) 1,
              killedTime q ((expTime lam).conv θ) y) := by
  obtain ⟨C₁, hC₁, h⟩ := exists_real_step
  refine ⟨C₁, hC₁, fun γ hγ κ hκ => ?_⟩
  have hθ := cellPower_pos hγ
  have hκ0 := hκ.1
  refine ⟨9 * κ⁻¹ ^ (2 / cellPower γ), by positivity,
    fun ν lam ψ P z x m q θ _ hν hψ hP hlam hθ0 hx hq hf2 => ?_⟩
  have := hP.isMarkovKernel
  have hlam0 : 0 < lam := by linarith
  have := isProbabilityMeasure_expTime hlam0
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  set Λ := openSquare z (3 ^ m) with hΛ
  have hΛo : IsOpen Λ := InverseAsm.isOpen_openSquare _ _
  obtain ⟨hle, hsol⟩ := KilledTimeResolvent.proof ν (3 ^ m) lam ψ P z x q θ hν hψ hP h3 hlam0 hx
    hq hθ0 hf2
  set f := killedTime q θ with hf
  set u := killedTime q ((expTime lam).conv θ) with hu
  change ∫⁻ y, u y ^ 2 ≤ ∫⁻ y, f y ^ 2 at hle
  change IsDirichletSolution ν (fun y => -ψ y) Λ lam (fun y => lam * (f y).toReal)
    (fun y => (u y).toReal) at hsol
  have hfm : Measurable f := measurable_killedTime hΛo hq hθ0
  have hum : Measurable u := measurable_killedTime hΛo hq (conv_zero_left expTime_zero)
  have huoff : ∀ y ∉ Λ, u y = 0 := fun y hy => killedTime_off hq hy
  have hfoff : ∀ y ∉ Λ, f y = 0 := fun y hy => killedTime_off hq hy
  have key : ∀ g : Plane → ℝ≥0∞, Measurable g → (∀ y ∉ Λ, g y = 0) → ∫⁻ y, g y ^ 2 < ⊤ →
      MemLp (fun y => (g y).toReal) 2 (volume.restrict Λ) ∧
      ∫⁻ y, g y ^ 2 = ENNReal.ofReal (∫ y in Λ, (g y).toReal ^ 2) ∧ ∀ᵐ y, g y ≠ ⊤ := by
    intro g hg hoff hg2
    have hgt : ∀ᵐ y, g y ≠ ⊤ := by
      filter_upwards [ae_lt_top (hg.pow_const 2) hg2.ne] with y hy h
      simp [h] at hy
    have e1 : ∫⁻ y, g y ^ 2 = ∫⁻ y in Λ, ENNReal.ofReal ((g y).toReal ^ 2) := by
      rw [← lintegral_indicator hΛo.measurableSet]
      refine lintegral_congr_ae ?_
      filter_upwards [hgt] with y hy
      by_cases hyΛ : y ∈ Λ
      · rw [indicator_of_mem hyΛ, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hy]
      · rw [indicator_of_notMem hyΛ, hoff y hyΛ]
        simp
    have hi : Integrable (fun y => (g y).toReal ^ 2) (volume.restrict Λ) := by
      refine (lintegral_ofReal_ne_top_iff_integrable
        (hg.ennreal_toReal.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => sq_nonneg _)).1 ?_
      rw [← e1]
      exact hg2.ne
    refine ⟨(memLp_two_iff_integrable_sq hg.ennreal_toReal.aestronglyMeasurable).2 hi, ?_, hgt⟩
    rw [e1, ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun y => sq_nonneg _)]
  obtain ⟨hfL, hfe, -⟩ := key f hfm hfoff hf2
  obtain ⟨huL, hue, hut⟩ := key u hum huoff (hle.trans_lt hf2)
  have hfin : IsFiniteMeasure (volume.restrict Λ) :=
    ⟨by simpa using (InverseAsm.volume_openSquare_ne_top z h3).lt_top⟩
  have hui : IntegrableOn (fun y => (u y).toReal) Λ := huL.integrable one_le_two
  -- the masses
  have hmass : ∀ S ⊆ Λ, ∫⁻ y in S, u y = ENNReal.ofReal (∫ y in S, (u y).toReal) := by
    intro S hS
    rw [ofReal_integral_eq_lintegral_ofReal (hui.mono_set hS)
      (Filter.Eventually.of_forall fun y => ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hut] with y hy
    rw [ENNReal.ofReal_toReal hy]
  have hone : ∫ y in Λ, (u y).toReal ≤ 1 := by
    have h1 : ∫⁻ y in Λ, u y ≤ 1 := by
      rw [hu, setLIntegral_killedTime hΛo hq (conv_zero_left expTime_zero) hΛo.measurableSet]
      calc _ ≤ ∫⁻ _, 1 ∂((expTime lam).conv θ) := lintegral_mono fun t =>
            (measure_mono (subset_univ _)).trans (hP.isMarkovFamily.univ_le_one t x)
        _ = 1 := by simp
    rw [hmass Λ subset_rfl] at h1
    exact ENNReal.ofReal_le_one.1 h1
  -- the constants
  set A : (Fin 2 → Fin (3 ^ m)) → ℝ≥0∞ := fun k =>
    localBound ν 1 γ (localGap γ) (subCentre z (3 ^ m) (3 ^ m) k) ψ with hA
  have hσ : 0 ≤ γ / 2 + localGap γ := by linarith [hγ.1, localGap_pos hγ]
  have hAt : ∀ k, A k ≠ ⊤ := fun k =>
    ((LocalBoundMeasurable.proof ν 1 γ (localGap γ) hν one_pos hσ).2 ψ _).2.2.ne
  have hA1 : ∀ k, 1 ≤ (A k).toReal := fun k => by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (hAt k) (le_max_left _ _)
  have hAK : ∀ k (j : ℕ) (i : Fin 2 → Fin (3 ^ j)),
      cellSumK (subCentre (subCentre z (3 ^ m) (3 ^ m) k) 1 (3 ^ j) i) (1 / 3 ^ j) ν ψ ≤
        (A k).toReal * ((3 : ℝ) ^ j) ^ (γ / 2 + localGap γ) := by
    intro k j i
    have h1 : ENNReal.ofReal (cellSumK (subCentre (subCentre z (3 ^ m) (3 ^ m) k) 1 (3 ^ j) i)
        (1 / 3 ^ j) ν ψ / (√1 * ((3 : ℝ) ^ j) ^ (γ / 2 + localGap γ))) ≤ A k :=
      (le_iSup₂ (f := fun (j : ℕ) (i : Fin 2 → Fin (3 ^ j)) => ENNReal.ofReal
        (cellSumK (subCentre (subCentre z (3 ^ m) (3 ^ m) k) 1 (3 ^ j) i) (1 / 3 ^ j) ν ψ /
          (√1 * ((3 : ℝ) ^ j) ^ (γ / 2 + localGap γ)))) j i).trans (le_max_right _ _)
    rw [ENNReal.ofReal_le_iff_le_toReal (hAt k), Real.sqrt_one, one_mul,
      div_le_iff₀ (by positivity)] at h1
    exact h1
  have e2 : 2 - 2 * (γ / 2 + localGap γ) = cellPower γ := by unfold cellPower; ring
  have hstep := h z m ν lam κ (γ / 2 + localGap γ) (fun k => (A k).toReal) ψ
    (fun y => (f y).toReal) (fun y => (u y).toReal) hν hlam hκ hA1 (by rw [e2]; exact hθ)
    ψ.continuous hfL hsol (fun y => ENNReal.toReal_nonneg) hone hAK
  rw [e2] at hstep
  rw [hue, hfe]
  refine (ENNReal.ofReal_le_ofReal hstep).trans ?_
  have hnn : ∀ k, 0 ≤ 9 * ((A k).toReal ^ 2 * lam / κ) ^ (2 / cellPower γ) *
      ∫ y in openSquare (subCentre z (3 ^ m) (3 ^ m) k) 1, (u y).toReal := fun k =>
    mul_nonneg (by positivity) (integral_nonneg fun y => ENNReal.toReal_nonneg)
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (integral_nonneg fun y => sq_nonneg _))
    (Finset.sum_nonneg fun k _ => hnn k), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have hsub : openSquare (subCentre z (3 ^ m) (3 ^ m) k) 1 ⊆ Λ := by
    have h1 := cell_subset h3 k (z := z)
    rwa [cell, div_self h3.ne'] at h1
  rw [hmass _ hsub, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (le_of_eq ?_) _
  change _ = _ * A k ^ (4 / cellPower γ)
  nth_rw 2 [← ENNReal.ofReal_toReal (hAt k)]
  have hAk : 0 ≤ (A k).toReal := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_rpow_of_nonneg hAk (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_two, ← Real.rpow_mul hAk]
  have e3 : 2 * (2 / cellPower γ) = 4 / cellPower γ := by ring
  rw [e3]
  ring

end PlanarASD.RandomTime
