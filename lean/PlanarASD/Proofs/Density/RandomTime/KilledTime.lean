module

public import PlanarASD.Statements.Density.RandomTime
public import PlanarASD.Proofs.Process.Whole.KilledLaw
import PlanarASD.Proofs.Density.RandomTime.Densities
import PlanarASD.Proofs.Density.RandomTime.Times
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Resolvent.Existence
import PlanarASD.Proofs.PDE.Resolvent.Properties
import PlanarASD.Proofs.PDE.Resolvent.Sobolev
import PlanarASD.Proofs.Process.ExitTimes
import PlanarASD.Proofs.Process.Whole.Functional
import PlanarASD.Proofs.Process.Whole.SquareResolvent
import PlanarASD.Proofs.Process.Whole.SquareProps

/-! # The killed particle at a random time

Proof of `KilledTimeResolvent.Stmt`, (12.24), proof of Lemma 12.8. The
density `u` at the time `e + τ` is compared with the solution for `-ψ` through the duality of the
resolvents: the resolvent for `ψ` is known from the generator, and the Markov property at the time
`τ` gives `∫_A u`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD

open RandomTime Whole

namespace RandomTime

variable {ν : ℝ} {ψ : Plane → ℝ} {P : Kernel Plane Path} {U : Set Plane} {x : Plane}
  {q : ℝ → Plane → ℝ} {θ : Measure ℝ≥0}

/-- The density of the killed particle at a random time, proof of Lemma 12.8. -/
@[expose] noncomputable def killedTime (q : ℝ → Plane → ℝ) (θ : Measure ℝ≥0) (y : Plane) : ℝ≥0∞ :=
  ∫⁻ t : ℝ≥0, ENNReal.ofReal (q t y) ∂θ

theorem killedTime_off (hq : IsKilledDensity ν ψ P U x q) {y : Plane} (hy : y ∉ U) :
    killedTime q θ y = 0 := by
  simp [killedTime, hq.eq_zero _ y hy]

theorem measurable_killedDensity (hU : IsOpen U) (hq : IsKilledDensity ν ψ P U x q) :
    Measurable fun a : ℝ≥0 × Plane => if 0 < a.1 then ENNReal.ofReal (q a.1 a.2) else 0 := by
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ U) := measurableSet_Ioi.prod hU.measurableSet
  have h1 : Measurable ((Ioi (0 : ℝ) ×ˢ U).indicator (Function.uncurry q)) := by
    classical
    rw [← piecewise_eq_indicator]
    exact hq.continuousOn.measurable_piecewise continuousOn_const hm
  have h2 : Measurable fun a : ℝ≥0 × Plane => ((a.1 : ℝ), a.2) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd
  convert (h1.comp h2).ennreal_ofReal using 1
  funext a
  by_cases h : 0 < a.1
  · rw [ite_eq_left h, Function.comp_apply]
    by_cases ha : a.2 ∈ U
    · rw [indicator_of_mem (show ((a.1 : ℝ), a.2) ∈ Ioi (0 : ℝ) ×ˢ U from
        ⟨NNReal.coe_pos.2 h, ha⟩)]
      rfl
    · rw [indicator_of_notMem fun h3 => ha h3.2, hq.eq_zero _ _ ha]
  · rw [ite_eq_right h, Function.comp_apply, indicator_of_notMem fun h3 =>
      h (NNReal.coe_pos.1 h3.1), ENNReal.ofReal_zero]

theorem killedTime_eq (hθ : θ {0} = 0) (q : ℝ → Plane → ℝ) (y : Plane) :
    killedTime q θ y = ∫⁻ t : ℝ≥0, (if 0 < t then ENNReal.ofReal (q t y) else 0) ∂θ := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos hθ] with t ht
  rw [ite_eq_left ht]

theorem measurable_killedTime [SFinite θ] (hU : IsOpen U) (hq : IsKilledDensity ν ψ P U x q)
    (hθ : θ {0} = 0) : Measurable (killedTime q θ) := by
  have h : killedTime q θ = fun y => ∫⁻ t : ℝ≥0,
      (if 0 < t then ENNReal.ofReal (q t y) else 0) ∂θ := funext fun y => killedTime_eq hθ q y
  rw [h]
  exact Measurable.lintegral_prod_left' (measurable_killedDensity hU hq)

/-- The law of the killed particle at a random time. -/
theorem lintegral_mul_killedTime [SFinite θ] (hU : IsOpen U) (hq : IsKilledDensity ν ψ P U x q)
    (hθ : θ {0} = 0) {G : Plane → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y * killedTime q θ y = ∫⁻ t : ℝ≥0, ∫⁻ y, G y ∂(killedLaw P U t x) ∂θ := by
  simp only [killedTime_eq hθ]
  have hm := measurable_killedDensity hU hq
  have h1 : ∀ y, G y * ∫⁻ t : ℝ≥0, (if 0 < t then ENNReal.ofReal (q t y) else 0) ∂θ =
      ∫⁻ t : ℝ≥0, G y * (if 0 < t then ENNReal.ofReal (q t y) else 0) ∂θ := fun y =>
    (lintegral_const_mul _ (hm.comp ((measurable_id (α := ℝ≥0)).prodMk
      (measurable_const (a := y))))).symm
  simp only [h1]
  have hm2 : Measurable fun a : Plane × ℝ≥0 =>
      G a.1 * (if 0 < a.2 then ENNReal.ofReal (q a.2 a.1) else 0) :=
    (hG.comp measurable_fst).mul (hm.comp (measurable_snd.prodMk measurable_fst))
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos hθ] with t ht
  simp only [ite_eq_left ht]
  have hmt : Measurable fun y => ENNReal.ofReal (q t y) := by
    have : Measurable fun y => (if 0 < t then ENNReal.ofReal (q t y) else 0) :=
      hm.comp (measurable_const.prodMk measurable_id)
    simpa only [ite_eq_left ht] using this
  rw [killedLaw, hq.law t ht, lintegral_withDensity_eq_lintegral_mul _ hmt hG]
  exact lintegral_congr fun y => mul_comm _ _

theorem setLIntegral_killedTime [SFinite θ] (hU : IsOpen U) (hq : IsKilledDensity ν ψ P U x q)
    (hθ : θ {0} = 0) {A : Set Plane} (hA : MeasurableSet A) :
    ∫⁻ y in A, killedTime q θ y = ∫⁻ t : ℝ≥0, killedLaw P U t x A ∂θ := by
  have h := lintegral_mul_killedTime hU hq hθ (measurable_one.indicator hA)
  simp only [lintegral_indicator_one hA] at h
  rw [← h, ← lintegral_indicator hA]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ A <;> simp [hy]

theorem _root_.PlanarASD.IsDiffusion.isMarkovFamily (h : IsDiffusion ν ψ P) : IsMarkovFamily P :=
  ⟨h.isMarkovKernel, h.start, h.markov⟩

/-- `𝐏^y[X_t ∈ A, t < τ_U]` is measurable in `(t, y)`. -/
theorem measurable_killedLaw [IsMarkovKernel P] (hU : IsOpen U) {A : Set Plane}
    (hA : MeasurableSet A) : Measurable fun a : ℝ≥0 × Plane => killedLaw P U a.1 a.2 A := by
  have hS : MeasurableSet {r : (ℝ≥0 × Plane) × Path |
      r.2 ∈ (fun ω : Path => ω r.1.1) ⁻¹' A ∩ stays U r.1.1} := by
    refine MeasurableSet.inter ?_ ?_
    · exact (measurable_eval_time.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hA
    · have h1 := (measurableSet_stays_time hU).preimage
        (((measurable_coe_nnreal_real.comp measurable_fst).comp measurable_fst).prodMk
          measurable_snd : Measurable fun r : (ℝ≥0 × Plane) × Path => ((r.1.1 : ℝ), r.2))
      have h2 : {r : (ℝ≥0 × Plane) × Path | r.2 ∈ stays U r.1.1} =
          (fun r : (ℝ≥0 × Plane) × Path => ((r.1.1 : ℝ), r.2)) ⁻¹'
            {q : ℝ × Path | q.2 ∈ stays U q.1.toNNReal} := by
        ext r
        simp only [mem_preimage, mem_ofPred_eq, Real.toNNReal_coe]
      have h3 : MeasurableSet {r : (ℝ≥0 × Plane) × Path | r.2 ∈ stays U r.1.1} := by
        rw [h2]
        exact h1
      exact h3
  simp only [killedLaw_apply _ _ hA]
  exact Kernel.measurable_kernel_prodMk_left (κ := P.comap Prod.snd measurable_snd) hS

/-- The Markov property at the time `τ`, proof of Lemma 12.8. -/
theorem lintegral_resolvent_killedTime [SFinite θ] (hP : IsDiffusion ν ψ P) (hU : IsOpen U)
    (hq : IsKilledDensity ν ψ P U x q) (hθ : θ {0} = 0) {lam : ℝ} (hlam : 0 < lam) {A : Set Plane}
    (hA : MeasurableSet A) :
    ∫⁻ y, (∫⁻ t, killedLaw P U t y A ∂(expTime lam)) * killedTime q θ y =
      ∫⁻ y in A, killedTime q ((expTime lam).conv θ) y := by
  have := hP.isMarkovKernel
  have := isProbabilityMeasure_expTime hlam
  have hm := measurable_killedLaw (P := P) hU hA
  rw [setLIntegral_killedTime hU hq (conv_zero_left expTime_zero) hA,
    lintegral_mul_killedTime hU hq hθ (Measurable.lintegral_prod_left' hm),
    lintegral_conv (F := fun t => killedLaw P U t x A)
      (hm.comp (measurable_id.prodMk measurable_const))]
  have hm2 : Measurable fun a : ℝ≥0 × ℝ≥0 => killedLaw P U (a.1 + a.2) x A :=
    hm.comp (measurable_add.prodMk measurable_const)
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun s => ?_
  have : IsFiniteMeasure (killedLaw P U s x) :=
    ⟨by rw [killedLaw_univ]; exact measure_lt_top _ _⟩
  rw [lintegral_lintegral_swap (f := fun (y : Plane) (t : ℝ≥0) => killedLaw P U t y A)
    (hm.comp measurable_swap).aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [add_comm t s]
  exact (hP.isMarkovFamily.killedLaw_add hU s t x hA).symm

/-- The resolvent as an integral over an exponential time. -/
theorem ofReal_killedResolvent [IsMarkovKernel P] (hU : IsOpen U) {lam : ℝ} (hlam : 0 < lam)
    {A : Set Plane} (hA : MeasurableSet A) (y : Plane) :
    ENNReal.ofReal (lam * killedResolvent P U lam (A.indicator fun _ => 1) y) =
      ∫⁻ t, killedLaw P U t y A ∂(expTime lam) := by
  have hm := measurable_killedLaw (P := P) hU hA
  have hmy : Measurable fun t : ℝ≥0 => killedLaw P U t y A :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hle : ∀ t, killedLaw P U t y A ≤ 1 := fun t =>
    (measure_mono (subset_univ A)).trans (by rw [killedLaw_univ]; exact prob_le_one)
  have he : ∀ t : ℝ≥0, killedExpect P U t (A.indicator fun _ => 1) y =
      (killedLaw P U t y A).toReal := fun t => by
    rw [← integral_killedLaw t y (measurable_const.indicator hA),
      IsSquareKernel.integral_indicator_one _ hA]
  have hi : Integrable (fun t : ℝ => Real.exp (-lam * t) * (killedLaw P U t.toNNReal y A).toReal)
      (volume.restrict (Ioi 0)) := by
    have h1 := integrable_exp hlam 1
    simp only [mul_one] at h1
    refine h1.mul_bdd (c := 1)
      (hmy.comp measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle _)
  rw [lintegral_expTime lam hmy, killedResolvent]
  simp only [he]
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul lam)
    (Filter.Eventually.of_forall fun t => by positivity)]
  refine lintegral_congr fun t => ?_
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hle _)), neg_mul]

end RandomTime

theorem KilledTimeResolvent.proof : KilledTimeResolvent.Stmt := by
  intro ν l lam ψ P z x q θ _ hν hψ hP hl hlam hx hq hθ f u hf2
  have := hP.isMarkovKernel
  have := isProbabilityMeasure_expTime hlam
  set U := openSquare z l with hUdef
  have hU : IsOpen U := Resolvent.isOpen_openSquare z l
  have hψc : Continuous ψ := hψ.choose_spec.choose_spec.2.2.1
  have hfm : Measurable f := measurable_killedTime hU hq hθ
  have hum : Measurable u := measurable_killedTime hU hq (conv_zero_left expTime_zero)
  have hoff : ∀ {g : Plane → ℝ≥0∞}, (∀ y ∉ U, g y = 0) → ∫⁻ y, g y = ∫⁻ y in U, g y := by
    intro g hg
    rw [← lintegral_indicator hU.measurableSet]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hg y hy]
  have hfoff : ∀ y ∉ U, f y = 0 := fun y hy => killedTime_off hq hy
  have huoff : ∀ y ∉ U, u y = 0 := fun y hy => killedTime_off hq hy
  -- the source
  have hftop : ∀ᵐ y, f y ≠ ⊤ := by
    filter_upwards [ae_lt_top (hfm.pow_const 2) hf2.ne] with y hy h
    simp [h] at hy
  have hsq : ∀ᵐ y, ENNReal.ofReal ((f y).toReal ^ 2) = f y ^ 2 := by
    filter_upwards [hftop] with y hy
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy]
  have hfi : Integrable (fun y => (f y).toReal ^ 2) (volume.restrict U) := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (hfm.ennreal_toReal.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => sq_nonneg _)).1 ?_
    rw [lintegral_congr_ae (ae_restrict_of_ae hsq)]
    exact ne_top_of_le_ne_top hf2.ne (setLIntegral_le_lintegral _ _)
  have hfL : MemLp (fun y => (f y).toReal) 2 (volume.restrict U) :=
    (memLp_two_iff_integrable_sq hfm.ennreal_toReal.aestronglyMeasurable).2 hfi
  have hFL : MemLp (fun y => lam * (f y).toReal) 2 (volume.restrict U) := hfL.const_mul lam
  -- the solution
  obtain ⟨W, hW⟩ := ResolventExists.proof ν lam l (fun y => -ψ y) (fun y => lam * (f y).toReal) z
    hν hψc.neg hlam.le hl hFL
  obtain ⟨r, hr, heq⟩ := id hW
  have hWe : ∀ w s, IsH10 U w s → lam * (∫ y in U, W y * w y) +
      ∫ y in U, ⟪flux ν (fun y => -ψ y) r y, s y⟫ = ∫ y in U, lam * (f y).toReal * w y :=
    fun w s hw => Resolvent.solution_eqn hψc.neg hFL hr heq hw
  have hW0 : 0 ≤ᵐ[volume.restrict U] W :=
    Resolvent.nonneg_of_eqn (Resolvent.volume_openSquare_ne_top z l) hν hlam.le hr
      (Filter.Eventually.of_forall fun y => by positivity) hWe
  -- it is `u`
  have hset : ∀ A, MeasurableSet A →
      ∫⁻ y in A, ENNReal.ofReal (W y) ∂(volume.restrict U) =
          ∫⁻ y in A, u y ∂(volume.restrict U) := by
    intro A hA
    set g : Plane → ℝ := A.indicator fun _ => 1 with hg
    have hgm : Measurable g := measurable_const.indicator hA
    have hgb : ∀ y, |g y| ≤ 1 := fun y => by by_cases hy : y ∈ A <;> simp [hg, hy]
    have hfin : IsFiniteMeasure (volume.restrict U) :=
      ⟨by simpa using (Resolvent.volume_openSquare_ne_top z l).lt_top⟩
    have hgL : MemLp g 2 (volume.restrict U) :=
      MemLp.of_bound hgm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hgb)
    obtain ⟨-, hZ⟩ := hP.generator z l hl lam hlam g hgm ⟨1, hgb⟩
    have hdual := ResolventDuality.proof ν lam l ψ g (fun y => lam * (f y).toReal) _ W z hν hψc
      hgL hFL hZ hW
    have hZL : MemLp (killedResolvent P U lam g) 2 (volume.restrict U) := by
      obtain ⟨_, h, -⟩ := hZ
      exact h.memLp
    have hZ0 : ∀ y, 0 ≤ killedResolvent P U lam g y := fun y => by
      refine setIntegral_nonneg measurableSet_Ioi fun t _ => ?_
      refine mul_nonneg (Real.exp_pos _).le (integral_nonneg fun ω => ?_)
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    have e1 : ∫⁻ y in A, ENNReal.ofReal (W y) ∂(volume.restrict U) =
        ENNReal.ofReal (∫ y in U, g y * W y) := by
      rw [ofReal_integral_eq_lintegral_ofReal (Resolvent.integrable_mul_of_memLp hgL hr.memLp),
        ← lintegral_indicator hA]
      · refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ A <;> simp [hg, hy]
      · filter_upwards [hW0] with y hy
        exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) hy
    have e2 : ENNReal.ofReal (∫ y in U, lam * (f y).toReal * killedResolvent P U lam g y) =
        ∫⁻ y, (∫⁻ t, killedLaw P U t y A ∂(expTime lam)) * f y := by
      rw [ofReal_integral_eq_lintegral_ofReal (Resolvent.integrable_mul_of_memLp hFL hZL)
        (Filter.Eventually.of_forall fun y =>
          mul_nonneg (mul_nonneg hlam.le ENNReal.toReal_nonneg) (hZ0 y)),
        hoff (g := fun y => (∫⁻ t, killedLaw P U t y A ∂(expTime lam)) * f y)
          fun y hy => by rw [hfoff y hy, mul_zero]]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hftop] with y hy
      rw [← ofReal_killedResolvent hU hlam hA y, mul_right_comm,
        ENNReal.ofReal_mul (mul_nonneg hlam.le (hZ0 y)), ENNReal.ofReal_toReal hy]
    rw [e1, ← hdual, e2]
    change ∫⁻ y, (∫⁻ t, killedLaw P U t y A ∂(expTime lam)) * killedTime q θ y = _
    rw [lintegral_resolvent_killedTime hP hU hq hθ hlam hA, Measure.restrict_restrict hA]
    change ∫⁻ y in A, u y = _
    rw [← lintegral_indicator hA, hoff (g := A.indicator u)
      (fun y hy => by by_cases h : y ∈ A <;> simp [h, huoff y hy]), lintegral_indicator hA,
      Measure.restrict_restrict hA]
  have hWu : (fun y => ENNReal.ofReal (W y)) =ᵐ[volume.restrict U] u := by
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by simpa using (Resolvent.volume_openSquare_ne_top z l).lt_top⟩
    exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      hr.memLp.aestronglyMeasurable.aemeasurable.ennreal_ofReal hum.aemeasurable
      fun A hA _ => hset A hA
  constructor
  · -- the energy
    have h1 := hWe W r hr
    simp only [Resolvent.inner_flux_self, integral_const_mul] at h1
    have i1 := hr.memLp.integrable_sq
    have i2 := Resolvent.integrable_mul_of_memLp hfL hr.memLp
    have h2 : ∫ y in U, (f y).toReal * W y ≤
        ∫ y in U, (2⁻¹ * (f y).toReal ^ 2 + 2⁻¹ * W y ^ 2) :=
      integral_mono i2 ((hfi.const_mul _).add (i1.const_mul _)) fun y => by
        nlinarith [sq_nonneg ((f y).toReal - W y)]
    rw [integral_add (hfi.const_mul _) (i1.const_mul _), integral_const_mul,
      integral_const_mul] at h2
    have h3 : 0 ≤ ∫ y in U, ‖r y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
    have e1 : ∫ y in U, W y * W y = ∫ y in U, W y ^ 2 := by simp only [sq]
    have e2 : ∫ y in U, lam * (f y).toReal * W y = lam * ∫ y in U, (f y).toReal * W y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_assoc _ _ _)
    rw [e1, e2] at h1
    have h4 : ∫ y in U, W y ^ 2 ≤ ∫ y in U, (f y).toReal ^ 2 := by
      have h5 : lam * (∫ y in U, W y ^ 2) ≤ lam * ∫ y in U, (f y).toReal * W y := by
        nlinarith [mul_nonneg hν.le h3]
      have h6 := le_of_mul_le_mul_left h5 hlam
      linarith
    have h7 : ∫⁻ y, u y ^ 2 = ENNReal.ofReal (∫ y in U, W y ^ 2) := by
      rw [hoff (g := fun y => u y ^ 2) fun y hy => by simp [huoff y hy],
        ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall fun y => sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hWu, hW0] with y h8 h9
      rw [← h8, ENNReal.ofReal_pow h9]
    have h8 : ∫⁻ y, f y ^ 2 = ENNReal.ofReal (∫ y in U, (f y).toReal ^ 2) := by
      rw [hoff (g := fun y => f y ^ 2) fun y hy => by simp [hfoff y hy],
        ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall fun y => sq_nonneg _)]
      exact lintegral_congr_ae (ae_restrict_of_ae (hsq.mono fun y hy => hy.symm))
    rw [h7, h8]
    exact ENNReal.ofReal_le_ofReal h4
  · refine solution_congr hW (Filter.EventuallyEq.refl _ _) ?_
    filter_upwards [hWu, hW0] with y h1 h2
    rw [← h1, ENNReal.toReal_ofReal h2]

end PlanarASD
