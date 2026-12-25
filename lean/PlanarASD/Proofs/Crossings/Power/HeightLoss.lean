module

public import PlanarASD.Statements.Crossings.Power
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.Power.Cutoff
import PlanarASD.Proofs.Crossings.Power.Decay
import PlanarASD.Proofs.Crossings.Power.Steps
import PlanarASD.Proofs.Field.Shells.SobolevTools
import PlanarASD.Proofs.Gauss.Tools.Height

/-! # The loss of a crossing if the heights are changed

Proof of `HeightLoss.Stmt`, (6.25) and (6.26), proof of Proposition 6.1 (step `u.heights`). -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

namespace Power

/-- A set of real numbers with mutual distances of at most `d` has a small probability under the
normal law. -/
private theorem gaussian_le_of_dist {A : Set ℝ} {d : ℝ} (h : ∀ s ∈ A, ∀ t ∈ A, s - t ≤ d) :
    gaussianReal 0 1 A ≤ ENNReal.ofReal (2 * d) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · simp
  refine (Tools.gaussianReal_le_volume A).trans ((measure_mono fun s hs => ?_).trans
    (le_of_eq (Real.volume_Icc (a := t - d) (b := t + d)) |>.trans (le_of_eq (by ring_nf))))
  exact ⟨by linarith [h t ht s hs], by linarith [h s hs t ht]⟩

/-- (6.26), proof of Proposition 6.1, for the law `ν` of `ψ'` and one independent coordinate. -/
private theorem one_step {χ : C(Plane, ℝ)} (h0 : ∀ x, 0 ≤ χ x) (h2 : ∀ x, ‖x‖ ≤ 1 / 2 → χ x = 0)
    (h3 : ∀ x, 4 ≤ ‖x‖ → χ x = 0) {ν : Measure C(Plane, ℝ)} [IsProbabilityMeasure ν] {s : ℝ}
    (hs : 0 < s) {g n : ℕ} (hg : 1 ≤ g) (j : ℕ) {h : ℝ} (σ : ℤˣ)
    {ρ : Measure C(Plane, ℝ)} (hρ : ρ = (ν.prod (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)).map
      fun q => q.1 + (s * q.2 0) • cut χ j) :
    ρ (remainingCross g n j h ∩ (sideCross n σ (heightFn χ h j) \
      sideCross n σ (heightFn χ h (j + 1)))) ≤
        ENNReal.ofReal (4 * h / s) * ρ (remainingCross g n j h) := by
  have hT : Measurable fun q : C(Plane, ℝ) × (Fin 1 → ℝ) => q.1 + (s * q.2 0) • cut χ j := by
    refine Continuous.measurable ?_
    fun_prop
  have hB := measurableSet_remainingCross g n j h
  have hS := (measurableSet_sideCross (n := n) (σ := σ) (heightFn χ h j)).diff
    (measurableSet_sideCross (n := n) (σ := σ) (heightFn χ h (j + 1)))
  have hinv : ∀ (f : C(Plane, ℝ)) (t : ℝ), f + t • cut χ j ∈ remainingCross g n j h ↔
      f ∈ remainingCross g n j h := fun f t => remainingCross_add hg h2 h3 j t f
  rw [hρ, Measure.map_apply hT (hB.inter hS), Measure.map_apply hT hB,
    Measure.prod_apply (hT (hB.inter hS)), Measure.prod_apply (hT hB),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun f => ?_
  by_cases hf : f ∈ remainingCross g n j h
  · have h1 : Prod.mk f ⁻¹' ((fun q : C(Plane, ℝ) × (Fin 1 → ℝ) =>
        q.1 + (s * q.2 0) • cut χ j) ⁻¹' remainingCross g n j h) = univ :=
      eq_univ_of_forall fun t => (hinv f _).2 hf
    rw [h1, measure_univ, mul_one]
    let A : Set ℝ := {t | f + (s * t) • cut χ j ∈ sideCross n σ (heightFn χ h j) \
      sideCross n σ (heightFn χ h (j + 1))}
    have hA : MeasurableSet A := by
      refine measurableSet_preimage (Continuous.measurable ?_) hS
      fun_prop
    calc _ ≤ Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) (Function.eval 0 ⁻¹' A) :=
          measure_mono fun t ht => ht.2
      _ = gaussianReal 0 1 A :=
          (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).measure_preimage
            hA.nullMeasurableSet
      _ ≤ ENNReal.ofReal (2 * (2 * h / s)) := by
          have hσ : ((σ : ℤ) : ℝ) = 1 ∨ ((σ : ℤ) : ℝ) = -1 := by
            rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
          have key : ∀ t ∈ A, ∀ t' ∈ A, ((σ : ℤ) : ℝ) * (t - t') ≤ 2 * h / s := by
            intro t ht t' ht'
            have h4 := step_interval h0 h2 j f ht.2 ht'.1
            rw [le_div_iff₀ hs]
            linarith
          refine gaussian_le_of_dist fun t ht t' ht' => ?_
          rcases hσ with h5 | h5
          · simpa [h5] using key t ht t' ht'
          · simpa [h5] using key t' ht' t ht
      _ = _ := by congr 1; ring
  · have h1 : Prod.mk f ⁻¹' ((fun q : C(Plane, ℝ) × (Fin 1 → ℝ) =>
        q.1 + (s * q.2 0) • cut χ j) ⁻¹' (remainingCross g n j h ∩ (sideCross n σ (heightFn χ h j) \
          sideCross n σ (heightFn χ h (j + 1))))) = ∅ :=
      eq_empty_of_forall_notMem fun t ht => hf ((hinv f _).1 ht.1)
    rw [h1, measure_empty]
    exact zero_le

end Power

open Power

/-- **The loss of a crossing between the heights `-h` and `h`**, (6.25) and (6.26), proof of
Proposition 6.1. -/
theorem HeightLoss.proof : HeightLoss.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  obtain ⟨χ, l, hl, hχs, hχc, h0, h1, h2, h3, hnorm⟩ := exists_cutoff
  obtain ⟨c, hc, hsplit⟩ := IndependentCoordinates.proof φ μ hφ hμ (min a (1 - b))
    (lt_min ha (by linarith))
  obtain ⟨_, hsob⟩ := SobolevTools.proof
  refine ⟨8 / (c * l), by positivity, fun γ hγ Ω _ P _ ψ hψ g n hg hn h hh => ?_⟩
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  have hγ1 : γ ≤ 1 := hγ.2.trans hb.le
  have hψm := stream_measurable hψ
  have hm : ∀ S : Set C(Plane, ℝ), MeasurableSet S → P {ω | ψ ω ∈ S} = P.map ψ S := fun S hS =>
    (Measure.map_apply hψm hS).symm
  set ρ := P.map ψ with hρ
  have : IsProbabilityMeasure ρ := 
    (Measure.isProbabilityMeasure_map_iff hψm.aemeasurable).2 inferInstance
  -- one coordinate, by scaling
  have hstep : ∀ j σ, ρ (remainingCross g n j h ∩ (sideCross n σ (heightFn χ h j) \
      sideCross n σ (heightFn χ h (j + 1)))) ≤
        ENNReal.ofReal (4 / (c * l) * h * (3 : ℝ) ^ (-(γ * j))) *
          ρ (remainingCross g n j h) := by
    intro j σ
    have hr : (0 : ℝ) < 3 ^ j := by positivity
    set u : ℝ := ((3 : ℝ) ^ j) ^ γ with hu
    have hu0 : 0 < u := by positivity
    have hcut : cut χ j 0 = 0 := cut_eq_zero h2 h3 (Or.inl (by simp))
    let F : C(Plane, ℝ) := (u * l) • cut χ j
    have hFf : (F : Plane → ℝ) =
        fun x => u * (fun x => l * χ x) (((3 : ℝ) ^ j)⁻¹ • (x - 0)) := by
      funext x
      simp [F, cut, mul_assoc]
    have hlχ : ContDiff ℝ (⊤ : ℕ∞) fun x => l * χ x := contDiff_const.mul hχs
    have hlc : HasCompactSupport fun x => l * χ x := hχc.mul_left
    have hFs : ContDiff ℝ (⊤ : ℕ∞) F := by
      rw [hFf]
      exact contDiff_const.mul (hlχ.comp ((contDiff_id.sub contDiff_const).const_smul _))
    have hFc : HasCompactSupport F := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (4 * 3 ^ j)) fun x hx => ?_
      have hx' : 4 * 3 ^ j ≤ ‖x‖ := by simpa using (not_le.1 fun h =>
        hx (mem_closedBall_zero_iff.2 h)).le
      simp [F, cut_eq_zero h2 h3 (Or.inr hx')]
    have hFn : homSobolevSq (1 + γ) F ≤ 1 := by
      rw [hFf, (hsob _ hlχ hlc).1 γ (3 ^ j) 0 hr]
      exact hnorm γ ⟨hγ0.le, hγ1⟩
    obtain ⟨ν, hν, -, hlaw⟩ := hsplit γ ⟨(min_le_left _ _).trans hγ.1, by
      linarith [min_le_right a (1 - b), hγ.2]⟩ 1 1 (fun _ => F) le_rfl (fun _ => hFs)
      (fun _ => hFc) (fun _ => hFn) fun z => (ncard_le_ncard (subset_univ _)).trans (by simp)
    have hlaw' : ρ = (ν.prod (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)).map
        fun q => q.1 + (c * (u * l) * q.2 0) • cut χ j := by
      rw [hρ, hlaw Ω P ψ hψ]
      congr 1
      funext q
      ext x
      simp [F, hcut]
      ring
    refine (one_step h0 h2 h3 (by positivity) hg j σ hlaw').trans (le_of_eq ?_)
    congr 2
    have hu3 : (3 : ℝ) ^ (-(γ * j)) = u⁻¹ := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_neg
        (by norm_num)]
    rw [hu3]
    field_simp
  -- the sum over the steps and the signs
  have hE := isOpen_crossingAt 0 1 (3 ^ n)
  have hsub : crossingAt 0 1 (3 ^ n) h ⊆ crossingAt 0 1 (3 ^ n) (-h) :=
    (CrossingEvents.proof 0 1 (3 ^ n) h one_pos (one_le_pow₀ (by norm_num))).2.2.2 _ _ _ le_rfl
      (one_le_pow₀ (by norm_num)) le_rfl (by linarith)
  let T : ℕ → ℤˣ → Set C(Plane, ℝ) := fun j σ => remainingCross g n j h ∩
    (sideCross n σ (heightFn χ h j) \ sideCross n σ (heightFn χ h (j + 1)))
  have hcover : crossingAt 0 1 (3 ^ n) (-h) \ crossingAt 0 1 (3 ^ n) h ⊆
      ⋃ σ ∈ (Finset.univ : Finset ℤˣ), ⋃ j ∈ Finset.range n, T j σ := fun f hf => by
    obtain ⟨σ, j, hj, h4⟩ := exists_step hh hn h0 h1 hf.1 hf.2
    exact mem_iUnion₂.2 ⟨σ, Finset.mem_univ _, mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj,
      crossingAt_subset_remainingCross j hj hf.1, h4⟩⟩
  have hreal : ∀ S : Set C(Plane, ℝ), MeasurableSet S → P.real {ω | ψ ω ∈ S} = ρ.real S :=
    fun S hS => congrArg ENNReal.toReal (hm S hS)
  rw [crossProb, crossProb, ite_eq_right (by lia), ite_eq_right (by lia),
    hreal _ (hE _).measurableSet,
    hreal _ (hE _).measurableSet, ← measureReal_sdiff hsub (hE _).measurableSet]
  have hT : ∀ j σ, ρ.real (T j σ) ≤ 4 / (c * l) * h * (3 : ℝ) ^ (-(γ * j)) *
      P.real {ω | ψ ω ∈ remainingCross g n j h} := fun j σ => by
    rw [hreal _ (measurableSet_remainingCross g n j h)]
    have h4 := ENNReal.toReal_mono (by finiteness) (hstep j σ)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h4
  calc _ ≤ ρ.real (⋃ σ ∈ (Finset.univ : Finset ℤˣ), ⋃ j ∈ Finset.range n, T j σ) :=
        measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ σ : ℤˣ, ∑ j ∈ Finset.range n, ρ.real (T j σ) :=
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun σ _ =>
          measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _σ : ℤˣ, ∑ j ∈ Finset.range n, 4 / (c * l) * h * (3 : ℝ) ^ (-(γ * j)) *
          P.real {ω | ψ ω ∈ remainingCross g n j h} :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun j _ => hT j σ
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_units_int, Finset.mul_sum,
          nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring

end PlanarASD
