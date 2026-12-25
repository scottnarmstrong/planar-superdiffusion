module

public import PlanarASD.Defs.Particle
public import Mathlib.Probability.Kernel.Composition.Comp
import PlanarASD.Proofs.Process.ExitTimes
import PlanarASD.Proofs.Process.PathSpace
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The law of a Markov family killed at the exit from an open set

Tool for the proof of Proposition 12.4: the law of `X_t` on the event
`t < τ_U`, its semigroup property, and its lower bound by the kernels that are dominated by the
transition kernels and live in a smaller set. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Whole

/-- A Markov family of continuous paths. -/
structure IsMarkovFamily (P : Kernel Plane Path) : Prop where
  isMarkovKernel : IsMarkovKernel P
  start : ∀ x, ∀ᵐ ω ∂(P x), ω 0 = x
  markov : ∀ (x : Plane) (s : ℝ≥0) (A B : Set Path), MeasurableSet[pathFiltration s] A →
    MeasurableSet B → P x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, P (ω s) B ∂(P x)

/-- The law of `X_t` on `t < τ_U`. -/
@[expose] noncomputable def killedLaw (P : Kernel Plane Path) (U : Set Plane) (t : ℝ≥0)
    (x : Plane) : Measure Plane :=
  ((P x).restrict (stays U t)).map fun ω => ω t

variable {P : Kernel Plane Path} {U : Set Plane}

theorem measurable_eval (t : ℝ≥0) : Measurable fun ω : Path => ω t :=
  ContinuousMap.measurable_eval t

theorem killedLaw_apply (t : ℝ≥0) (x : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    killedLaw P U t x A = P x ((fun ω : Path => ω t) ⁻¹' A ∩ stays U t) := by
  rw [killedLaw, Measure.map_apply (measurable_eval t) hA,
    Measure.restrict_apply (measurable_eval t hA)]

theorem killedLaw_univ (t : ℝ≥0) (x : Plane) : killedLaw P U t x univ = P x (stays U t) := by
  rw [killedLaw_apply t x MeasurableSet.univ, preimage_univ, univ_inter]

theorem lintegral_killedLaw (t : ℝ≥0) (x : Plane) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(killedLaw P U t x) = ∫⁻ ω in stays U t, f (ω t) ∂(P x) :=
  lintegral_map hf (measurable_eval t)

theorem integral_killedLaw (t : ℝ≥0) (x : Plane) {f : Plane → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(killedLaw P U t x) = killedExpect P U t f x :=
  integral_map (measurable_eval t).aemeasurable hf.aestronglyMeasurable

theorem killedLaw_le (t : ℝ≥0) (x : Plane) :
    killedLaw P U t x ≤ (P x).map fun ω => ω t :=
  Measure.map_mono Measure.restrict_le_self (measurable_eval t)

theorem killedLaw_compl (hU : IsOpen U) (t : ℝ≥0) (x : Plane) : killedLaw P U t x Uᶜ = 0 := by
  rw [killedLaw_apply t x hU.measurableSet.compl]
  have : (fun ω : Path => ω t) ⁻¹' Uᶜ ∩ stays U t = ∅ := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
    exact fun h => h.1 (h.2 t le_rfl)
  rw [this, measure_empty]

theorem measurableSet_stays_time (hU : IsOpen U) :
    MeasurableSet {q : ℝ × Path | q.2 ∈ stays U q.1.toNNReal} := by
  have h : {q : ℝ × Path | q.2 ∈ stays U q.1.toNNReal} =
      {q : ℝ × Path | (q.1.toNNReal : ℝ≥0∞) < exitTime U q.2} := by
    ext q
    exact (lt_exitTime_iff hU).symm
  rw [h]
  exact measurableSet_lt (measurable_coe_nnreal_ennreal.comp
    (measurable_real_toNNReal.comp measurable_fst)) ((measurable_exitTime hU).comp measurable_snd)

namespace IsMarkovFamily

theorem univ_le_one (h : IsMarkovFamily P) (t : ℝ≥0) (x : Plane) :
    killedLaw P U t x univ ≤ 1 := by
  have := h.isMarkovKernel
  rw [killedLaw_univ]
  exact prob_le_one

theorem off (h : IsMarkovFamily P) (t : ℝ≥0) {x : Plane} (hx : x ∉ U) :
    killedLaw P U t x = 0 := by
  rw [← Measure.measure_univ_eq_zero, killedLaw_univ, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h.start x] with ω hω h1
  exact hx (hω ▸ h1 0 bot_le)

/-- The survival probability is measurable in the time and the starting point. -/
theorem measurable_stays (h : IsMarkovFamily P) (hU : IsOpen U) :
    Measurable fun q : ℝ × Plane => P q.2 (stays U q.1.toNNReal) := by
  have := h.isMarkovKernel
  have hS : MeasurableSet {r : (ℝ × Plane) × Path | r.2 ∈ stays U r.1.1.toNNReal} :=
    (measurableSet_stays_time hU).preimage
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact Kernel.measurable_kernel_prodMk_left (κ := P.comap Prod.snd measurable_snd) hS

/-- The Markov property at a fixed time for the killed laws. -/
theorem killedLaw_add (h : IsMarkovFamily P) (hU : IsOpen U) (s t : ℝ≥0) (x : Plane)
    {A : Set Plane} (hA : MeasurableSet A) :
    killedLaw P U (s + t) x A = ∫⁻ y, killedLaw P U t y A ∂(killedLaw P U s x) := by
  set B : Set Path := (fun ω : Path => ω t) ⁻¹' A ∩ stays U t with hB
  have hBm : MeasurableSet B := (measurable_eval t hA).inter (measurableSet_stays hU t)
  have hm : Measurable fun y => killedLaw P U t y A := by
    simp only [killedLaw_apply t _ hA]
    exact P.measurable_coe hBm
  rw [lintegral_killedLaw s x hm, killedLaw_apply _ x hA]
  simp only [killedLaw_apply t _ hA]
  rw [← h.markov x s _ B (measurableSet_stays_pathFiltration hU s) hBm]
  congr 1
  ext ω
  have hiff : ω ∈ stays U (s + t) ↔ ω ∈ stays U s ∧ shift s ω ∈ stays U t := by
    constructor
    · exact fun h1 => ⟨fun r hr => h1 r (hr.trans le_self_add),
        fun r hr => h1 (s + r) (by gcongr)⟩
    · rintro ⟨h1, h2⟩ r hr
      rcases le_total r s with h3 | h3
      · exact h1 r h3
      · have h4 := h2 (r - s) (tsub_le_iff_left.2 hr)
        change ω (s + (r - s)) ∈ U at h4
        rwa [add_tsub_cancel_of_le h3] at h4
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hiff.1 h2).1, h1, (hiff.1 h2).2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, hiff.2 ⟨h1, h3⟩⟩

/-- The paths that are in `V` at the times `0, δ, …, n δ`. -/
private def grid (V : Set Plane) (δ : ℝ≥0) (n : ℕ) : Set Path := {ω | ∀ i ≤ n, ω (i * δ) ∈ V}

private theorem measurableSet_grid {V : Set Plane} (hV : MeasurableSet V) (δ : ℝ≥0) (n : ℕ) :
    MeasurableSet[pathFiltration (n * δ)] (grid V δ n) := by
  have : grid V δ n = ⋂ i : ℕ, ⋂ _ : i ≤ n, (fun ω : Path => ω (i * δ)) ⁻¹' V := by
    ext ω
    simp [grid]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
  exact Process.measurable_eval_pathFiltration (by gcongr) hV

private theorem kernel_le_grid (h : IsMarkovFamily P) {V : Set Plane} (hV : MeasurableSet V)
    {K : ℝ → Kernel Plane Plane} (hK0 : K 0 = Kernel.id)
    (hKadd : ∀ s t, 0 < s → 0 < t → K (s + t) = K t ∘ₖ K s)
    (hKV : ∀ t, 0 < t → ∀ y, K t y Vᶜ = 0)
    (hKP : ∀ t : ℝ≥0, 0 < t → ∀ y, K t y ≤ (P y).map fun ω => ω t) {δ : ℝ≥0} (hδ : 0 < δ)
    {x : Plane} (hx : x ∈ V) (n : ℕ) :
    K ((n * δ : ℝ≥0) : ℝ) x ≤ ((P x).restrict (grid V δ n)).map fun ω => ω (n * δ) := by
  induction n with
  | zero =>
    have e0 : (((0 : ℕ) : ℝ≥0) * δ : ℝ≥0) = 0 := by simp
    rw [e0, NNReal.coe_zero, hK0, Kernel.id_apply]
    refine Measure.le_iff.2 fun A hA => ?_
    have hm : MeasurableSet (grid V δ 0) := pathFiltration.le _ _ (measurableSet_grid hV δ 0)
    have := h.isMarkovKernel
    rw [Measure.map_apply (measurable_eval 0) hA, Measure.restrict_apply (measurable_eval 0 hA),
      Measure.dirac_apply' _ hA]
    by_cases hxA : x ∈ A
    · have h1 : ∀ᵐ ω ∂(P x), ω ∈ (fun ω : Path => ω 0) ⁻¹' A ∩ grid V δ 0 := by
        filter_upwards [h.start x] with ω hω
        refine ⟨by simpa [hω] using hxA, fun i hi => ?_⟩
        rw [Nat.le_zero.1 hi, Nat.cast_zero, zero_mul, hω]
        exact hx
      have h2 : P x ((fun ω : Path => ω 0) ⁻¹' A ∩ grid V δ 0) = 1 :=
        (measure_congr (eventuallyEqSet_univ.2 h1)).trans measure_univ
      rw [h2]
      exact indicator_le_self' (fun _ _ => zero_le) x
    · simp [hxA]
  | succ n ih =>
    have ea : (((n + 1 : ℕ) : ℝ≥0) * δ) = n * δ + δ := by push_cast; ring
    have hδ' : (0 : ℝ) < δ := hδ
    have hstep : K ((((n + 1 : ℕ) : ℝ≥0) * δ : ℝ≥0) : ℝ) = K δ ∘ₖ K ((n * δ : ℝ≥0) : ℝ) := by
      rw [ea, NNReal.coe_add]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Nat.cast_zero, zero_mul, NNReal.coe_zero, zero_add, hK0, Kernel.comp_id]
      · exact hKadd _ _ (NNReal.coe_pos.2 (mul_pos (Nat.cast_pos.2 hn) hδ)) hδ'
    refine Measure.le_iff.2 fun A hA => ?_
    set B : Set Path := (fun ω : Path => ω δ) ⁻¹' (A ∩ V) with hB
    have hBm : MeasurableSet B := measurable_eval δ (hA.inter hV)
    have h1 : ∀ y, K δ y A ≤ P y B := fun y => by
      calc K δ y A = K δ y (A ∩ V) := by
            refine (measure_inter_conull ?_).symm
            exact measure_mono_null (fun z hz => by simpa using hz) (hKV δ hδ' y)
        _ ≤ ((P y).map fun ω => ω δ) (A ∩ V) := hKP δ hδ y _
        _ = P y B := Measure.map_apply (measurable_eval δ) (hA.inter hV)
    have hgm := measurableSet_grid hV δ n
    have hgm' : MeasurableSet (grid V δ (n + 1)) :=
      pathFiltration.le _ _ (measurableSet_grid hV δ (n + 1))
    rw [hstep, Kernel.comp_apply' _ _ _ hA, Measure.map_apply (measurable_eval _) hA,
      Measure.restrict_apply (measurable_eval _ hA)]
    calc ∫⁻ y, K δ y A ∂(K ((n * δ : ℝ≥0) : ℝ) x)
        ≤ ∫⁻ y, P y B ∂(((P x).restrict (grid V δ n)).map fun ω => ω (n * δ)) :=
          lintegral_mono' ih h1
      _ = ∫⁻ ω in grid V δ n, P (ω (n * δ)) B ∂(P x) :=
          lintegral_map (P.measurable_coe hBm) (measurable_eval _)
      _ = P x (grid V δ n ∩ shift (n * δ) ⁻¹' B) := (h.markov x _ _ B hgm hBm).symm
      _ ≤ _ := by
          refine measure_mono ?_
          rintro ω ⟨h2, h3⟩
          have h4 : ω (n * δ + δ) ∈ A ∩ V := h3
          rw [← ea] at h4
          refine ⟨h4.1, fun i hi => ?_⟩
          rcases Nat.le_succ_iff.1 hi with h5 | h5
          · exact h2 i h5
          · rw [h5]
            exact h4.2

/-- A semigroup in `V` that is dominated by the transition kernels is dominated by the law killed at
the exit from an open set that contains the closure of `V`. -/
theorem kernel_le_killedLaw (h : IsMarkovFamily P) {V : Set Plane}
    (hV : MeasurableSet V) (hVU : closure V ⊆ U)
    {K : ℝ → Kernel Plane Plane} (hK0 : K 0 = Kernel.id)
    (hKadd : ∀ s t, 0 < s → 0 < t → K (s + t) = K t ∘ₖ K s)
    (hKV : ∀ t, 0 < t → ∀ y, K t y Vᶜ = 0) (hoff : ∀ t, 0 < t → ∀ y ∉ V, K t y = 0)
    (hKP : ∀ t : ℝ≥0, 0 < t → ∀ y, K t y ≤ (P y).map fun ω => ω t) {t : ℝ≥0} (ht : 0 < t)
    (x : Plane) : K t x ≤ killedLaw P U t x := by
  by_cases hx : x ∈ V
  swap
  · rw [hoff t ht x hx]
    exact Measure.zero_le _
  have := h.isMarkovKernel
  refine Measure.le_iff.2 fun A hA => ?_
  set δ : ℕ → ℝ≥0 := fun j => t / 2 ^ j with hδ
  have hδt : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ≥0) * δ j = t := fun j => by
    simp only [hδ]
    push_cast
    field_simp
  set S : ℕ → Set Path := fun j => (fun ω : Path => ω t) ⁻¹' A ∩ grid V (δ j) (2 ^ j) with hS
  have hSm : ∀ j, MeasurableSet (S j) := fun j =>
    (measurable_eval t hA).inter (pathFiltration.le _ _ (measurableSet_grid hV _ _))
  have hle : ∀ j, K t x A ≤ P x (S j) := by
    intro j
    have h1 := h.kernel_le_grid hV hK0 hKadd hKV hKP (δ := δ j) (by positivity) hx (2 ^ j) A
    simp only [hδt] at h1
    rwa [Measure.map_apply (measurable_eval _) hA,
      Measure.restrict_apply (measurable_eval _ hA)] at h1
  have hanti : Antitone S := by
    refine antitone_nat_of_succ_le fun j => inter_subset_inter_right _ fun ω hω i hi => ?_
    have h1 := hω (2 * i) (by rw [pow_succ]; omega)
    have e : ((2 * i : ℕ) : ℝ≥0) * δ (j + 1) = i * δ j := by
      simp only [hδ, pow_succ]
      push_cast
      field_simp
    rwa [e] at h1
  have hlim := tendsto_measure_iInter_atTop (μ := P x) (fun j => (hSm j).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  refine (ge_of_tendsto' hlim hle).trans ?_
  rw [killedLaw_apply t x hA]
  refine measure_mono fun ω hω => ?_
  rw [mem_iInter] at hω
  refine ⟨(hω 0).1, fun s hs => hVU ?_⟩
  -- dyadic times are dense
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have ht' : (0 : ℝ) < t := ht
  have hc := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (a := (s : ℝ) / t) (by positivity)).comp hpow
  have hs' : Tendsto (fun j : ℕ => (⌈(s : ℝ) / t * 2 ^ j⌉₊ : ℝ≥0) * δ j) atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    have h2 := hc.mul_const (t : ℝ)
    rw [div_mul_cancel₀ _ ht'.ne'] at h2
    refine h2.congr fun j => ?_
    simp only [hδ, Function.comp_apply]
    push_cast
    ring
  refine mem_closure_of_tendsto ((ω.continuous.tendsto s).comp hs')
    (Eventually.of_forall fun j => (hω j).2 _ ?_)
  refine Nat.ceil_le.2 ?_
  push_cast
  have : (s : ℝ) / t ≤ 1 := (div_le_one ht').2 hs
  exact mul_le_of_le_one_left (by positivity) this

end IsMarkovFamily

end PlanarASD.Whole
