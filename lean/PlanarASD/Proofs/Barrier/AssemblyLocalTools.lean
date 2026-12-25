module

public import PlanarASD.Proofs.Barrier.AssemblyCost
public import PlanarASD.Statements.Field.Stream
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Tools for Proposition 3.3(ii): measurability in the stream, the event
`ℛ_M`, and Markov's inequality for the count. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD.BarrierAsm

/-- The cost density of the explicit pair. -/
@[expose] noncomputable def trialCost (η : Plane → ℝ) (r ν : ℝ) (f : C(Plane, ℝ)) (x : Plane) : ℝ :=
  costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x

theorem trialCost_nonneg (η : Plane → ℝ) (r : ℝ) {ν : ℝ} (hν : 0 ≤ ν) (f : C(Plane, ℝ))
    (x : Plane) : 0 ≤ trialCost η r ν f x := by
  unfold trialCost costDensity; positivity

/-- The two ends of the band dominate, proof of Proposition 3.3. -/
theorem trialCost_le_ends (η : Plane → ℝ) (r : ℝ) {ν₁ ν ν₂ : ℝ} (h1 : 0 < ν₁) (h2 : ν₁ ≤ ν)
    (h3 : ν ≤ ν₂) (f : C(Plane, ℝ)) (x : Plane) :
    trialCost η r ν f x ≤ trialCost η r ν₁ f x + trialCost η r ν₂ f x := by
  unfold trialCost costDensity
  have h4 : ν⁻¹ ≤ ν₁⁻¹ := inv_anti₀ h1 h2
  have h5 : 0 < ν₂ := h1.trans_le (h2.trans h3)
  set a := ‖∇ (trialV η r f) x‖ ^ 2
  set b := ‖trialQ η r f x - f x • rot (∇ (trialV η r f) x)‖ ^ 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have := mul_le_mul_of_nonneg_right h3 ha
  have := mul_le_mul_of_nonneg_right h4 hb
  have : 0 ≤ ν₁ * a := by positivity
  have : 0 ≤ ν₂⁻¹ * b := by positivity
  linarith

theorem continuous_rot : Continuous rot := by
  unfold rot
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one]; fun_prop

theorem continuousOn_trialCost (hS : TrialStream.Stmt) {η : Plane → ℝ} (hη : IsMollifier η)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 27) (ν : ℝ) :
    ContinuousOn (fun p : C(Plane, ℝ) × Plane => trialCost η r ν p.1 p.2)
      (ringEvent ×ˢ univ) := by
  obtain ⟨⟨-, h1, h2⟩, -⟩ := hS η hη r hr hr1
  have hev : Continuous fun p : C(Plane, ℝ) × Plane => p.1 p.2 := continuous_eval
  unfold trialCost costDensity
  exact (continuousOn_const.mul (h1.norm.pow 2)).add (continuousOn_const.mul
    ((h2.sub (hev.continuousOn.smul (continuous_rot.comp_continuousOn h1))).norm.pow 2))

theorem measurable_trialCost (hS : TrialStream.Stmt) {η : Plane → ℝ} (hη : IsMollifier η) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1 / 27) (ν : ℝ) {f : C(Plane, ℝ)} (hf : f ∈ ringEvent) :
    Measurable (trialCost η r ν f) :=
  ((continuousOn_trialCost hS hη hr hr1 ν).comp_continuous (Continuous.prodMk_right f)
    fun _ => ⟨hf, mem_univ _⟩).measurable

/-- The integral of the cost over a fixed set is measurable on the ring event, proof of Proposition
3.3. -/
theorem measurableSet_cost_le (hS : TrialStream.Stmt) {η : Plane → ℝ} (hη : IsMollifier η) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1 / 27) (ν : ℝ) (S : Set Plane) (t : ℝ≥0∞) :
    MeasurableSet {f | f ∈ ringEvent ∧
      ∫⁻ x in S, ENNReal.ofReal (trialCost η r ν f x) ≤ t} := by
  have hring : MeasurableSet (ringEvent ×ˢ (univ : Set Plane)) :=
    isClosed_ringEvent.measurableSet.prod MeasurableSet.univ
  classical
  have hm : Measurable ((ringEvent ×ˢ (univ : Set Plane)).piecewise
      (fun p : C(Plane, ℝ) × Plane => trialCost η r ν p.1 p.2) fun _ => 0) :=
    (continuousOn_trialCost hS hη hr hr1 ν).measurable_piecewise continuousOn_const hring
  have hI := (hm.ennreal_ofReal).lintegral_prod_right' (ν := volume.restrict S)
  convert isClosed_ringEvent.measurableSet.inter (hI measurableSet_Iic : MeasurableSet
    (_ ⁻¹' Iic t)) using 1
  ext f
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
  refine and_congr_right fun hf => ?_
  simp [Set.piecewise, hf]

/-- The integral of the square of the count is a measurable function of the stream. -/
theorem measurable_count (r ρ : ℝ) (S : Set Plane) :
    Measurable fun f : C(Plane, ℝ) => ∫⁻ h : ℝ, (armCount f r ρ S h h : ℝ≥0∞) ^ 2 := by
  classical
  have h1 : ∀ p : C(Plane, ℝ) × ℝ, (armCount p.1 r ρ S p.2 p.2 : ℝ≥0∞) =
      ∑' k : Fin 2 → ℤ, {p : C(Plane, ℝ) × ℝ | meshSquare r k ⊆ S ∧
        HasArms p.1 r ρ k p.2 p.2}.indicator (fun _ => 1) p := fun p => by
    rw [armCount, ← ENNReal.tsum_set_one]
    exact (tsum_subtype {k : Fin 2 → ℤ | meshSquare r k ⊆ S ∧ HasArms p.1 r ρ k p.2 p.2}
      fun _ => (1 : ℝ≥0∞)).trans (tsum_congr fun k => rfl)
  have h2 : Measurable fun p : C(Plane, ℝ) × ℝ => (armCount p.1 r ρ S p.2 p.2 : ℝ≥0∞) := by
    rw [funext h1]
    refine Measurable.tsum fun k => measurable_const.indicator ?_
    exact (MeasurableSet.const _).inter (isOpen_heights r ρ k).measurableSet
  exact (h2.pow_const 2).lintegral_prod_right'

/-- The ring `{1/2 ≤ |x| ≤ 3/2}` of the proof of Proposition 3.3. -/
@[expose] def wideRing : Set Plane := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2}

/-- The condition in the event `ℛ_M`, proof of Proposition 3.3. -/
@[expose] def holderSet (β M : ℝ) : Set C(Plane, ℝ) :=
  {f | ∀ x ∈ wideRing, ∀ y ∈ wideRing, |f x - f y| ≤ M * ‖x - y‖ ^ β}

theorem isClosed_holderSet (β M : ℝ) : IsClosed (holderSet β M) := by
  simp only [holderSet, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y =>
    isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

/-- The stream is Hölder continuous on `{1/2 ≤ |x| ≤ 3/2}` with a constant `M` outside an event of
small probability, proof of Proposition 3.3; `M` is chosen before the stream. -/
theorem exists_holder (hH : StreamHolder.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ β e : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo 0 γ) (he : 0 < e) : ∃ M : ℝ, 0 ≤ M ∧
      EveryStream φ μ γ fun P ψ => P {ω | ψ ω ∉ holderSet β M} ≤ ENNReal.ofReal e := by
  let b : ℝ := min β (min (γ - β) (1 - γ))
  have hb : 0 < b := lt_min hβ.1 (lt_min (by linarith [hβ.2]) (by linarith [hγ.2]))
  have hb1 : b ≤ γ - β := (min_le_right _ _).trans (min_le_left _ _)
  have hb2 : b ≤ 1 - γ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, C, hc, h⟩ := hH φ μ hφ hμ b hb
  let C' : ℝ := max C 1
  have hC' : 0 < C' := by positivity
  let T : ℝ := √(C' / e / c)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hT2 : c * T ^ 2 = C' / e := by
    simp only [T]; rw [Real.sq_sqrt (by positivity)]; field_simp
  refine ⟨T * (3 / 2) ^ (γ - β), by positivity, fun Ω _ P _ ψ hψ => ?_⟩
  obtain ⟨N, hN, hN1, hN2⟩ := h β γ (min_le_left _ _) (by linarith) (by linarith) Ω P ψ hψ 0
    (3 / 2) (by norm_num)
  have hsub : ∀ x ∈ wideRing, x ∈ Metric.closedBall (0 : Plane) (3 / 2) := fun x hx => by
    simpa using hx.2
  have h1 : P {ω | ψ ω ∉ holderSet β (T * (3 / 2) ^ (γ - β))} ≤
      P {ω | ENNReal.ofReal (C' / e) ≤ ENNReal.ofReal (Real.exp (c * N ω ^ 2))} := by
    refine measure_mono_ae ?_
    filter_upwards [hN1] with ω hω hbad
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    refine hbad fun x hx y hy => (hω x (hsub x hx) y (hsub y hy)).trans ?_
    have hNT : N ω ≤ T := by
      by_contra hNT
      push Not at hNT hlt
      have h2 : c * T ^ 2 ≤ c * N ω ^ 2 := by gcongr
      linarith [Real.add_one_le_exp (c * N ω ^ 2)]
    gcongr
  refine h1.trans ?_
  have h2 := mul_meas_ge_le_lintegral₀ (μ := P)
    (f := fun ω => ENNReal.ofReal (Real.exp (c * N ω ^ 2))) (by fun_prop) (ENNReal.ofReal (C' / e))
  have h3 := h2.trans (hN2.trans (ENNReal.ofReal_le_ofReal (le_max_left C 1)))
  have h0 : 0 < C' / e := by positivity
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 h0).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos h0] at h3
  refine h3.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  change C' / (C' / e) = e
  field_simp

/-- Markov's inequality in the form of the proof of Proposition 3.3: if `X ≤ a I^{1/2}` on `B`, and
`X > t` there, then `P[B] ≤ a² E[I] / t²`. -/
theorem measure_le_of_sqrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {B : Set Ω}
    {I : Ω → ℝ≥0∞} (hI : Measurable I) {a t K : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h : ∀ ω ∈ B, ENNReal.ofReal t ≤ ENNReal.ofReal a * I ω ^ (1 / 2 : ℝ))
    (hE : ∫⁻ ω, I ω ∂P ≤ ENNReal.ofReal K) : P B ≤ ENNReal.ofReal (a ^ 2 * K / t ^ 2) := by
  have h1 : B ⊆ {ω | ENNReal.ofReal (t ^ 2 / a ^ 2) ≤ I ω} := fun ω hω => by
    have h2 := pow_le_pow_left' (h ω hω) 2
    have e : (I ω ^ (1 / 2 : ℝ)) ^ 2 = I ω := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [mul_pow, e, ← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_pow ha.le] at h2
    rw [mem_ofPred_eq, ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.div_le_of_le_mul' h2
  refine (measure_mono h1).trans ((meas_ge_le_lintegral_div hI.aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hE _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1; field_simp

/-- A closed square of side `l ≤ l'` is covered by four mesh squares of side `l'`, proof of
Proposition 3.3. -/
theorem exists_four_squares {l l' : ℝ} (hl' : 0 < l') (h : l ≤ l') (z : Plane) :
    ∃ T : Finset (Fin 2 → ℤ), T.card ≤ 4 ∧ closedSquare z l ⊆ ⋃ k ∈ T, meshSquare l' k := by
  let j : Fin 2 → ℤ := fun i => ⌊(z i - l / 2) / l'⌋
  refine ⟨Fintype.piFinset fun i => {j i, j i + 1}, ?_, fun x hx => ?_⟩
  · rw [Fintype.card_piFinset, Fin.prod_univ_two]
    calc _ ≤ 2 * 2 := Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
      _ = 4 := rfl
  · refine mem_iUnion₂.2 ⟨fun i => ⌊x i / l'⌋, ?_, mem_meshSquare_floor hl' x⟩
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨h1, h2⟩ := abs_le.1 (hx i)
    have h3 : j i ≤ ⌊x i / l'⌋ := Int.floor_le_floor (by gcongr; linarith)
    have h4 : ⌊x i / l'⌋ ≤ j i + 1 := by
      rw [← Int.floor_add_one]
      refine Int.floor_le_floor ?_
      rw [div_add_one hl'.ne']
      gcongr
      linarith
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

theorem setIntegral_le_of_lintegral {g : Plane → ℝ} (hg : ∀ x, 0 ≤ g x) {S : Set Plane} {K : ℝ}
    (hK : 0 ≤ K) (h : ∫⁻ x in S, ENNReal.ofReal (g x) ≤ ENNReal.ofReal K) :
    ∫ x in S, g x ≤ K := by
  by_cases hi : IntegrableOn g S
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hg)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hK).1 h
  · rw [integral_undef hi]; exact hK

end PlanarASD.BarrierAsm
