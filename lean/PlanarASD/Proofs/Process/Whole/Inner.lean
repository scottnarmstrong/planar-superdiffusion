module

public import PlanarASD.Proofs.Process.Whole.SquareKernel
public import PlanarASD.Proofs.Process.Whole.SquareResolvent
import PlanarASD.Proofs.Process.Whole.Agree
import PlanarASD.Proofs.Process.Whole.Compare
import PlanarASD.Proofs.Process.Whole.ShortTime
import PlanarASD.Proofs.Process.Whole.SquareProps
import PlanarASD.Proofs.Process.Whole.SupKernel
import PlanarASD.Proofs.Process.Whole.Exhaustion
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Resolvent.Properties

/-! # The kernel of a square from the smaller squares inside

Tool for the proof of Proposition 12.4: the kernels of the squares with the
same centre and sides `a n ↑ l` increase to a semigroup, and a semigroup above it whose survival
resolvent is at most the one of the square is the kernel of the square, at every point. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Whole

/-- The sides of the inner squares. -/
@[expose] noncomputable def innerSide (l : ℝ) (n : ℕ) : ℝ := l * (1 - 1 / ((n : ℝ) + 2))

variable {l : ℝ} {z : Plane}

theorem innerSide_pos (hl : 0 < l) (n : ℕ) : 0 < innerSide l n := by
  refine mul_pos hl (sub_pos.2 ?_)
  rw [div_lt_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem innerSide_lt (hl : 0 < l) (n : ℕ) : innerSide l n < l :=
  mul_lt_of_lt_one_right hl (sub_lt_self _ (by positivity))

theorem innerSide_mono (hl : 0 < l) : Monotone (innerSide l) := fun a b hab => by
  have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  unfold innerSide
  gcongr

theorem closure_inner_subset (hl : 0 < l) (n : ℕ) :
    closure (openSquare z (innerSide l n)) ⊆ openSquare z l := by
  have hc : IsClosed {x : Plane | ∀ i, |x i - z i| ≤ innerSide l n / 2} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    fun_prop
  refine (closure_minimal (s := openSquare z (innerSide l n))
    (fun x hx i => (hx i).le) hc).trans fun x hx i => ?_
  exact (hx i).trans_lt (by linarith [innerSide_lt hl n])

theorem exists_mem_inner {x : Plane} (hx : x ∈ openSquare z l) :
    ∃ n, x ∈ openSquare z (innerSide l n) := by
  have h1 : Tendsto (innerSide l) atTop (𝓝 l) := by
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h3 := (h2.const_sub 1).const_mul l
    rw [sub_zero, mul_one] at h3
    exact h3
  have h3 : ∀ i, ∀ᶠ n in atTop, |x i - z i| < innerSide l n / 2 := fun i => by
    have h4 : 2 * |x i - z i| < l := by linarith [hx i]
    filter_upwards [h1.eventually (lt_mem_nhds h4)] with n hn
    linarith
  exact (eventually_all.2 h3).exists

/-- A compact subset of the square lies in the inner squares from some index on. -/
theorem compact_subset_inner (hl : 0 < l) {C : Set Plane} (hC : IsCompact C)
    (hCU : C ⊆ openSquare z l) : ∀ᶠ n in atTop, C ⊆ openSquare z (innerSide l n) := by
  obtain ⟨n, hn⟩ := hC.elim_directed_cover (fun n => openSquare z (innerSide l n))
    (fun n => Resolvent.isOpen_openSquare _ _)
    (fun x hx => mem_iUnion.2 (exists_mem_inner (hCU hx)))
    (Monotone.directed_le fun a b hab => square_subset (innerSide_mono hl hab) z)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.trans (square_subset (innerSide_mono hl hm) z)

namespace IsSquareKernel

variable {ν lam : ℝ} {ψ : Plane → ℝ} {K : ℝ → Kernel Plane Plane}

theorem act_one (μ : Measure Plane) : ∫ _, (1 : ℝ) ∂μ = (μ univ).toReal := by
  simp [Measure.real]

theorem measurable_mass (h : IsSquareKernel ν ψ (openSquare z l) K) :
    Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator fun q => K q.1 q.2 univ) := by
  have h1 := (h.measurable_act (BM.const 1)).ennreal_ofReal
  convert h1 using 1
  funext q
  by_cases hq : q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Plane)
  · have := h.isFiniteMeasure q.1 q.2
    rw [indicator_of_mem hq, indicator_of_mem hq, act_one, ENNReal.ofReal_toReal
      (measure_ne_top _ _)]
  · rw [indicator_of_notMem hq, indicator_of_notMem hq, ENNReal.ofReal_zero]

/-- A mass that is measurable for positive times is measurable in the time. -/
theorem aemeasurable_weight {M : ℝ → Plane → ℝ≥0∞}
    (hM : Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator fun q => M q.1 q.2))
    (x : Plane) : AEMeasurable (fun t => ENNReal.ofReal (Real.exp (-lam * t)) * M t x)
      (volume.restrict (Ioi 0)) := by
  have h1 : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-lam * t)) *
      (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator (fun q => M q.1 q.2) (t, x) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_id.const_mul (-lam)))).mul (hM.comp measurable_prodMk_right)
  refine ⟨_, h1, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  simp [ht']

theorem lap_one (h : IsSquareKernel ν ψ (openSquare z l) K) (hlam : 0 < lam) (x : Plane) :
    ENNReal.ofReal (lap K lam (fun _ => 1) x) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) * K t x univ := by
  rw [lap, ofReal_integral_eq_lintegral_ofReal (h.integrable_lap hlam (BM.const 1) x)
    (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => zero_le_one))]
  refine lintegral_congr fun t => ?_
  have := h.isFiniteMeasure t x
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, act_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem lap_one_nonneg (x : Plane) : 0 ≤ lap K lam (fun _ => 1) x :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => zero_le_one)

/-- The transition semigroup of the square is the only one above the semigroups of the inner squares
whose survival resolvent is at most the one of the square. -/
theorem eq_of_survival (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt) (hν : 0 < ν)
    (hψ : Continuous ψ) (hl : 0 < l) (h : IsSquareKernel ν ψ (openSquare z l) K)
    (hlam : 0 < lam) {B : ℝ → Plane → Measure Plane}
    (hge : ∀ (n : ℕ) (K' : ℝ → Kernel Plane Plane),
      IsSquareKernel ν ψ (openSquare z (innerSide l n)) K' → ∀ t, 0 < t → ∀ x, K' t x ≤ B t x)
    (hB1 : ∀ t, 0 < t → ∀ x, B t x univ ≤ 1)
    (hBU : ∀ t, 0 < t → ∀ x, B t x (openSquare z l)ᶜ = 0)
    (hBac : ∀ t, 0 < t → ∀ x, B t x ≪ volume)
    (hBadd : ∀ s t, 0 < s → 0 < t → ∀ x, B (s + t) x univ = ∫⁻ y, B t y univ ∂(B s x))
    (hBm : Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator fun q => B q.1 q.2 univ))
    (hBle : ∀ᵐ x ∂(volume.restrict (openSquare z l)),
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) * B t x univ ≤
        ENNReal.ofReal (lap K lam (fun _ => 1) x))
    {t : ℝ} (ht : 0 < t) {x : Plane} (hx : x ∈ openSquare z l) : B t x = K t x := by
  set U := openSquare z l with hU
  have hUo : IsOpen U := Resolvent.isOpen_openSquare z l
  choose k hk using fun n => exists_squareKernel H hν hψ (innerSide_pos hl n) z
  have hsub : ∀ n, openSquare z (innerSide l n) ⊆ U := fun n =>
    square_subset (innerSide_lt hl n).le z
  have hmono : ∀ t, 0 < t → ∀ x A, Monotone fun n => k n t x A := fun t ht x A a b hab =>
    (hk a).mono H hν hψ (hk b) (square_subset (innerSide_mono hl hab) z) ht x A
  have hex : ∀ t, ∃ A : Kernel Plane Plane, 0 < t → ∀ x M, MeasurableSet M →
      A x M = ⨆ n, k n t x M := fun t => by
    by_cases ht : 0 < t
    · obtain ⟨A, hA⟩ := exists_iSup_kernel (fun n => k n t) (hmono t ht)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose A hA using hex
  have hAadd : ∀ s t, 0 < s → 0 < t → A (s + t) = A t ∘ₖ A s := fun s t hs ht =>
    comp_iSup (hmono s hs) (hmono t ht) (hA s hs) (hA t ht) (hA _ (add_pos hs ht))
      fun n => (hk n).add H hν hψ hs ht
  have hAle : ∀ {C : ℝ → Plane → Measure Plane},
      (∀ n t, 0 < t → ∀ x, k n t x ≤ C t x) → ∀ t, 0 < t → ∀ x, A t x ≤ C t x :=
    fun hC t ht x => Measure.le_iff.2 fun M hM => by
      rw [hA t ht x M hM]
      exact iSup_le fun n => hC n t ht x M
  have hAB := hAle fun n => hge n (k n) (hk n)
  have hAK := hAle (C := fun t x => K t x) fun n t ht x => (hk n).mono H hν hψ h (hsub n) ht x
  have hA0 : ∀ x ∈ U, Tendsto (fun s => A s x univ) (𝓝[>] 0) (𝓝 1) := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_mem_inner hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((hk n).tendsto_mass H hE hν hψ hn)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hA s hs x univ MeasurableSet.univ]
      exact le_iSup (fun n => k n s x univ) n
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hAK s hs x univ).trans (h.le_one s x)
  have hAm : Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator
      fun q => A q.1 q.2 univ) := by
    convert Measurable.iSup fun n => (hk n).measurable_mass using 1
    funext q
    by_cases hq : q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Plane)
    · simp only [indicator_of_mem hq]
      exact hA q.1 hq.1 q.2 univ MeasurableSet.univ
    · simp only [indicator_of_notMem hq, ENNReal.iSup_zero]
  -- the resolvents of the inner squares
  set I : Plane → ℝ≥0∞ := fun x =>
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) * A t x univ with hI
  have hIsup : ∀ x, I x = ⨆ n, ENNReal.ofReal (lap (k n) lam (fun _ => 1) x) := by
    intro x
    rw [iSup_congr fun n => (hk n).lap_one hlam x]
    rw [← lintegral_iSup' (fun n => aemeasurable_weight
      (M := fun t x => k n t x univ) (hk n).measurable_mass x)]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [hA t ht x univ MeasurableSet.univ, ENNReal.mul_iSup]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht a b hab
      exact mul_le_mul_right (hmono t ht x univ hab) _
  have hbd : ∀ n x, |lap (k n) lam (fun _ => 1) x| ≤ 1 / lam := fun n x =>
    (hk n).abs_lap_le hlam (fun _ => by simp) x
  have hItop : ∀ x, I x ≠ ⊤ := fun x => by
    rw [hIsup]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun n =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hbd n x)))
  have hlim : ∀ x, Tendsto (fun n => lap (k n) lam (fun _ => 1) x) atTop (𝓝 (I x).toReal) := by
    intro x
    have h1 : Monotone fun n => ENNReal.ofReal (lap (k n) lam (fun _ => 1) x) := by
      intro a b hab
      dsimp only
      rw [(hk a).lap_one hlam x, (hk b).lap_one hlam x]
      exact setLIntegral_mono' measurableSet_Ioi fun t ht =>
        mul_le_mul_right (hmono t ht x univ hab) _
    have h2 := tendsto_atTop_iSup h1
    rw [← hIsup] at h2
    have h3 := (ENNReal.tendsto_toReal (hItop x)).comp h2
    refine h3.congr fun n => ?_
    exact ENNReal.toReal_ofReal (lap_one_nonneg x)
  have hsol := solution_of_inner_limit hν hψ hlam (fun n => (innerSide_lt hl n).le)
    (fun C hC hCU => compact_subset_inner hl hC hCU)
    (fun n => (hk n).solution_lap H hν hψ (innerSide_pos hl n) hlam (BM.const 1))
    (fun n x hx => by
      rw [lap]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [(hk n).off t ht x hx, integral_zero_measure, mul_zero])
    hbd hlim
  have hEq := ResolventUnique.proof ν lam l ψ _ _ _ z hν hψ hlam.le hsol
    (h.solution_lap H hν hψ hl hlam (BM.const 1))
  have hIeq : ∀ᵐ x ∂(volume.restrict U), I x = ENNReal.ofReal (lap K lam (fun _ => 1) x) := by
    filter_upwards [hEq] with x hx
    rw [← hx, ENNReal.ofReal_toReal (hItop x)]
  -- almost all masses agree
  have hmass : ∀ {C : ℝ → Plane → Measure Plane}, (∀ t, 0 < t → ∀ x, A t x ≤ C t x) →
      Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set Plane)).indicator fun q => C q.1 q.2 univ) →
      (∀ᵐ x ∂(volume.restrict U),
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) * C t x univ ≤
          ENNReal.ofReal (lap K lam (fun _ => 1) x)) →
      ∀ᵐ y ∂(volume.restrict U), ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        A t y univ = C t y univ := by
    intro C hAC hCm hC
    filter_upwards [hC, hIeq] with y hy1 hy2
    have h1 := ae_eq_of_ae_le_of_lintegral_le
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        mul_le_mul_right (hAC t ht y univ) (ENNReal.ofReal (Real.exp (-lam * t)))) (hItop y)
      (aemeasurable_weight (M := fun t x => C t x univ) hCm y) (hy1.trans hy2.ge)
    filter_upwards [h1] with t ht
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top).1 ht
  have hAadd' : ∀ s t, 0 < s → 0 < t → ∀ x, ∫⁻ y, A t y univ ∂(A s x) ≤ A (s + t) x univ :=
    fun s t hs ht x => by rw [hAadd s t hs ht, Kernel.comp_apply' _ _ _ MeasurableSet.univ]
  have hKac : ∀ t, 0 < t → ∀ x, K t x ≪ volume := by
    obtain ⟨C, hC, hn⟩ := nash H.nash
    intro t ht x M hM
    obtain ⟨N, hMN, hN, hN0⟩ := exists_measurable_superset_of_null hM
    refine measure_mono_null hMN (le_antisymm ?_ zero_le)
    have h1 := hn ν l ψ z K hν hψ h t ht x (N.indicator 1) (measurable_one.indicator hN)
    have h2 : ∫⁻ y, (N.indicator (1 : Plane → ℝ≥0∞) y) ^ 2 = 0 := by
      have : (fun y => (N.indicator (1 : Plane → ℝ≥0∞) y) ^ 2) = N.indicator 1 := by
        funext y
        by_cases hy : y ∈ N <;> simp [hy]
      rw [this, lintegral_indicator_one hN, hN0]
    rwa [lintegral_indicator_one hN, h2, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero] at h1
  have e1 := agree (A := fun t x => A t x) hAB hB1 hBU hBac hUo.measurableSet hBadd hAadd' hAm
    hBm (hmass hAB hBm hBle) (hA0 x hx) ht
  have e2 := agree (A := fun t x => A t x) (B := fun t x => K t x) hAK (fun t _ => h.le_one t)
    h.compl hKac hUo.measurableSet (fun s t hs ht x => by
      rw [h.add H hν hψ hs ht, Kernel.comp_apply' _ _ _ MeasurableSet.univ]) hAadd' hAm
    h.measurable_mass (hmass hAK h.measurable_mass (ae_of_all _ fun x => (h.lap_one hlam x).ge))
    (hA0 x hx) ht
  exact e1.symm.trans e2

end IsSquareKernel

end PlanarASD.Whole
