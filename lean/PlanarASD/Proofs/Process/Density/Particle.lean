module

public import PlanarASD.Proofs.Process.Density.Kernels
public import PlanarASD.Proofs.Process.ExitTimes
public import PlanarASD.Statements.Background.Process.Estimates
public import PlanarASD.Statements.Background.Process.KilledProcess
public import PlanarASD.Statements.Background.Process.SquareSemigroup
public import PlanarASD.Proofs.PDE.Spaces.Test
import PlanarASD.Proofs.Process.PathSpace

/-! # The laws of a diffusion as semigroups of kernels

Tool for Proposition 12.4. From the time form of the
generator the laws of `X_t` on `{t < τ_U}`, for squares `U`, and the laws of `X_t` satisfy the
hypotheses of `Density.exists_density`: the semigroup property is the Markov property, the strong
Feller property and the bound of Nash are those of the evolution in a square, and passing to large
squares gives them in the plane. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Density

/-- The law of `X_t` under `𝐏^x`, as a kernel in `x`. -/
noncomputable def timeKer (P : Kernel Plane Path) (t : ℝ) : Kernel Plane Plane :=
  P.map fun ω => ω t.toNNReal

/-- The law of `X_t` on `{t < τ_U}` under `𝐏^x`, as a kernel in `x`. -/
noncomputable def killedKer (P : Kernel Plane Path) {U : Set Plane} (hU : IsOpen U) (t : ℝ) :
    Kernel Plane Plane :=
  (P.restrict (measurableSet_stays hU t.toNNReal)).map fun ω => ω t.toNNReal

variable {P P' : Kernel Plane Path} {U : Set Plane} {ν C t : ℝ} {ψ : Plane → ℝ}

theorem measurable_eval (t : ℝ≥0) : Measurable fun ω : Path => ω t :=
  ContinuousMap.measurable_eval t

theorem timeKer_apply (x : Plane) : timeKer P t x = (P x).map fun ω => ω t.toNNReal :=
  Kernel.map_apply _ (measurable_eval _) _

theorem killedKer_apply (hU : IsOpen U) (x : Plane) :
    killedKer P hU t x = ((P x).restrict (stays U t.toNNReal)).map fun ω => ω t.toNNReal := by
  rw [killedKer, Kernel.map_apply _ (measurable_eval _), Kernel.restrict_apply]

theorem killedKer_apply_set (hU : IsOpen U) (x : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    killedKer P hU t x A =
      P x ((fun ω : Path => ω t.toNNReal) ⁻¹' A ∩ stays U t.toNNReal) := by
  rw [killedKer_apply, Measure.map_apply (measurable_eval _) hA,
    Measure.restrict_apply (measurable_eval _ hA)]

theorem integral_killedKer (hU : IsOpen U) (x : Plane) {f : Plane → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(killedKer P hU t x) = killedExpect P U t.toNNReal f x := by
  rw [killedKer_apply, integral_map (measurable_eval _).aemeasurable hf.aestronglyMeasurable]
  rfl

theorem killedKer_le (hU : IsOpen U) (x : Plane) : killedKer P hU t x ≤ timeKer P t x := by
  rw [killedKer_apply, timeKer_apply]
  exact Measure.map_mono Measure.restrict_le_self (measurable_eval _)

section
variable [IsMarkovKernel P]

theorem timeKer_univ (x : Plane) : timeKer P t x univ = 1 := by
  rw [timeKer_apply, Measure.map_apply (measurable_eval _) MeasurableSet.univ, preimage_univ,
    measure_univ]

theorem killedKer_univ_le (hU : IsOpen U) (x : Plane) : killedKer P hU t x univ ≤ 1 :=
  (killedKer_le hU x univ).trans_eq (timeKer_univ x)

omit [IsMarkovKernel P] in
/-- A particle that starts outside `U` has left it. -/
theorem killedKer_off (hstart : ∀ x, ∀ᵐ ω ∂(P x), ω 0 = x) (hU : IsOpen U) {x : Plane}
    (hx : x ∉ U) : killedKer P hU t x = 0 := by
  have : (P x).restrict (stays U t.toNNReal) = 0 := by
    rw [Measure.restrict_eq_zero]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hstart x))
    exact fun h => hx (h ▸ hω 0 (by positivity))
  rw [killedKer_apply, this, Measure.map_zero]

end

private theorem stays_add (U : Set Plane) (s t : ℝ≥0) :
    stays U (s + t) = stays U s ∩ shift s ⁻¹' stays U t := by
  ext ω
  refine ⟨fun h => ⟨fun r hr => h r (hr.trans (le_add_right le_rfl)), fun r hr => ?_⟩,
    fun h r hr => ?_⟩
  · exact h (s + r) (add_le_add le_rfl hr)
  · rcases le_total r s with h' | h'
    · exact h.1 r h'
    · have := h.2 (r - s) (tsub_le_iff_left.2 hr)
      change ω (s + (r - s)) ∈ U at this
      rwa [add_tsub_cancel_of_le h'] at this

private theorem markov_integral (hP : IsDiffusion ν ψ P) (x : Plane) (s : ℝ≥0) {A B : Set Path}
    (hA : MeasurableSet[pathFiltration s] A) (hB : MeasurableSet B) :
    P x (A ∩ shift s ⁻¹' B) = ∫⁻ y, P y B ∂(((P x).restrict A).map fun ω => ω s) := by
  rw [hP.markov x s A B hA hB, lintegral_map (P.measurable_coe hB) (measurable_eval s)]

theorem killedKer_add (hP : IsDiffusion ν ψ P) (hU : IsOpen U) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (x : Plane) :
    killedKer P hU (s + t) x = (killedKer P hU s x).bind (killedKer P hU t) := by
  ext A hA
  have hB : MeasurableSet ((fun ω : Path => ω t.toNNReal) ⁻¹' A ∩ stays U t.toNNReal) :=
    (measurable_eval _ hA).inter (measurableSet_stays hU _)
  have e : (fun ω : Path => ω (s.toNNReal + t.toNNReal)) ⁻¹' A ∩
      stays U (s.toNNReal + t.toNNReal) =
      stays U s.toNNReal ∩ shift s.toNNReal ⁻¹'
        ((fun ω : Path => ω t.toNNReal) ⁻¹' A ∩ stays U t.toNNReal) := by
    rw [stays_add, preimage_inter, inter_left_comm]
    rfl
  rw [killedKer_apply_set hU x hA, Real.toNNReal_add hs.le ht.le, e,
    markov_integral hP x _ (measurableSet_stays_pathFiltration hU _) hB,
    Measure.bind_apply hA (killedKer P hU t).measurable.aemeasurable, killedKer_apply hU x]
  exact lintegral_congr fun y => (killedKer_apply_set hU y hA).symm

theorem timeKer_add (hP : IsDiffusion ν ψ P) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Plane) :
    timeKer P (s + t) x = (timeKer P s x).bind (timeKer P t) := by
  ext A hA
  have hB : MeasurableSet ((fun ω : Path => ω t.toNNReal) ⁻¹' A) := measurable_eval _ hA
  have h := markov_integral hP x s.toNNReal (A := univ) MeasurableSet.univ hB
  rw [univ_inter, Measure.restrict_univ] at h
  rw [timeKer_apply, Real.toNNReal_add hs.le ht.le, Measure.map_apply (measurable_eval _) hA,
    Measure.bind_apply hA (timeKer P t).measurable.aemeasurable, timeKer_apply]
  refine h.trans (lintegral_congr fun y => ?_)
  rw [timeKer_apply, Measure.map_apply (measurable_eval _) hA]

/-! ## Large squares -/

/-- The square `(-m-1, m+1)²`. -/
def bigSquare (m : ℕ) : Set Plane := openSquare 0 (2 * (m + 1))

theorem isOpen_bigSquare (m : ℕ) : IsOpen (bigSquare m) := Spaces.isOpen_openSquare _ _

private theorem bigSquare_mono : Monotone bigSquare := fun a b hab x hx i => by
  refine (hx i).trans_le ?_
  have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  linarith

private theorem exists_mem_bigSquare (x : Plane) : ∃ m, x ∈ bigSquare m := by
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  refine ⟨n, fun i => ?_⟩
  have h1 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  simp only [PiLp.zero_apply, sub_zero]
  linarith

private theorem iUnion_stays_bigSquare (t : ℝ≥0) : ⋃ m, stays (bigSquare m) t = univ := by
  have sub : ∀ m : ℕ, openSquare 0 m ⊆ bigSquare m := fun m x hx i => by
    refine (hx i).trans_le ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  exact eq_univ_of_univ_subset ((iUnion_stays_openSquare t).symm.subset.trans
    (iUnion_mono fun m => stays_mono (sub m) t))

theorem iSup_killedKer (x : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    ⨆ m, killedKer P (isOpen_bigSquare m) t x A = timeKer P t x A := by
  simp only [killedKer_apply_set _ x hA]
  rw [timeKer_apply, Measure.map_apply (measurable_eval _) hA,
    ← Monotone.measure_iUnion fun a b hab =>
      inter_subset_inter_right _ (stays_mono (bigSquare_mono hab) _),
    ← inter_iUnion, iUnion_stays_bigSquare, inter_univ]

private theorem killedKer_mono (x : Plane) :
    Monotone fun m => killedKer P (isOpen_bigSquare m) t x := fun a b hab =>
  Measure.le_iff.2 fun A hA => by
    rw [killedKer_apply_set _ x hA, killedKer_apply_set _ x hA]
    exact measure_mono (inter_subset_inter_right _ (stays_mono (bigSquare_mono hab) _))

/-- Monotone convergence of the integrals. -/
theorem iSup_lintegral_killedKer (x : Plane) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ⨆ m, ∫⁻ y, f y ∂(killedKer P (isOpen_bigSquare m) t x) = ∫⁻ y, f y ∂(timeKer P t x) := by
  have mono := killedKer_mono (P := P) (t := t) x
  refine Measurable.ennreal_induction (motive := fun f =>
    ⨆ m, ∫⁻ y, f y ∂(killedKer P (isOpen_bigSquare m) t x) = ∫⁻ y, f y ∂(timeKer P t x))
    (fun c A hA => ?_) (fun f g _ hf hg ihf ihg => ?_) (fun f hf hm ih => ?_) hf
  · simp only [lintegral_indicator_const hA]
    rw [← ENNReal.mul_iSup, iSup_killedKer x hA]
  · simp only [Pi.add_apply, lintegral_add_left hf]
    rw [← ihf, ← ihg]
    exact (ENNReal.iSup_add_iSup_of_monotone (fun a b h => lintegral_mono' (mono h) le_rfl)
      fun a b h => lintegral_mono' (mono h) le_rfl).symm
  · simp only [lintegral_iSup hf hm]
    rw [iSup_comm]
    exact iSup_congr ih

/-! ## The strong Feller property and the bound of Nash -/

private theorem measurable_bounded_integrable {f : Plane → ℝ} (hf : Measurable f) {D : ℝ}
    (hD : ∀ x, |f x| ≤ D) (μ : Measure Plane) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable D (ae_of_all _ hD)

theorem feller_killed (hgen : HasGeneratorTime ν ψ P) (z : Plane) {l : ℝ} (hl : 0 < l)
    (f : Plane → ℝ) (hf : Measurable f) (hb : ∃ D, ∀ x, |f x| ≤ D) :
    ContinuousOn (fun q : ℝ × Plane =>
      ∫ y, f y ∂(killedKer P (Spaces.isOpen_openSquare z l) q.1 q.2))
      (Ioi 0 ×ˢ openSquare z l) :=
  (hgen z l hl f hf hb).1.congr fun _ _ => integral_killedKer _ _ hf

/-- The strong Feller property in the plane: `T f` and `T (1 - f) = 1 - T f` are lower
semicontinuous. -/
theorem feller_time [IsMarkovKernel P] (hgen : HasGeneratorTime ν ψ P) (f : Plane → ℝ)
    (hf : Measurable f) (hb : ∃ D, ∀ x, |f x| ≤ D) :
    ContinuousOn (fun q : ℝ × Plane => ∫ y, f y ∂(timeKer P q.1 q.2)) (Ioi 0 ×ˢ univ) := by
  have fin : ∀ t x, IsProbabilityMeasure (timeKer P t x) := fun t x => ⟨timeKer_univ x⟩
  have finK : ∀ m t x, IsFiniteMeasure (killedKer P (isOpen_bigSquare m) t x) := fun m t x =>
    ⟨(killedKer_univ_le _ x).trans_lt ENNReal.one_lt_top⟩
  -- the case `0 ≤ g ≤ 1`: lower semicontinuity
  have low : ∀ g : Plane → ℝ, Measurable g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → ∀ q0 : ℝ × Plane,
      0 < q0.1 → ∀ ε > 0, ∀ᶠ q in 𝓝 q0,
        (∫ y, g y ∂(timeKer P q0.1 q0.2)) - ε < ∫ y, g y ∂(timeKer P q.1 q.2) := by
    intro g hg h01 q0 hq0 ε hε
    have gb : ∀ x, |g x| ≤ 1 := fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2
    have ofr : ∀ (μ : Measure Plane) [IsFiniteMeasure μ],
        ENNReal.ofReal (∫ y, g y ∂μ) = ∫⁻ y, ENNReal.ofReal (g y) ∂μ := fun μ _ =>
      ofReal_integral_eq_lintegral_ofReal (measurable_bounded_integrable hg gb μ)
        (ae_of_all _ fun x => (h01 x).1)
    have nn : ∀ μ : Measure Plane, 0 ≤ ∫ y, g y ∂μ := fun μ =>
      integral_nonneg fun x => (h01 x).1
    have le : ∀ m t x, ∫ y, g y ∂(killedKer P (isOpen_bigSquare m) t x) ≤
        ∫ y, g y ∂(timeKer P t x) := fun m t x =>
      integral_mono_measure (killedKer_le _ x) (ae_of_all _ fun x => (h01 x).1)
        (measurable_bounded_integrable hg gb _)
    set I := ∫ y, g y ∂(timeKer P q0.1 q0.2) with hI
    rcases lt_or_ge (I - ε) 0 with h | h
    · exact Eventually.of_forall fun q => h.trans_le (nn _)
    -- a square that carries almost all of the integral
    have h1 : ENNReal.ofReal (I - ε / 2) <
        ⨆ m, ∫⁻ y, ENNReal.ofReal (g y) ∂(killedKer P (isOpen_bigSquare m) q0.1 q0.2) := by
      rw [iSup_lintegral_killedKer _ hg.ennreal_ofReal, ← ofr]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    obtain ⟨m, hm⟩ := lt_iSup_iff.1 h1
    obtain ⟨k, hk⟩ := exists_mem_bigSquare q0.2
    set n := max m k with hn
    have h2 : I - ε / 2 < ∫ y, g y ∂(killedKer P (isOpen_bigSquare n) q0.1 q0.2) := by
      have h3 := hm.trans_le (lintegral_mono'
        (killedKer_mono (P := P) (t := q0.1) q0.2 (le_max_left m k)) le_rfl)
      rw [← ofr] at h3
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 h3
    have hx : q0.2 ∈ bigSquare n := bigSquare_mono (le_max_right m k) hk
    have c := (feller_killed hgen 0 (by positivity : (0 : ℝ) < 2 * (n + 1)) g hg
      ⟨1, gb⟩).continuousAt
      ((isOpen_Ioi.prod (Spaces.isOpen_openSquare _ _)).mem_nhds (x := q0) ⟨hq0, hx⟩)
    filter_upwards [c.tendsto.eventually_const_lt (u := I - ε) (by
      change I - ε < ∫ y, g y ∂(killedKer P (isOpen_bigSquare n) q0.1 q0.2)
      linarith)] with q hq
    exact lt_of_lt_of_le hq (le n _ _)
  have unit : ∀ g : Plane → ℝ, Measurable g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      ContinuousOn (fun q : ℝ × Plane => ∫ y, g y ∂(timeKer P q.1 q.2)) (Ioi 0 ×ˢ univ) := by
    intro g hg h01 q0 hq0
    have h01' : ∀ x, 0 ≤ 1 - g x ∧ 1 - g x ≤ 1 := fun x =>
      ⟨by linarith [(h01 x).2], by linarith [(h01 x).1]⟩
    have compl : ∀ q : ℝ × Plane, ∫ y, (1 - g y) ∂(timeKer P q.1 q.2) =
        1 - ∫ y, g y ∂(timeKer P q.1 q.2) := fun q => by
      rw [integral_sub (integrable_const _) (measurable_bounded_integrable hg (D := 1) (fun x => by
        rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2) _)]
      simp
    refine (Metric.tendsto_nhds.2 fun ε hε => ?_).mono_left nhdsWithin_le_nhds
    filter_upwards [low g hg h01 q0 hq0.1 ε hε,
      low (fun x => 1 - g x) (measurable_const.sub hg) h01' q0 hq0.1 ε hε] with q a b
    rw [compl, compl] at b
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- a general bounded function
  obtain ⟨D, hD⟩ := hb
  set c : ℝ := |D| + 1 with hc
  have c0 : 0 < c := by positivity
  set g : Plane → ℝ := fun x => (f x + c) / (2 * c) with hg
  have gm : Measurable g := (hf.add_const c).div_const _
  have g01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => by
    have h1 := abs_le.1 ((hD x).trans (le_abs_self D))
    refine ⟨div_nonneg (by linarith [h1.1]) (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    linarith [h1.2]
  refine (((unit g gm g01).const_smul (2 * c)).sub (continuousOn_const (c := c))).congr
    fun q _ => ?_
  have e : f = fun x => 2 * c * g x - c := funext fun x => by
    rw [hg]
    field_simp
    ring
  have gi : Integrable g (timeKer P q.1 q.2) := measurable_bounded_integrable gm (D := 1)
    (fun x => by rw [abs_of_nonneg (g01 x).1]; exact (g01 x).2) _
  change ∫ y, f y ∂(timeKer P q.1 q.2) = 2 * c * (∫ y, g y ∂(timeKer P q.1 q.2)) - c
  conv_lhs => rw [e]
  rw [integral_sub (gi.const_mul _) (integrable_const _), integral_const_mul]
  simp

/-- The bound of Nash at every point, for the killed particle. -/
theorem nash_killed [IsMarkovKernel P]
    (hN : ∀ (ν l t : ℝ) (ψ f : Plane → ℝ) (u : ℝ → Plane → ℝ) (z : Plane), 0 < ν → 0 < t →
      Continuous ψ → MemLp f 2 (volume.restrict (openSquare z l)) →
      IsDirichletEvolution ν ψ (openSquare z l) f u →
      eLpNorm (u t) ⊤ (volume.restrict (openSquare z l)) ≤
        ENNReal.ofReal (C * (ν * t) ^ (-(1 / 2) : ℝ)) *
          eLpNorm f 2 (volume.restrict (openSquare z l)))
    (hC : 0 ≤ C) (hν : 0 < ν) (hψ : Continuous ψ) (hgen : HasGeneratorTime ν ψ P) (z : Plane)
    {l : ℝ} (hl : 0 < l) (ht : 0 < t) {x : Plane} (hx : x ∈ openSquare z l) (f : Plane → ℝ)
    (hf : Measurable f) (hb : ∃ D, ∀ y, |f y| ≤ D) (h2 : MemLp f 2 volume) :
    ∫ y, f y ∂(killedKer P (Spaces.isOpen_openSquare z l) t x) ≤
      C / √ν / √t * √(∫ y, f y ^ 2) := by
  have hU := Spaces.isOpen_openSquare z l
  set u : ℝ → Plane → ℝ := fun s => killedExpect P (openSquare z l) s.toNNReal f with hu
  have h2U : MemLp f 2 (volume.restrict (openSquare z l)) := h2.restrict _
  have hev : IsDirichletEvolution ν ψ (openSquare z l) f u := (hgen z l hl f hf hb).2
  have cont : ContinuousOn (u t) (openSquare z l) :=
    (hgen z l hl f hf hb).1.comp (f := fun y => (t, y)) (by fun_prop) fun y hy => ⟨ht, hy⟩
  have h := hN ν l t ψ f u z hν ht hψ h2U hev
  have hm : AEStronglyMeasurable (u t) (volume.restrict (openSquare z l)) := by
    obtain ⟨p, hp⟩ := hev
    exact (hp.memLp t ht.le).aestronglyMeasurable
  set K : ℝ := C / √ν / √t * √(∫ y, f y ^ 2) with hK
  have K0 : 0 ≤ K := by positivity
  have le : ENNReal.ofReal (C * (ν * t) ^ (-(1 / 2) : ℝ)) *
      eLpNorm f 2 (volume.restrict (openSquare z l)) ≤ ENNReal.ofReal K := by
    have e1 : C * (ν * t) ^ (-(1 / 2) : ℝ) = C / √ν / √t := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul hν.le, div_div,
        div_eq_mul_inv]
    have e2 : eLpNorm f 2 volume = ENNReal.ofReal (√(∫ y, f y ^ 2)) := by
      rw [h2.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), Real.sqrt_eq_rpow]
      simp
    rw [hK, ENNReal.ofReal_mul (p := C / √ν / √t) (by positivity), ← e2, e1]
    exact mul_le_mul_right (eLpNorm_mono_measure f Measure.restrict_le_self) _
  have ae : ∀ᵐ y ∂(volume.restrict (openSquare z l)), u t y ≤ K := by
    rw [eLpNorm_exponent_top hm] at h
    filter_upwards [ae_le_eLpNormEssSup (f := u t)
      (μ := volume.restrict (openSquare z l))] with y hy
    have h1 := (hy.trans h).trans le
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff K0] at h1
    exact (le_abs_self _).trans h1
  rw [integral_killedKer hU x hf]
  change u t x ≤ K
  have h1 : (fun y => max (u t y) K) =ᵐ[volume.restrict (openSquare z l)] fun _ => K :=
    ae.mono fun y hy => max_eq_right hy
  have h3 := Measure.eqOn_open_of_ae_eq h1 hU (cont.sup continuousOn_const) continuousOn_const hx
  exact max_eq_right_iff.1 h3

/-! ## Duality -/

/-- The duality in a square: the adjoint belongs to the stream `-ψ`. -/
theorem dual_killed [IsMarkovKernel P] [IsMarkovKernel P'] (hD : EvolutionDuality.Stmt)
    (hν : 0 < ν) (hψ : Continuous ψ) (hgen : HasGeneratorTime ν ψ P)
    (hgen' : HasGeneratorTime ν (fun x => -ψ x) P') (hstart : ∀ x, ∀ᵐ ω ∂(P x), ω 0 = x)
    (hstart' : ∀ x, ∀ᵐ ω ∂(P' x), ω 0 = x) (z : Plane) {l : ℝ} (hl : 0 < l) (ht : 0 < t)
    {A B : Set Plane} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in B, killedKer P (Spaces.isOpen_openSquare z l) t x A =
      ∫⁻ y in A, killedKer P' (Spaces.isOpen_openSquare z l) t y B := by
  have hU := Spaces.isOpen_openSquare z l
  have := Spaces.isFiniteMeasure_openSquare z l
  have mem : ∀ E : Set Plane, MeasurableSet E →
      MemLp (E.indicator fun _ => (1 : ℝ)) 2 (volume.restrict (openSquare z l)) := fun E hE =>
    (memLp_const (1 : ℝ)).indicator hE
  have bdd : ∀ E : Set Plane, ∃ D : ℝ, ∀ x, |E.indicator (fun _ => (1 : ℝ)) x| ≤ D := fun E =>
    ⟨1, fun x => by by_cases h : x ∈ E <;> simp [h]⟩
  have meas : ∀ E : Set Plane, MeasurableSet E →
      Measurable (E.indicator fun _ => (1 : ℝ)) := fun E hE => measurable_const.indicator hE
  have h := hD ν l ψ _ _ _ _ z hν hψ (mem A hA) (mem B hB)
    (hgen z l hl _ (meas A hA) (bdd A)).2 (hgen' z l hl _ (meas B hB) (bdd B)).2 t ht.le
  -- both sides as lower integrals
  have side : ∀ (Q : Kernel Plane Path) [IsMarkovKernel Q], (∀ x, ∀ᵐ ω ∂(Q x), ω 0 = x) →
      ∀ E F : Set Plane, MeasurableSet E → MeasurableSet F →
      ENNReal.ofReal (∫ x in openSquare z l, F.indicator (fun _ => (1 : ℝ)) x *
        killedExpect Q (openSquare z l) t.toNNReal (E.indicator fun _ => 1) x) =
        ∫⁻ x in F, killedKer Q hU t x E := by
    intro Q _ hQ E F hE hF
    have fin : ∀ x, killedKer Q hU t x E ≠ ⊤ := fun x =>
      (((measure_mono (subset_univ _)).trans (killedKer_univ_le hU x)).trans_lt
        ENNReal.one_lt_top).ne
    have e : ∀ x, killedExpect Q (openSquare z l) t.toNNReal (E.indicator fun _ => 1) x =
        (killedKer Q hU t x E).toReal := fun x => by
      rw [← integral_killedKer hU x (meas E hE), integral_indicator_const _ hE]
      simp [Measure.real]
    have m : Measurable fun x => (killedKer Q hU t x E).toReal :=
      ((killedKer Q hU t).measurable_coe hE).ennreal_toReal
    have i : Integrable (F.indicator fun x => (killedKer Q hU t x E).toReal)
        (volume.restrict (openSquare z l)) := by
      refine (Integrable.of_bound m.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)).indicator hF
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        rw [ENNReal.ofReal_one]
        exact (measure_mono (subset_univ _)).trans (killedKer_univ_le hU x))
    have e' : (fun x => F.indicator (fun _ => (1 : ℝ)) x *
        killedExpect Q (openSquare z l) t.toNNReal (E.indicator fun _ => 1) x) =
        F.indicator fun x => (killedKer Q hU t x E).toReal := by
      funext x
      by_cases hx : x ∈ F <;> simp [hx, e]
    rw [e', ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun x =>
      indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) x)]
    have e'' : (fun x => ENNReal.ofReal (F.indicator (fun x => (killedKer Q hU t x E).toReal) x)) =
        F.indicator fun x => killedKer Q hU t x E := by
      funext x
      by_cases hx : x ∈ F <;> simp [hx, ENNReal.ofReal_toReal (fin x)]
    rw [e'', lintegral_indicator hF, Measure.restrict_restrict hF]
    -- outside the square the kernel vanishes
    rw [← lintegral_indicator (hF.inter hU.measurableSet), ← lintegral_indicator hF]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ openSquare z l
    · by_cases hxF : x ∈ F <;> simp [hx, hxF]
    · have e0 : killedKer Q hU t x E = 0 := by
        rw [killedKer_off hQ hU hx, Measure.coe_zero, Pi.zero_apply]
      by_cases hxF : x ∈ F <;> simp [hx, hxF, e0]
  rw [← side P hstart A B hA hB, ← side P' hstart' B A hB hA]
  exact congrArg _ h

/-! ## The two pairs of semigroups -/

/-- The hypotheses on the pair of laws for `ψ` and `-ψ`. -/
structure Pair (C ν : ℝ) (ψ : Plane → ℝ) (P P' : Kernel Plane Path) : Prop where
  pos : 0 < ν
  nonneg : 0 ≤ C
  diffusion : IsDiffusion ν ψ P
  adjoint : IsDiffusion ν (fun x => -ψ x) P'
  time : HasGeneratorTime ν ψ P
  time' : HasGeneratorTime ν (fun x => -ψ x) P'
  continuous : Continuous ψ
  duality : EvolutionDuality.Stmt
  nash : ∀ (ν l t : ℝ) (ψ f : Plane → ℝ) (u : ℝ → Plane → ℝ) (z : Plane), 0 < ν → 0 < t →
    Continuous ψ → MemLp f 2 (volume.restrict (openSquare z l)) →
    IsDirichletEvolution ν ψ (openSquare z l) f u →
    eLpNorm (u t) ⊤ (volume.restrict (openSquare z l)) ≤
      ENNReal.ofReal (C * (ν * t) ^ (-(1 / 2) : ℝ)) *
        eLpNorm f 2 (volume.restrict (openSquare z l))

namespace Pair

theorem symm (h : Pair C ν ψ P P') : Pair C ν (fun x => -ψ x) P' P :=
  ⟨h.pos, h.nonneg, h.adjoint, by simpa only [neg_neg] using h.diffusion, h.time',
    by simpa only [neg_neg] using h.time, h.continuous.neg, h.duality, h.nash⟩

theorem square (h : Pair C ν ψ P P') (z : Plane) {l : ℝ} (hl : 0 < l) :
    NashSemigroup (openSquare z l) (killedKer P (Spaces.isOpen_openSquare z l)) (C / √ν) := by
  have := h.diffusion.isMarkovKernel
  exact
    { isOpen := Spaces.isOpen_openSquare z l
      nonneg := div_nonneg h.nonneg (Real.sqrt_nonneg _)
      mass := fun _ _ x => killedKer_univ_le _ x
      off := fun _ _ _ hx => killedKer_off h.diffusion.start _ hx
      semigroup := fun _ _ hs ht x _ => killedKer_add h.diffusion _ hs ht x
      feller := feller_killed h.time z hl
      nash := fun _ ht _ hx f hf f0 ⟨D, hD⟩ h2 => nash_killed h.nash h.nonneg h.pos h.continuous
        h.time z hl ht hx f hf ⟨D, fun y => by rw [abs_of_nonneg (f0 y)]; exact hD y⟩ h2 }

theorem dual_square (h : Pair C ν ψ P P') (z : Plane) {l : ℝ} (hl : 0 < l) :
    ∀ t, 0 < t → ∀ A B : Set Plane, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in B, killedKer P (Spaces.isOpen_openSquare z l) t x A =
        ∫⁻ y in A, killedKer P' (Spaces.isOpen_openSquare z l) t y B := by
  intro t ht A B hA hB
  have := h.diffusion.isMarkovKernel
  have := h.adjoint.isMarkovKernel
  exact dual_killed h.duality h.pos h.continuous h.time h.time' h.diffusion.start h.adjoint.start
    z hl ht hA hB

theorem plane (h : Pair C ν ψ P P') : NashSemigroup univ (timeKer P) (C / √ν) := by
  have := h.diffusion.isMarkovKernel
  refine
    { isOpen := isOpen_univ
      nonneg := div_nonneg h.nonneg (Real.sqrt_nonneg _)
      mass := fun _ _ x => (timeKer_univ x).le
      off := fun _ _ x hx => absurd (mem_univ x) hx
      semigroup := fun _ _ hs ht x _ => timeKer_add h.diffusion hs ht x
      feller := feller_time h.time
      nash := fun t ht x _ f hf f0 ⟨D, hD⟩ h2 => ?_ }
  have hb : ∀ y, |f y| ≤ D := fun y => by rw [abs_of_nonneg (f0 y)]; exact hD y
  set K : ℝ := C / √ν / √t * √(∫ y, f y ^ 2) with hK
  have K0 : 0 ≤ K := by
    have := h.nonneg
    positivity
  have le : ∫⁻ y, ENNReal.ofReal (f y) ∂(timeKer P t x) ≤ ENNReal.ofReal K := by
    rw [← iSup_lintegral_killedKer x hf.ennreal_ofReal]
    obtain ⟨k, hk⟩ := exists_mem_bigSquare x
    refine iSup_le fun m => (lintegral_mono' (killedKer_mono (P := P) (t := t) x
      (le_max_left m k)) le_rfl).trans ?_
    have : IsFiniteMeasure (killedKer P (isOpen_bigSquare (max m k)) t x) :=
      ⟨(killedKer_univ_le _ x).trans_lt ENNReal.one_lt_top⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (measurable_bounded_integrable hf hb _)
      (ae_of_all _ f0)]
    exact ENNReal.ofReal_le_ofReal (nash_killed h.nash h.nonneg h.pos h.continuous h.time 0
      (by positivity) ht (bigSquare_mono (le_max_right m k) hk) f hf ⟨D, hb⟩ h2)
  have : IsFiniteMeasure (timeKer P t x) :=
    ⟨(timeKer_univ x).le.trans_lt ENNReal.one_lt_top⟩
  rwa [← ofReal_integral_eq_lintegral_ofReal (measurable_bounded_integrable hf hb _)
    (ae_of_all _ f0), ENNReal.ofReal_le_ofReal_iff K0] at le

theorem dual_plane (h : Pair C ν ψ P P') :
    ∀ t, 0 < t → ∀ A B : Set Plane, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in B, timeKer P t x A = ∫⁻ y in A, timeKer P' t y B := by
  intro t ht A B hA hB
  have key : ∀ (Q : Kernel Plane Path) (E F : Set Plane), MeasurableSet E →
      ∫⁻ x in F, timeKer Q t x E = ⨆ m, ∫⁻ x in F, killedKer Q (isOpen_bigSquare m) t x E := by
    intro Q E F hE
    rw [← lintegral_iSup (fun m => (killedKer Q (isOpen_bigSquare m) t).measurable_coe hE)
      fun a b hab x => killedKer_mono (P := Q) (t := t) x hab E]
    exact lintegral_congr fun x => (iSup_killedKer x hE).symm
  rw [key P A B hA, key P' B A hB]
  exact iSup_congr fun m => h.dual_square 0 (by positivity) t ht A B hA hB

end Pair

end PlanarASD.Density
