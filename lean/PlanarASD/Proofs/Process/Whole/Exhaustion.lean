module

public import PlanarASD.Proofs.Process.Whole.SquareKernel
import PlanarASD.Proofs.Process.Whole.Deficit
import PlanarASD.Proofs.Process.Whole.SquareProps
import PlanarASD.Proofs.Process.Whole.SupKernel
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Spaces.Test

/-! # From squares to the plane

The exhaustion (12.5), §12.1: the limit `T` of the kernels `K m` in the squares `(-m-1, m+1)²`, its
semigroup property, the mass one (no explosion, from the growth of the stream, proof of Lemma 12.3)
and the strong Feller property. The latter needs no estimate:
`T_t f` and `T_t (1 - f) = 1 - T_t f` are suprema of continuous functions. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Whole

open Spaces

/-- `T` is the limit of the kernels `K m` in the squares `(-m-1, m+1)²`. -/
structure IsExhaustion (ν : ℝ) (ψ : Plane → ℝ) (K : ℕ → ℝ → Kernel Plane Plane)
    (T : ℝ → Kernel Plane Plane) : Prop where
  square : ∀ m : ℕ, IsSquareKernel ν ψ (openSquare 0 (2 * (m + 1))) (K m)
  zero : T 0 = Kernel.id
  sup : ∀ t, 0 < t → ∀ x A, MeasurableSet A → T t x A = ⨆ m, K m t x A

theorem square_subset {a b : ℝ} (h : a ≤ b) (z : Plane) : openSquare z a ⊆ openSquare z b :=
  fun _ hx i => (hx i).trans_le (by linarith)

theorem exists_mem_square (x : Plane) : ∃ n : ℕ, ∀ m ≥ n, x ∈ openSquare 0 (2 * ((m : ℝ) + 1)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  refine ⟨n, fun m hm i => ?_⟩
  have h1 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have h2 : (n : ℝ) ≤ m := Nat.cast_le.2 hm
  simp only [PiLp.zero_apply, sub_zero]
  linarith

theorem kernels_mono (H : SquareFacts) {ν : ℝ} (hν : 0 < ν) {ψ : Plane → ℝ} (hψ : Continuous ψ)
    {K : ℕ → ℝ → Kernel Plane Plane}
    (hK : ∀ m : ℕ, IsSquareKernel ν ψ (openSquare 0 (2 * (m + 1))) (K m)) {t : ℝ} (ht : 0 < t)
    (x : Plane) (A : Set Plane) : Monotone fun m => K m t x A := fun a b hab =>
  (hK a).mono H hν hψ (hK b) (square_subset (by
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    linarith) 0) ht x A

theorem exists_exhaustion (H : SquareFacts) {ν : ℝ} (hν : 0 < ν) {ψ : Plane → ℝ}
    (hψ : Continuous ψ) : ∃ K T, IsExhaustion ν ψ K T := by
  classical
  choose K hK using fun m : ℕ => exists_squareKernel H hν hψ
    (show (0 : ℝ) < 2 * ((m : ℝ) + 1) by positivity) 0
  choose T hT using fun t : {t : ℝ // 0 < t} => exists_iSup_kernel (fun m => K m t)
    (kernels_mono H hν hψ hK t.2)
  refine ⟨K, fun t => if h : 0 < t then T ⟨t, h⟩ else Kernel.id, hK, ?_, fun t ht x A hA => ?_⟩
  · simp
  · simp only [dite_eq_left ht]
    exact hT ⟨t, ht⟩ x A hA

/-- The oscillation of a stream of the class `𝒮` in a square. -/
theorem osc_le {M β : ℝ} {ψ : Plane → ℝ} (hβ : 0 ≤ β) (h : IsSublinearWith M β ψ) (x : Plane)
    {L : ℝ} (hL : 0 < L) : ∀ y ∈ openSquare x (2 * L), ∀ y' ∈ openSquare x (2 * L),
      |ψ y - ψ y'| ≤ 2 * M * (1 + ‖x‖ + 2 * L) ^ β := by
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (h.2 0)
    simpa using this
  have key : ∀ y ∈ openSquare x (2 * L), |ψ y| ≤ M * (1 + ‖x‖ + 2 * L) ^ β := by
    intro y hy
    have h1 := Resolvent.openSquare_subset_closedBall x (2 * L) hy
    rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos (by positivity)] at h1
    have h2 : ‖y‖ ≤ ‖x‖ + 2 * L := by
      calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    refine (h.2 y).trans ?_
    have h3 : 1 + ‖y‖ ≤ 1 + ‖x‖ + 2 * L := by linarith
    gcongr
  intro y hy y' hy'
  have h1 := key y hy
  have h2 := key y' hy'
  calc |ψ y - ψ y'| ≤ |ψ y| + |ψ y'| := abs_sub _ _
    _ ≤ _ := by linarith

/-- The integral of a nonnegative bounded function as a lower integral. -/
theorem integral_eq_toReal {f : Plane → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (μ : Measure Plane) : ∫ y, f y ∂μ = (∫⁻ y, ENNReal.ofReal (f y) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf.aestronglyMeasurable

namespace IsExhaustion

variable {ν : ℝ} {ψ : Plane → ℝ} {K : ℕ → ℝ → Kernel Plane Plane} {T : ℝ → Kernel Plane Plane}

theorem mono (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ)
    {t : ℝ} (ht : 0 < t) (x : Plane) (A : Set Plane) : Monotone fun m => K m t x A :=
  kernels_mono H hν hψ h.square ht x A

theorem kernel_le (h : IsExhaustion ν ψ K T) (m : ℕ) {t : ℝ} (ht : 0 < t) (x : Plane) :
    K m t x ≤ T t x :=
  Measure.le_iff.2 fun A hA => by
    rw [h.sup t ht x A hA]
    exact le_iSup (fun m => K m t x A) m

/-- Every kernel of a square is at most `T`. -/
theorem square_le (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ)
    {z : Plane} {l : ℝ} {K' : ℝ → Kernel Plane Plane}
    (h' : IsSquareKernel ν ψ (openSquare z l) K') {t : ℝ} (ht : 0 < t) (x : Plane) :
    K' t x ≤ T t x := by
  obtain ⟨R, hR, hsub⟩ := exists_subset_openSquare (isBounded_openSquare z l)
  obtain ⟨m, hm⟩ := exists_nat_ge R
  exact (h'.mono H hν hψ (h.square m) (hsub.trans (square_subset (by linarith) 0)) ht x).trans
    (h.kernel_le m ht x)

theorem le_one (h : IsExhaustion ν ψ K T) (t : ℝ) (ht : 0 ≤ t) (x : Plane) : T t x univ ≤ 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [h.zero, Kernel.id_apply]
  · rw [h.sup t ht x univ MeasurableSet.univ]
    exact iSup_le fun m => (h.square m).le_one t x

theorem lintegral_eq (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hν : 0 < ν)
    (hψ : Continuous ψ) {t : ℝ} (ht : 0 < t) (x : Plane) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(T t x) = ⨆ m, ∫⁻ y, f y ∂(K m t x) :=
  lintegral_iSup_of_monotone (h.mono H hν hψ ht x) (h.sup t ht x) hf

/-- The semigroup property. -/
theorem add (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : T (s + t) = T t ∘ₖ T s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [h.zero, zero_add, Kernel.comp_id]
  rcases ht.eq_or_lt with rfl | ht
  · rw [h.zero, add_zero, Kernel.id_comp]
  exact comp_iSup (h.mono H hν hψ hs) (h.mono H hν hψ ht) (h.sup s hs) (h.sup t ht)
    (h.sup (s + t) (add_pos hs ht)) fun m => (h.square m).add H hν hψ hs ht

/-- The mass outside a square with centre `x`. -/
theorem compl_le (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hν : 0 < ν) (hψ : Continuous ψ)
    {l : ℝ} {x : Plane} {K' : ℝ → Kernel Plane Plane}
    (h' : IsSquareKernel ν ψ (openSquare x l) K') {t : ℝ} (ht : 0 < t) :
    T t x (openSquare x l)ᶜ ≤ ENNReal.ofReal (1 - (K' t x univ).toReal) := by
  have hUm := (isOpen_openSquare x l).measurableSet
  have hfin : IsFiniteMeasure (T t x) := ⟨(h.le_one t ht.le x).trans_lt ENNReal.one_lt_top⟩
  have h1 : K' t x univ ≤ T t x (openSquare x l) := by
    rw [← measure_add_measure_compl hUm, h'.compl t ht x, add_zero]
    exact h.square_le H hν hψ h' ht x _
  have := h'.isFiniteMeasure t x
  rw [measure_compl hUm (measure_ne_top _ _), ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact tsub_le_tsub (h.le_one t ht.le x) h1

/-- No explosion, §12.1, proof of Lemma 12.3. -/
theorem mass_one (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt)
    (hν : 0 < ν) (hψ : IsSublinear ψ) {t : ℝ} (ht : 0 ≤ t) (x : Plane) : T t x univ = 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [h.zero, Kernel.id_apply]
  obtain ⟨M, β, hβ0, hβ1, hψ⟩ := hψ
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (hψ.2 0)
    simpa using this
  refine le_antisymm (h.le_one t ht.le x) ?_
  obtain ⟨j, hj⟩ := exists_nat_gt (β / (2 * (1 - β)))
  have hβ' : 0 < 2 * (1 - β) := by linarith
  have hj' : β < 2 * (1 - β) * j := by
    rw [div_lt_iff₀ hβ'] at hj
    linarith
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp only [Nat.cast_zero, mul_zero] at hj'
      linarith
    · exact h
  obtain ⟨C, hC, hdef⟩ := centre_deficit H hE hj1
  set D : ℝ := 2 * M * (3 + ‖x‖) with hD
  have hD0 : 0 ≤ D := by positivity
  -- the bound for the square of half side `L`
  have key : ∀ L : ℝ, 1 ≤ L → ENNReal.ofReal (1 - C * ((1 + D / ν) * ((ν + D) ^ 2 * t / ν) ^ j) *
      L ^ (-(2 * (1 - β) * j - β))) ≤ T t x univ := by
    intro L hL
    have hL0 : 0 < L := by linarith
    obtain ⟨K', hK'⟩ := exists_squareKernel H hν hψ.1 (show 0 < 2 * L by linarith) x
    have hosc : ∀ y ∈ openSquare x (2 * L), ∀ y' ∈ openSquare x (2 * L),
        |ψ y - ψ y'| ≤ D * L ^ β := by
      intro y hy y' hy'
      refine (osc_le hβ0 hψ x hL0 y hy y' hy').trans ?_
      have h1 : 1 + ‖x‖ + 2 * L ≤ (3 + ‖x‖) * L := by nlinarith [norm_nonneg x]
      have h2 : (1 + ‖x‖ + 2 * L) ^ β ≤ (3 + ‖x‖) * L ^ β := by
        calc (1 + ‖x‖ + 2 * L) ^ β ≤ ((3 + ‖x‖) * L) ^ β := by gcongr
          _ = (3 + ‖x‖) ^ β * L ^ β := Real.mul_rpow (by positivity) hL0.le
          _ ≤ (3 + ‖x‖) ^ (1 : ℝ) * L ^ β := by
              gcongr
              linarith [norm_nonneg x]
          _ = _ := by rw [Real.rpow_one]
      calc 2 * M * (1 + ‖x‖ + 2 * L) ^ β ≤ 2 * M * ((3 + ‖x‖) * L ^ β) := by gcongr
        _ = _ := by rw [hD]; ring
    have h1 := hdef ν _ L t ψ x K' hν hL0 ht hψ.1 hosc hK'
    have h2 := h.square_le H hν hψ.1 hK' ht x univ
    refine le_trans ?_ h2
    have := hK'.isFiniteMeasure t x
    rw [← ENNReal.ofReal_toReal (measure_ne_top (K' t x) univ)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hLβ : 1 ≤ L ^ β := Real.one_le_rpow hL hβ0
    have h3 : 1 + D * L ^ β / ν ≤ (1 + D / ν) * L ^ β := by
      have : D * L ^ β / ν = D / ν * L ^ β := by ring
      rw [this]
      nlinarith
    have h4 : (ν + D * L ^ β) ^ 2 * t / (ν * L ^ 2) ≤
        (ν + D) ^ 2 * t / ν * L ^ (-(2 * (1 - β))) := by
      have e : L ^ (-(2 * (1 - β))) = (L ^ β) ^ 2 / L ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast,
          ← Real.rpow_sub hL0]
        congr 1
        push_cast
        ring
      have h5 : ν + D * L ^ β ≤ (ν + D) * L ^ β := by nlinarith
      rw [e]
      calc (ν + D * L ^ β) ^ 2 * t / (ν * L ^ 2) ≤ ((ν + D) * L ^ β) ^ 2 * t / (ν * L ^ 2) := by
            gcongr
        _ = _ := by field_simp
    have h6 : C * (1 + D * L ^ β / ν) * ((ν + D * L ^ β) ^ 2 * t / (ν * L ^ 2)) ^ j ≤
        C * ((1 + D / ν) * L ^ β) * ((ν + D) ^ 2 * t / ν * L ^ (-(2 * (1 - β)))) ^ j := by
      gcongr
    have e : C * ((1 + D / ν) * L ^ β) * ((ν + D) ^ 2 * t / ν * L ^ (-(2 * (1 - β)))) ^ j =
        C * ((1 + D / ν) * ((ν + D) ^ 2 * t / ν) ^ j) * L ^ (-(2 * (1 - β) * j - β)) := by
      have : L ^ (-(2 * (1 - β) * j - β)) = L ^ β * (L ^ (-(2 * (1 - β)))) ^ j := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
        congr 1
        ring
      rw [this, mul_pow]
      ring
    linarith
  have hlim : Tendsto (fun L : ℝ => ENNReal.ofReal (1 - C * ((1 + D / ν) *
      ((ν + D) ^ 2 * t / ν) ^ j) * L ^ (-(2 * (1 - β) * j - β)))) atTop (𝓝 1) := by
    have h1 := ((tendsto_rpow_neg_atTop (sub_pos.2 hj')).const_mul
      (C * ((1 + D / ν) * ((ν + D) ^ 2 * t / ν) ^ j))).const_sub 1
    rw [mul_zero, sub_zero] at h1
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
    rwa [ENNReal.ofReal_one] at h2
  exact le_of_tendsto hlim ((eventually_ge_atTop 1).mono key)

/-- The integrals converge. -/
theorem tendsto_integral (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hν : 0 < ν)
    (hψ : Continuous ψ) {t : ℝ} (ht : 0 < t) (x : Plane) {f : Plane → ℝ} (hf : BM f)
    (h0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun m => ∫ y, f y ∂(K m t x)) atTop (𝓝 (∫ y, f y ∂(T t x))) := by
  have hfin : IsFiniteMeasure (T t x) := ⟨(h.le_one t ht.le x).trans_lt ENNReal.one_lt_top⟩
  simp only [integral_eq_toReal hf.1 h0]
  refine (ENNReal.tendsto_toReal ?_).comp ?_
  · have := ((hf.integrable (T t x)).lintegral_lt_top).ne
    exact this
  · rw [h.lintegral_eq H hν hψ ht x hf.1.ennreal_ofReal]
    exact tendsto_atTop_iSup fun a b hab =>
      lintegral_mono' (Measure.le_iff'.2 fun A => h.mono H hν hψ ht x A hab) le_rfl

/-- The strong Feller property, jointly in time and space. -/
theorem feller (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt)
    (hν : 0 < ν) (hψ : IsSublinear ψ) {f : Plane → ℝ} (hf : BM f) :
    ContinuousOn (fun q : ℝ × Plane => ∫ y, f y ∂(T q.1 q.2)) (Ioi 0 ×ˢ univ) := by
  have hψc : Continuous ψ := by
    obtain ⟨M, β, -, -, h⟩ := hψ
    exact h.1
  have hP : ∀ t, 0 < t → ∀ x, IsProbabilityMeasure (T t x) := fun t ht x =>
    ⟨h.mass_one H hE hν hψ ht.le x⟩
  -- lower semicontinuity
  have hlsc : ∀ g : Plane → ℝ, BM g → (∀ x, 0 ≤ g x) → ∀ q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Plane),
      ∀ a, a < ∫ y, g y ∂(T q.1 q.2) →
      ∀ᶠ r in 𝓝[Ioi (0 : ℝ) ×ˢ univ] q, a < ∫ y, g y ∂(T r.1 r.2) := by
    rintro g hg h0 ⟨t, x⟩ ⟨ht, -⟩ a ha
    obtain ⟨n, hn⟩ := exists_mem_square x
    obtain ⟨m, hm, hmn⟩ := (((h.tendsto_integral H hν hψc ht x hg h0).eventually_const_lt ha).and
      (eventually_ge_atTop n)).exists
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ openSquare 0 (2 * ((m : ℝ) + 1))) :=
      isOpen_Ioi.prod (isOpen_openSquare _ _)
    have hmem : (t, x) ∈ Ioi (0 : ℝ) ×ˢ openSquare 0 (2 * ((m : ℝ) + 1)) := ⟨ht, hn m hmn⟩
    have hc := ((h.square m).continuousOn g hg).continuousAt (hopen.mem_nhds hmem)
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hc.eventually_const_lt hm, hopen.mem_nhds hmem] with r hr hr'
    have := hP r.1 hr'.1 r.2
    exact hr.trans_le (integral_mono_measure (h.kernel_le m hr'.1 r.2) (ae_of_all _ h0)
      (hg.integrable _))
  -- functions with values in `[0, C]`
  have hpos : ∀ g : Plane → ℝ, BM g → (∀ x, 0 ≤ g x) →
      ContinuousOn (fun q : ℝ × Plane => ∫ y, g y ∂(T q.1 q.2)) (Ioi 0 ×ˢ univ) := by
    intro g hg h0 q hq
    obtain ⟨C, hC⟩ := hg.2
    have hg' : BM fun x => C + (-1) * g x := (BM.const C).add_mul hg (-1)
    have h0' : ∀ x, 0 ≤ C + (-1) * g x := fun x => by linarith [(le_abs_self _).trans (hC x)]
    have e : ∀ r ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Plane), ∫ y, (C + (-1) * g y) ∂(T r.1 r.2) =
        C - ∫ y, g y ∂(T r.1 r.2) := by
      intro r hr
      have := hP r.1 hr.1 r.2
      rw [integral_add (integrable_const _) ((hg.integrable _).const_mul _), integral_const_mul]
      simp [sub_eq_add_neg]
    refine tendsto_order.2 ⟨fun a ha => hlsc g hg h0 q hq a ha, fun a ha => ?_⟩
    have := hlsc _ hg' h0' q hq (C - a) (by rw [e q hq]; linarith)
    filter_upwards [this, self_mem_nhdsWithin] with r hr hr'
    rw [e r hr'] at hr
    linarith
  obtain ⟨C, hC⟩ := hf.2
  have hf' : BM fun x => C + 1 * f x := (BM.const C).add_mul hf 1
  have h1 := hpos _ hf' fun x => by linarith [(neg_abs_le (f x)), hC x]
  refine (h1.sub (continuousOn_const (c := C))).congr fun r hr => ?_
  have := hP r.1 hr.1 r.2
  simp only [one_mul, Pi.sub_apply]
  rw [integral_add (integrable_const _) (hf.integrable _)]
  simp

/-- The limit (12.5). -/
theorem isSquareLimit (h : IsExhaustion ν ψ K T) (H : SquareFacts) (hν : 0 < ν)
    (hψ : Continuous ψ) : IsSquareLimit ν ψ (fun t : ℝ≥0 => T t) := by
  intro f hf h01 u hu t ht x
  have hb : BM f := ⟨hf, 1, fun x => by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2⟩
  refine (h.tendsto_integral H hν hψ (show (0 : ℝ) < t from ht) x hb fun x => (h01 x).1).congr' ?_
  obtain ⟨n, hn⟩ := exists_mem_square x
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (h.square m).eq_of_evolution H hν hψ hb (hu m).1 (hu m).2 ht (hn m hm)

end IsExhaustion

end PlanarASD.Whole
