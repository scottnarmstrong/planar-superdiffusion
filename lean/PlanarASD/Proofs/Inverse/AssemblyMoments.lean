module

public import PlanarASD.Proofs.Inverse.AssemblyLaw
public import PlanarASD.Statements.Inverse.Moments
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Assembly of §5.2, first part: the `k`-th largest term (proof of Proposition 3.1), and the laws
of the norms of the matrices. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

open InverseAsm

/-- The first step of the proof of Proposition 3.1: a finite sum is at most `k` times the largest
term plus the number of terms times the `k`-th largest one. -/
theorem SumOfLargest.proof : SumOfLargest.Stmt := by
  classical
  intro ι _ k hk X
  set κ := kthLargest k X with hκ
  set T : Finset ι := Finset.univ.filter fun i => κ < X i with hT
  have hc : T.card ≤ k := by
    by_contra! h
    obtain ⟨S, hS, hSk⟩ := Finset.exists_subset_card_eq h.le
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image X hne
    have h1 : X i ≤ κ := by
      rw [hκ, kthLargest]
      exact (le_iInf₂ hmin).trans (le_iSup₂ (f := fun (T : Finset ι) (_ : T.card = k) =>
        ⨅ i ∈ T, X i) S hSk)
    exact absurd (Finset.mem_filter.1 (hS hi)).2 (not_lt.2 h1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun i => κ < X i]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ _i ∈ T, ⨆ i, X i := Finset.sum_le_sum fun i _ => le_iSup X i
      _ = T.card * ⨆ i, X i := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  · calc _ ≤ ∑ _i ∈ Finset.univ.filter fun i => ¬κ < X i, κ :=
          Finset.sum_le_sum fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2
      _ = (Finset.univ.filter fun i => ¬κ < X i).card * κ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact Finset.card_le_univ _

theorem measurable_kthLargest {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (k : ℕ)
    {X : ι → Ω → ℝ≥0∞} (hX : ∀ i, Measurable (X i)) :
    Measurable fun ω => kthLargest k fun i => X i ω := by
  unfold kthLargest
  exact .iSup fun T => .iSup fun _ => .iInf fun i => .iInf fun _ => hX i

/-- The moments of the `k`-th largest of finitely many variables, if `k` of them are rarely large at
the same time; proof of Proposition 3.1. -/
theorem KthLargestMoment.proof : KthLargestMoment.Stmt := by
  classical
  intro p hp ι _ k Ω _ P _ X hX h
  have p0 : 0 < p := by linarith
  set κ : Ω → ℝ≥0∞ := fun ω => kthLargest k fun i => X i ω with hκ
  have mκ : Measurable κ := measurable_kthLargest k hX
  set n : ℝ := (Fintype.card ι : ℝ) ^ k with hn
  have n0 : 0 ≤ n := by positivity
  have tail : ∀ τ : ℝ, 2 ≤ τ → P {ω | ENNReal.ofReal τ < κ ω} ≤
      ENNReal.ofReal (n * (2 / τ) ^ (2 * p)) := by
    intro τ hτ
    have h1 : {ω | ENNReal.ofReal τ < κ ω} ⊆
        ⋃ T ∈ (Finset.univ : Finset ι).powersetCard k, {ω | ∀ i ∈ T, ENNReal.ofReal τ < X i ω} := by
      intro ω hω
      simp only [mem_ofPred_eq, hκ, kthLargest, lt_iSup_iff] at hω
      obtain ⟨T, hT, h2⟩ := hω
      simp only [mem_iUnion]
      exact ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ T, hT⟩,
        fun i hi => h2.trans_le (iInf₂_le i hi)⟩
    refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun T hT => h T (Finset.mem_powersetCard.1 hT).2 τ hτ).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
      ENNReal.ofReal_mul n0]
    gcongr
    rw [hn, ← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact_mod_cast Nat.choose_le_pow _ _
  have fin : ∀ᵐ ω ∂P, κ ω ≠ ∞ := by
    have h1 : ∀ᶠ τ : ℝ in atTop, P {ω | κ ω = ∞} ≤ ENNReal.ofReal (n * (2 / τ) ^ (2 * p)) := by
      filter_upwards [eventually_ge_atTop 2] with τ hτ
      exact (measure_mono fun ω hω => by
        simp only [mem_ofPred_eq] at hω ⊢; rw [hω]; exact ENNReal.ofReal_lt_top).trans (tail τ hτ)
    have h2 : Tendsto (fun τ : ℝ => ENNReal.ofReal (n * (2 / τ) ^ (2 * p))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun τ : ℝ => (2 / τ) ^ (2 * p)) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id
        simpa [Real.zero_rpow (by positivity : 2 * p ≠ 0)] using
          this.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 2 * p))
      simpa using ENNReal.tendsto_ofReal (h3.const_mul n)
    have h4 : P {ω | κ ω = ∞} = 0 := le_antisymm (ge_of_tendsto h2 h1) zero_le
    rw [ae_iff]; simpa using h4
  have e1 : ∫⁻ ω, κ ω ^ p ∂P = ∫⁻ ω, ENNReal.ofReal ((κ ω).toReal ^ p) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [fin] with ω hω
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg p0.le, ENNReal.ofReal_toReal hω]
  rw [e1, lintegral_rpow_eq_lintegral_meas_lt_mul P
    (Eventually.of_forall fun ω => ENNReal.toReal_nonneg) mκ.ennreal_toReal.aemeasurable p0,
    ← Ioc_union_Ioi_eq_Ioi (zero_le_two (α := ℝ)),
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  have a1 : ∫⁻ t in Ioc (0 : ℝ) 2, P {ω | t < (κ ω).toReal} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (2 ^ p / p) := by
    have i1 : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioc 0 2) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
    have i2 : ∫ t in Ioc (0 : ℝ) 2, t ^ (p - 1) = 2 ^ p / p := by
      rw [← intervalIntegral.integral_of_le zero_le_two, integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow p0.ne']
    rw [← i2, ofReal_integral_eq_lintegral_ofReal i1 ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun t ht => Real.rpow_nonneg ht.1.le _))]
    refine lintegral_mono fun t => ?_
    calc _ ≤ 1 * ENNReal.ofReal (t ^ (p - 1)) := by gcongr; exact prob_le_one
      _ = _ := one_mul _
  have a2 : ∫⁻ t in Ioi (2 : ℝ), P {ω | t < (κ ω).toReal} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (n * (2 ^ p / p)) := by
    have i1 : IntegrableOn (fun t : ℝ => t ^ (-p - 1)) (Ioi 2) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) two_pos
    have i2 : ∫ t in Ioi (2 : ℝ), n * 2 ^ (2 * p) * t ^ (-p - 1) = n * (2 ^ p / p) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) two_pos]
      have : (2 : ℝ) ^ (2 * p) = 2 ^ p * 2 ^ p := by rw [← Real.rpow_add two_pos]; ring_nf
      rw [this, sub_add_cancel, Real.rpow_neg zero_le_two]
      field_simp
    rw [← i2, ofReal_integral_eq_lintegral_ofReal (i1.const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
        have : (0 : ℝ) < t := two_pos.trans ht
        positivity))]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have t0 : (0 : ℝ) < t := two_pos.trans ht
    have h1 : P {ω | t < (κ ω).toReal} ≤ ENNReal.ofReal (n * (2 / t) ^ (2 * p)) :=
      (measure_mono fun ω hω => by
        simp only [mem_ofPred_eq] at hω ⊢
        exact (ENNReal.ofReal_lt_ofReal_iff (t0.trans hω)).2 hω |>.trans_le
          ENNReal.ofReal_toReal_le).trans (tail t (le_of_lt ht))
    refine (mul_le_mul_left h1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e2 : t ^ (-p - 1) = (t ^ (2 * p))⁻¹ * t ^ (p - 1) := by
      rw [← Real.rpow_neg t0.le, ← Real.rpow_add t0]; congr 1; ring
    rw [Real.div_rpow zero_le_two t0.le, e2]; ring
  calc _ ≤ ENNReal.ofReal p * (ENNReal.ofReal (2 ^ p / p) + ENNReal.ofReal (n * (2 ^ p / p))) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul p0.le]
        congr 1; field_simp

namespace InverseAsm

theorem side_rpow (γ : ℝ) (m : ℕ) : (1 / (3 : ℝ) ^ m) ^ (-γ) = (3 : ℝ) ^ (γ * m) := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
  congr 1; ring

theorem isTriadic_side (m : ℕ) : IsTriadic (1 / (3 : ℝ) ^ m) := ⟨-m, by simp⟩

/-- The law of the norm in a square of side `l`. -/
theorem map_coarseNorm (hL : InverseLaw.Stmt) (hC : InverseContinuous.Stmt) {φ : Plane → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : Ω → C(Plane, ℝ)} (hψ : IsStream φ μ γ P ψ) (z : Plane) {l ν : ℝ} (hl : IsTriadic l)
    (hν : 0 < ν) : P.map (fun ω => coarseNorm (openSquare z l) ν (ψ ω)) =
      P.map fun ω => l ^ (-γ) * coarseNorm (openSquare 0 1) (ν * l ^ (-γ)) (ψ ω) := by
  have l0 : 0 < l := by obtain ⟨n, rfl⟩ := hl; positivity
  have ν0 : 0 < ν * l ^ (-γ) := by positivity
  have mψ : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  set N : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun C =>
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) C‖ with hN
  have mN : Measurable N := (continuous_norm_matrix).measurable
  have h1 := congrArg (Measure.map N) (hL φ μ hφ hμ γ hγ Ω P ψ hψ z 0 l ν hl hν)
  have m1 : Measurable fun ω => coarseInv (openSquare z l) ν (ψ ω) :=
    (hC z l ν l0 hν).measurable.comp mψ
  have m2 : Measurable fun ω =>
      l ^ (-γ) • coarseInv (openSquare 0 1) (ν * l ^ (-γ)) (ψ ω) :=
    (((hC 0 1 _ one_pos ν0).const_smul (l ^ (-γ))).measurable).comp mψ
  rw [Measure.map_map mN m1, Measure.map_map mN m2] at h1
  refine h1.trans (congrArg (Measure.map · P) (funext fun ω => ?_))
  simp only [Function.comp_apply, hN, map_smul, norm_smul, coarseNorm]
  rw [Real.norm_of_nonneg (by positivity)]

theorem measurable_coarseNorm (hC : InverseContinuous.Stmt) {Ω : Type*} [MeasurableSpace Ω]
    {ψ : Ω → C(Plane, ℝ)} (hψ : Measurable ψ) (z : Plane) {l ν : ℝ} (hl : 0 < l) (hν : 0 < ν) :
    Measurable fun ω => coarseNorm (openSquare z l) ν (ψ ω) :=
  (continuous_coarseNorm hC z hl hν).measurable.comp hψ

/-- `E[|C_y(Q)|] ≤ 2 c(y)`, proof of Proposition 3.1, with Markov's inequality. -/
theorem tail_unit (hF : CoarseInvForm.Stmt) (hC : InverseContinuous.Stmt) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (hψ : Measurable ψ) {y : ℝ} (hy : 0 < y) (h0 : 0 < meanInv P (fun ω => ψ ω) y) {τ : ℝ}
    (hτ : 0 < τ) :
    P {ω | τ * meanInv P (fun ω => ψ ω) y < coarseNorm (openSquare 0 1) y (ψ ω)} ≤
      ENNReal.ofReal (2 / τ) := by
  have hN := fun ω => CoarseNormBounds.proof_of hF 0 1 y one_pos hy (ψ ω)
    (ψ ω).continuous.continuousOn
  set c := meanInv P (fun ω => ψ ω) y with hc
  have mT : Measurable fun ω => (coarseInv (openSquare 0 1) y (ψ ω)).trace :=
    ((hC 0 1 y one_pos hy).matrix_trace.measurable).comp hψ
  have int : Integrable (fun ω => (coarseInv (openSquare 0 1) y (ψ ω)).trace) P :=
    Integrable.of_bound mT.aestronglyMeasurable (2 * y⁻¹) (Eventually.of_forall fun ω => by
      obtain ⟨a, b, -, c, d⟩ := hN ω
      rw [Real.norm_eq_abs, abs_of_pos (a.trans_le c)]; linarith)
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall fun ω => ((hN ω).1.trans_le (hN ω).2.2.2.1).le) int (τ * c)
  have h2 : ∫ ω, (coarseInv (openSquare 0 1) y (ψ ω)).trace ∂P = 2 * c := by
    rw [hc, meanInv]; ring
  rw [h2] at h1
  have h3 : P.real {ω | τ * c ≤ (coarseInv (openSquare 0 1) y (ψ ω)).trace} ≤ 2 / τ := by
    rw [le_div_iff₀ hτ]
    have : c * (P.real {ω | τ * c ≤ (coarseInv (openSquare 0 1) y (ψ ω)).trace} * τ) ≤ c * 2 := by
      linarith
    exact le_of_mul_le_mul_left this h0
  refine (measure_mono fun ω hω => ?_).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).2 h3)
  exact (le_of_lt hω).trans (hN ω).2.2.2.1

/-- The same in a square of side `3^{-m}`. -/
theorem tail_cell (hF : CoarseInvForm.Stmt) (hC : InverseContinuous.Stmt) (hL : InverseLaw.Stmt)
    (hM : MeanInvMonotone.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsStream φ μ γ P ψ) (z : Plane) (m : ℕ) {y : ℝ} (hy : 0 < y) {τ : ℝ} (hτ : 0 < τ) :
    P {ω | τ * ((3 : ℝ) ^ (γ * m) * meanInv P (fun ω => ψ ω) ((3 : ℝ) ^ (γ * m) * y)) <
      coarseNorm (openSquare z (1 / 3 ^ m)) y (ψ ω)} ≤ ENNReal.ofReal (2 / τ) := by
  have mψ : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  set N : ℝ := (3 : ℝ) ^ (γ * m) with hN
  have N0 : 0 < N := by positivity
  have y0 : 0 < N * y := by positivity
  set a := τ * (N * meanInv P (fun ω => ψ ω) (N * y)) with ha
  have h1 := map_coarseNorm hL hC hφ hμ hγ hψ z (isTriadic_side m) hy
  rw [side_rpow, ← hN, mul_comm y N] at h1
  have m1 := measurable_coarseNorm hC mψ z (side_pos one_pos m) hy
  have m2 := (measurable_coarseNorm hC mψ 0 one_pos y0).const_mul N
  have h2 := congrArg (fun κ : Measure ℝ => κ (Ioi a)) h1
  simp only [Measure.map_apply m1 measurableSet_Ioi, Measure.map_apply m2 measurableSet_Ioi] at h2
  refine (le_of_eq h2).trans (le_trans (measure_mono fun ω hω => ?_)
    (tail_unit hF hC mψ y0 (hM Ω P ψ mψ _ y0).1 hτ))
  simp only [mem_preimage, mem_Ioi, ha] at hω
  refine lt_of_mul_lt_mul_left ?_ N0.le
  calc _ = _ := by ring
    _ < _ := hω

end InverseAsm

end PlanarASD
