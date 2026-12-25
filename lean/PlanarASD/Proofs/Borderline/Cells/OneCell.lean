module

public import PlanarASD.Statements.Borderline.Depth
import PlanarASD.Proofs.Borderline.AssemblyLoss
import PlanarASD.Proofs.Borderline.Cells.GoodEvent
import PlanarASD.Proofs.Borderline.Cells.Law
import PlanarASD.Proofs.Borderline.Cells.LocalSup
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Inverse.AssemblyBasic

/-! # One cell is good with a large probability

Proof of `OneCell` (proof of Lemma 11.6). First `K` is chosen, by the mean oscillation, and then
`M`, by the second moments of `A[ψ + t H_Q]` at the points `t` of the grid. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace PlanarASD

namespace BCells

/-- The number of the points of the grid, proof of Lemma 11.6. -/
theorem card_grid {C₁ K M : ℝ} (hC : 0 < C₁) (hK : 1 ≤ K) (hM : 1 ≤ M) :
    ∃ s : Finset ℤ, (∀ m : ℤ, |m * ampStep C₁ K M| ≤ 2 → m ∈ s) ∧
      (∀ m ∈ s, |m * ampStep C₁ K M| ≤ 2) ∧ (s.card : ℝ) ≤ (10 * C₁ * K + 5) * M ^ 2 := by
  set x := 2 * C₁ * K * M ^ 2 with hx
  have x0 : 0 < x := by positivity
  set n := ⌈x⌉₊ with hn
  have n0 : 0 < n := Nat.ceil_pos.2 x0
  have n0' : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have hstep : ampStep C₁ K M = (n : ℝ)⁻¹ := rfl
  have key : ∀ m : ℤ, |m * ampStep C₁ K M| ≤ 2 ↔ m ∈ Finset.Icc (-(2 * n : ℤ)) (2 * n) := by
    intro m
    rw [hstep, ← div_eq_mul_inv, abs_div, abs_of_pos n0', div_le_iff₀ n0', Finset.mem_Icc, ← abs_le]
    exact_mod_cast Iff.rfl
  refine ⟨Finset.Icc (-(2 * n : ℤ)) (2 * n), fun m hm => (key m).1 hm, fun m hm => (key m).2 hm, ?_⟩
  have h1 : (Finset.Icc (-(2 * n : ℤ)) (2 * n)).card = 4 * n + 1 := by
    rw [Int.card_Icc]; omega
  have h2 : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one x0.le
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have h4 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  rw [h1]
  push_cast
  calc (4 * n + 1 : ℝ) ≤ 5 * (x + 1) := by linarith
    _ = 10 * C₁ * K * M ^ 2 + 5 * 1 := by rw [hx]; ring
    _ ≤ 10 * C₁ * K * M ^ 2 + 5 * M ^ 2 := by linarith
    _ = _ := by ring

/-- (11.19) fails with a small probability if `K` is large, proof of Lemma 11.6. -/
theorem exists_osc_bound {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ)
    (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ EveryStream φ μ γ fun P ψ => ∀ (j : ℕ) (k : Fin 2 → ℤ),
      P {ω | ¬ osc (ψ ω) (goodRing j k) < K * depthLen j ^ γ} ≤ ENNReal.ofReal η := by
  set b₀ : ℝ := min γ (1 - γ) with hb₀
  have hb₀0 : 0 < b₀ := lt_min hγ.1 (sub_pos.2 hγ.2)
  have hγb : γ ∈ Icc b₀ (1 - b₀) :=
    ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨C, hC⟩ := StreamOscMoments.proof φ μ hφ hμ b₀ hb₀0 1 one_pos
  set D := max C 0 * 10 ^ γ with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨D / η + 1, by linarith [div_nonneg D0 hη.le], ?_⟩
  intro Ω _ P _ ψ hψ j k
  have hl := depthLen_pos j
  set l := depthLen j with hldef
  set K := D / η + 1 with hK
  have K0 : 0 < K := by positivity
  have h1 := hC γ hγb Ω P ψ hψ (ringCentre j k) (10 * l) (by positivity)
  simp only [Real.rpow_one, one_mul] at h1
  have h2 : ∀ f : C(Plane, ℝ), osc f (goodRing j k) ≤
      osc f (closedSquare (ringCentre j k) (10 * l)) :=
    fun f => by
      refine Metric.diam_mono (image_mono fun x hx i => ?_)
        ((InverseAsm.isCompact_closedSquare _ _).image f.continuous).isBounded
      have h3 := PiLp.norm_apply_le (x - ringCentre j k) i
      rw [Real.norm_eq_abs] at h3
      have h4 : ‖x - ringCentre j k‖ ≤ 5 * l := hx.2
      calc |x i - ringCentre j k i| ≤ ‖x - ringCentre j k‖ := h3
        _ ≤ 10 * l / 2 := by linarith
  have hx : 0 < K * l ^ γ := by positivity
  have h5 : {ω | ¬ osc (ψ ω) (goodRing j k) < K * l ^ γ} ⊆ {ω | ENNReal.ofReal (K * l ^ γ) ≤
      ENNReal.ofReal (osc (ψ ω) (closedSquare (ringCentre j k) (10 * l)))} := fun ω hω =>
    ENNReal.ofReal_le_ofReal ((not_lt.1 hω).trans (h2 _))
  have ψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have hm : AEMeasurable (fun ω =>
      ENNReal.ofReal (osc (ψ ω) (closedSquare (ringCentre j k) (10 * l)))) P :=
    (ENNReal.measurable_ofReal.comp
      ((continuous_osc (InverseAsm.isCompact_closedSquare _ _)).measurable.comp ψm)).aemeasurable
  refine (measure_mono h5).trans ((meas_ge_le_lintegral_div hm
    (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right h1 _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos hx]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hx, Real.mul_rpow (by norm_num) hl.le]
  have h6 : D ≤ η * K := by rw [hK, mul_add, mul_div_cancel₀ _ hη.ne']; linarith
  have h7 : 0 < l ^ γ := by positivity
  calc C * (10 ^ γ * l ^ γ) ≤ max C 0 * (10 ^ γ * l ^ γ) := by gcongr; exact le_max_left _ _
    _ = D * l ^ γ := by rw [hD]; ring
    _ ≤ η * K * l ^ γ := by gcongr
    _ = _ := by ring

end BCells

open BCells

/-- Every cell is good with probability at least `1 - η`, proof of Lemma 11.6. -/
theorem OneCell.proof : OneCell.Stmt := by
  intro φ μ _ hφ hμ γ hγ χ N b hχ C₁ M₀ η hC₁ hη
  obtain ⟨K, hK, hosc⟩ := exists_osc_bound hφ hμ hγ (half_pos hη)
  obtain ⟨θ, CK, -, hCK, hlaw⟩ := LawChange.proof φ μ hφ hμ γ hγ χ N b hχ K hK
  obtain ⟨CA, hCA, hmom⟩ := exists_localSup_moment hφ hμ hγ b M₀
  -- the choice of `M`
  set E := CK * CA ^ (1 / 2 : ℝ) with hE
  have E0 : 0 < E := by positivity
  set R := (10 * C₁ * K + 5) * E with hR
  have R0 : 0 < R := by positivity
  set M := R / (η / 2) + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ R / (η / 2) := by positivity
    linarith
  refine ⟨K, M, hK, hM1, ?_⟩
  intro Ω _ P _ ψ hψ hmean ν hν j k
  have ψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  obtain ⟨ρ, -, hρ⟩ := hlaw j k
  set H := ringBump γ χ K j k with hH
  have h2 := hmom Ω P ψ hψ hmean ν hν j k
  have hAm := measurable_localSup (γ := γ) (b := b) (j := j) (k := k) hν
  -- the second moment at one amplitude
  have h3 : ∀ t : ℝ, |t| ≤ 2 →
      ∫⁻ ω, localSup γ b ν j k (ψ ω + t • H) ^ 2 ∂P ≤ ENNReal.ofReal E := fun t ht => by
    have h4 := ((hρ Ω P ψ hψ).2 (fun f => localSup γ b ν j k f ^ 2) (hAm.pow_const 2)
      fun f a => by simp only [localSup_add_const hν]).1 t ht
    refine h4.trans ?_
    have h5 : ∫⁻ ω, (localSup γ b ν j k (ψ ω) ^ 2) ^ 2 ∂P ≤ ENNReal.ofReal CA := by
      refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h2
      rw [← pow_mul, ← ENNReal.rpow_natCast]; norm_num
    rw [hE, ENNReal.ofReal_mul hCK.le, ← ENNReal.ofReal_rpow_of_pos hCA]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow h5 (by norm_num)) _
  have h4 : ∀ t : ℝ, |t| ≤ 2 → P {ω | ¬ HasCellBounds γ b M ν j k ⇑(ψ ω + t • H)} ≤
      ENNReal.ofReal (E / M ^ 4) := fun t ht => by
    have hsub : {ω | ¬ HasCellBounds γ b M ν j k ⇑(ψ ω + t • H)} ⊆
        {ω | ENNReal.ofReal (M ^ 4) ≤ localSup γ b ν j k (ψ ω + t • H) ^ 2} := fun ω hω => by
      have h5 := (not_le.1 fun h => hω (hasCellBounds_of_localSup h)).le
      have h6 := pow_le_pow_left' h5 2
      rw [← ENNReal.ofReal_pow (sq_nonneg M), ← pow_mul] at h6
      exact h6
    have hshift : Measurable fun ω => ψ ω + t • H :=
      (by fun_prop : Continuous fun f : C(Plane, ℝ) => f + t • H).measurable.comp ψm
    have hM4 : 0 < M ^ 4 := by positivity
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
      ((hAm.comp hshift).pow_const 2).aemeasurable (ENNReal.ofReal_pos.2 hM4).ne'
        ENNReal.ofReal_ne_top).trans ?_)
    rw [ENNReal.ofReal_div_of_pos hM4]
    exact ENNReal.div_le_div_right (h3 t ht) _
  -- all points of the grid
  obtain ⟨s, hs1, hs2, hs3⟩ := card_grid hC₁ hK hM1
  have h5 : {ω | ¬ IsGoodCell γ χ b C₁ K M ν j k (ψ ω)} ⊆
      {ω | ¬ osc (ψ ω) (goodRing j k) < K * depthLen j ^ γ} ∪
        ⋃ m ∈ s, {ω | ¬ HasCellBounds γ b M ν j k ⇑(ψ ω + (m * ampStep C₁ K M) • H)} := by
    intro ω hω
    by_contra h
    simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_not] at h
    exact hω ⟨h.1, fun m hm => h.2 m (hs1 m hm)⟩
  refine (measure_mono h5).trans ((measure_union_le _ _).trans ?_)
  have h6 : P (⋃ m ∈ s, {ω | ¬ HasCellBounds γ b M ν j k ⇑(ψ ω + (m * ampStep C₁ K M) • H)}) ≤
      ENNReal.ofReal (η / 2) := by
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun m hm => h4 _ (hs2 m hm)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have M0 : 0 < M := by linarith
    have h7 : R / M ^ 2 ≤ η / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h8 : R ≤ η / 2 * M := by
        rw [hM, mul_add, mul_div_cancel₀ _ (half_pos hη).ne']; linarith
      have h9 : M ≤ M ^ 2 := by nlinarith
      exact h8.trans (mul_le_mul_of_nonneg_left h9 (half_pos hη).le)
    calc (s.card : ℝ) * (E / M ^ 4) ≤ (10 * C₁ * K + 5) * M ^ 2 * (E / M ^ 4) := by gcongr
      _ = R / M ^ 2 := by rw [hR]; field_simp
      _ ≤ _ := h7
  calc _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        add_le_add (hosc Ω P ψ hψ j k) h6
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end PlanarASD
