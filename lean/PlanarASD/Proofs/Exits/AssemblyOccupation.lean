module

public import PlanarASD.Proofs.Density.StreamTools
public import PlanarASD.Proofs.Exits.UnitsTools
public import PlanarASD.Proofs.Main.TheoremC
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Density.SmallBalls
public import PlanarASD.Statements.Exits.Spreading
public import PlanarASD.Statements.Main
public import PlanarASD.Statements.Section3.Motion
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The assembly of the bound (3.14) of Proposition 3.7, §13.6: from (13.36) and (13.37) for
`F ≥ 0`, from Proposition 12.10(i) for `F < 0`. Every hypothesis is a statement by name. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- The bound for large `T` and for the kernel of `StreamKernelExists`. -/
def OccupationLarge (φ : Plane → ℝ) (μ : Measure ℝ) (γ α ν ε : ℝ) : Prop :=
  ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧ EveryStream φ μ γ fun Pr ψ => ∀ K, IsStreamKernel ν K →
    ∀ T ρ : ℝ, T₀ ≤ T → 1 ≤ ρ →
      ∫⁻ ω, (∫⁻ s in Icc T (4 * T), K (ψ ω, 0) {X | ‖X s.toNNReal‖ ≤ ρ}) ∂Pr ≤
        ENNReal.ofReal (C * ρ ^ 2 * T ^ (1 - 2 / walkExponent γ α + ε))

/-- §13.6, proof of Proposition 3.7: bounded times cost only a constant. -/
theorem MotionOccupation.of_large (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hS : StreamSublinear.Stmt) (hD : DimensionGtOne.Stmt)
    (h : ForExponents fun φ μ γ α => ∀ ν ε : ℝ, 0 < ν → 0 < ε → OccupationLarge φ μ γ α ν ε) :
    MotionOccupation.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα ν ε hν hε
  obtain ⟨hz0, -⟩ := walkExponent_mem hγ (hD φ μ hφ hμ γ hγ α hα)
  obtain ⟨C, T₀, hC, hT₀, h⟩ := h φ μ hφ hμ γ hγ α hα ν ε hν hε
  obtain ⟨K, hK⟩ := hK ν hν
  have hKm := hK.isMarkovKernel
  set z := walkExponent γ α
  refine ⟨max C (3 * T₀ ^ (2 / z)), by positivity, fun Ω _ P _ ψ hψ T ρ hT hρ _ => ?_⟩
  have hB : MeasurableSet {x : Plane | ‖x‖ ≤ ρ} := measurableSet_le measurable_norm measurable_const
  refine ⟨fun ω => ∫⁻ s in Icc T (4 * T), K (ψ ω, 0) {X | ‖X s.toNNReal‖ ≤ ρ},
    (measurable_streamProb (K := K) hψ.measurable hB 0).lintegral_prod_right', ?_, ?_⟩
  · filter_upwards [hS φ μ hφ hμ γ hγ Ω P ψ hψ] with ω hω L hL
    rw [hU ν _ _ _ hν (ψ ω).continuous hL (hK.isDiffusion _ hω)]
    rfl
  have hT0 : 0 < T := by linarith
  rcases le_or_gt T₀ T with h1 | h1
  · refine (h Ω P ψ hψ K hK T ρ h1 hρ).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _
  · calc _ ≤ ∫⁻ _ : Ω, (∫⁻ _ in Icc T (4 * T), (1 : ℝ≥0∞)) ∂P :=
          lintegral_mono fun ω => lintegral_mono fun s => prob_le_one
      _ = ENNReal.ofReal (3 * T) := by
          simp only [lintegral_const, measure_univ, mul_one, one_mul, Measure.restrict_apply_univ,
            Real.volume_Icc]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : T ^ (1 - 2 / z + ε) = T * (T ^ (2 / z))⁻¹ * T ^ ε := by
            rw [Real.rpow_add hT0, Real.rpow_sub hT0, Real.rpow_one, div_eq_mul_inv]
          have e2 : 1 ≤ T ^ ε := Real.one_le_rpow hT hε.le
          have e3 : T ^ (2 / z) ≤ T₀ ^ (2 / z) := by gcongr
          have e4 : 0 < T ^ (2 / z) := by positivity
          rw [e1]
          calc 3 * T = 3 * T ^ (2 / z) * 1 ^ 2 * (T * (T ^ (2 / z))⁻¹ * 1) := by field_simp
            _ ≤ max C (3 * T₀ ^ (2 / z)) * ρ ^ 2 * (T * (T ^ (2 / z))⁻¹ * T ^ ε) := by
              gcongr
              exact (mul_le_mul_of_nonneg_left e3 (by norm_num)).trans (le_max_right _ _)

/-- The bound for large `T` in the case `F < 0`, proof of Proposition 3.7. -/
theorem occupationLarge_neg (hS : StreamSublinear.Stmt) (hB : TheoremB.Stmt)
    (h : SmallBallsOccupation.Stmt) : ForExponents fun φ μ γ α => ∀ ν ε : ℝ, 0 < ν → 0 < ε →
      excess γ α < 0 → OccupationLarge φ μ γ α ν ε := by
  intro φ μ _ hφ hμ γ hγ α hα ν ε hν hε hF
  obtain ⟨C, hC, h⟩ := h φ μ hφ hμ γ hγ fun Ω _ P _ ψ hψ =>
    ((hB φ μ hφ hμ γ hγ α hα).2 Ω P ψ hψ).2.2.2 hF
  refine ⟨C, max 1 (ν ^ ((2 - γ) / γ)), hC, le_max_left _ _, fun Ω _ P _ ψ hψ K hK T ρ hT hρ => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hz : walkExponent γ α = 2 - γ := by rw [walkExponent, max_eq_right hF.le, add_zero]
  refine (h Ω P ψ hψ ν T ρ hν ((le_max_right _ _).trans hT) (by linarith)
    (fun ω => streamLaw K (ψ ω)) ?_).2.trans (ENNReal.ofReal_le_ofReal ?_)
  · filter_upwards [hS φ μ hφ hμ γ hγ Ω P ψ hψ] with ω hω using hK.isDiffusion _ hω
  · rw [hz]
    have e : T * (ρ / T ^ (1 / (2 - γ))) ^ 2 = ρ ^ 2 * T ^ (1 - 2 / (2 - γ)) := by
      rw [div_pow, ← Real.rpow_natCast (T ^ (1 / (2 - γ))), ← Real.rpow_mul hT0.le,
        Real.rpow_sub hT0, Real.rpow_one]
      rw [show 1 / (2 - γ) * ((2 : ℕ) : ℝ) = 2 / (2 - γ) by push_cast; ring]
      ring
    rw [mul_assoc, e, mul_assoc]
    gcongr
    linarith

/-- The bound for large `T` in the case `F ≥ 0`, §13.6. -/
theorem occupationLarge_nonneg (hS : StreamSublinear.Stmt) (hE : DiffusionDensity.Stmt)
    (hD : DimensionGtOne.Stmt) (hR : StreamRebase.Stmt) (hs : DiffusionScaling.Stmt)
    (h1 : MeanDensity.Stmt) (h2 : MeanNorm.Stmt) :
    ForExponents fun φ μ γ α => ∀ ν ε : ℝ, 0 < ν → 0 < ε →
      0 ≤ excess γ α → OccupationLarge φ μ γ α ν ε := by
  intro φ μ _ hφ hμ γ hγ α hα ν ε hν hε hF
  obtain ⟨hz0, hz2⟩ := walkExponent_mem hγ (hD φ μ hφ hμ γ hγ α hα)
  set rs := physicalScale γ ν with hrs
  have hrs0 : 0 < rs := physicalScale_pos γ ν
  set F := max (excess γ α) 0 with hFdef
  have hzdef : walkExponent γ α = 2 - γ + F := rfl
  set z := walkExponent γ α
  set δ := min (1 / 10) (z * ε / 10) with hδ
  have hδ0 : 0 < δ := by positivity
  have hrsF : 0 < rs ^ F := by positivity
  obtain ⟨C, n₀, hC, h2⟩ := h2 φ μ hφ hμ γ hγ α hα hF ν (3 ^ (-z) * rs ^ F / 2) (2 * rs ^ F) δ hν
    (by positivity) (by positivity) hδ0 (min_le_left _ _)
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, ∀ T, T₁ ≤ T → (3 : ℝ) ^ n₀ < T ^ (1 / z) :=
    eventually_atTop.1 ((tendsto_rpow_atTop (by positivity : 0 < 1 / z)).eventually_gt_atTop _)
  set A := C * rs ^ (-(10 * δ)) with hA
  refine ⟨3 * (Real.pi * (A * 3 ^ (10 * δ))), max 1 T₁, by positivity, le_max_left _ _,
    fun Ω _ P _ ψ hψ K hK T ρ hT hρ => ?_⟩
  have hKm := hK.isMarkovKernel
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hsub := hS φ μ hφ hμ γ hγ Ω P ψ hψ
  -- the scale
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (Real.one_le_rpow hT1 (by positivity : 0 ≤ 1 / z))
    (by norm_num : (1 : ℝ) < 3)
  have hn₀ : n₀ ≤ m + 1 := by
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
      ((hT₁ T ((le_max_right _ _).trans hT)).trans hm2)
    omega
  set n := m + 1 with hn
  set x : ℝ := (3 : ℝ) ^ n with hx
  have hx0 : 0 < x := by positivity
  have hx3 : x ≤ 3 * T ^ (1 / z) := by rw [hx, hn, pow_succ]; linarith
  have hQ : ∀ᵐ ω ∂P, IsDiffusion ν (ψ ω) (streamLaw K (ψ ω)) := by
    filter_upwards [hsub] with ω hω using hK.isDiffusion _ hω
  have hvp : unitVisc γ ν n = ν * x ^ (-γ) := rfl
  have hstr : IsStream φ μ γ P fun ω => rebase γ 0 x (ψ ω) := by
    have := (hR φ μ hφ hμ γ hγ Ω P ψ hψ).1 0 (n : ℤ)
    simpa only [zpow_natCast] using this
  have hQ' : ∀ᵐ ω ∂P, IsDiffusion (unitVisc γ ν n) (rebase γ 0 x (ψ ω))
      (rebaseLaw γ 0 x (streamLaw K (ψ ω))) := by
    filter_upwards [hQ] with ω hω using hω.rebase hs hν hx0 0
  obtain ⟨p, hp⟩ := exists_particleFamily hE (unitVisc_pos γ hν n)
    (hS φ μ hφ hμ γ hγ Ω P _ hstr) hQ'
  have hH := pow_eq_unitTime γ α ν n
  have hxa : 0 < x ^ (2 - γ) := by positivity
  have hrange := time_in_units (a := 2 - γ) (b := F) (t := T) (x := x) hz0 hT0 hm2.le hx3
  -- one time
  have key : ∀ s ∈ Icc T (4 * T), ∫⁻ ω, K (ψ ω, 0) {X | ‖X s.toNNReal‖ ≤ ρ} ∂P ≤
      ENNReal.ofReal (Real.pi * (A * 3 ^ (10 * δ)) * ρ ^ 2 * T ^ (-(2 / z) + ε)) := by
    intro s hs
    have hs0 : 0 < s := hT0.trans_le hs.1
    set s' := s / x ^ (2 - γ) with hs'
    have hs'0 : 0 < s' := by positivity
    have hm : MeasurableSet {X : Path | X s'.toNNReal ∈ Metric.closedBall (0 : Plane) (ρ / x)} :=
      (measurable_eval_path _) Metric.isClosed_closedBall.measurableSet
    have e : ∀ ω, K (ψ ω, 0) {X | ‖X s.toNNReal‖ ≤ ρ} = rebaseLaw γ 0 x (streamLaw K (ψ ω)) 0
        {X | X s'.toNNReal ∈ Metric.closedBall 0 (ρ / x)} := by
      intro ω
      rw [rebaseLaw_zero 0 x _ hm]
      change _ = K (ψ ω, 0) _
      congr 1
      ext X
      simp only [mem_preimage, mem_ofPred_eq, rebasePath_apply, mem_closedBall_zero_iff]
      rw [sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hx0.le, inv_mul_eq_div,
        div_le_div_iff_of_pos_right hx0, ← Real.toNNReal_mul hxa.le]
      rw [show x ^ (2 - γ) * s' = s by rw [hs']; field_simp]
    simp only [e]
    refine (h1 φ μ hφ hμ γ hγ Ω P _ hstr _ (unitVisc_pos γ hν n) _ p hp s'.toNNReal _
      (Real.toNNReal_pos.2 hs'0) Metric.isClosed_closedBall.measurableSet).2.trans ?_
    rw [Real.coe_toNNReal _ hs'0.le]
    have a1 : T / x ^ (2 - γ) ≤ s' := by rw [hs']; gcongr; exact hs.1
    have a2 : s' ≤ 4 * (T / x ^ (2 - γ)) := by
      rw [hs', ← mul_div_assoc]; gcongr; exact hs.2
    have hb := h2 Ω P ψ hψ n hn₀ _ p hp (s' / 2) (by
      have := hrange.1
      rw [hH] at this
      change 3 ^ (-z) * _ ≤ _ at this
      linarith) (by
      have := hrange.2
      rw [hH] at this
      linarith)
    refine (mul_le_mul_right hb _).trans ?_
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [unitScale_rpow]
    have b1 : x ^ (10 * δ) ≤ 3 ^ (10 * δ) * T ^ ε := by
      calc x ^ (10 * δ) ≤ (3 * T ^ (1 / z)) ^ (10 * δ) := by gcongr
        _ = 3 ^ (10 * δ) * T ^ (1 / z * (10 * δ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hT0.le]
        _ ≤ _ := by
            gcongr
            have : δ ≤ z * ε / 10 := min_le_right _ _
            rw [one_div_mul_eq_div, div_le_iff₀ hz0]
            linarith
    have b2 : (ρ / x) ^ 2 ≤ ρ ^ 2 * T ^ (-(2 / z)) := by
      rw [div_pow, div_eq_mul_inv]
      gcongr
      rw [show -(2 / z) = 1 / z * (-2) by ring, Real.rpow_mul hT0.le, Real.rpow_neg (by positivity),
        Real.rpow_two]
      gcongr
    calc (ρ / x) ^ 2 * Real.pi * (C * (x ^ (10 * δ) * rs ^ (-(10 * δ)))) ≤
          ρ ^ 2 * T ^ (-(2 / z)) * Real.pi * (C * (3 ^ (10 * δ) * T ^ ε * rs ^ (-(10 * δ)))) := by
          gcongr
      _ = _ := by rw [Real.rpow_add hT0, hA]; ring
  have hB : MeasurableSet {x : Plane | ‖x‖ ≤ ρ} := measurableSet_le measurable_norm measurable_const
  have hmeas : AEMeasurable (Function.uncurry fun (ω : Ω) (s : ℝ) =>
      K (ψ ω, 0) {X | ‖X s.toNNReal‖ ≤ ρ}) (P.prod (volume.restrict (Icc T (4 * T)))) :=
    (measurable_streamProb (K := K) hψ.measurable hB 0).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  refine (setLIntegral_mono' measurableSet_Icc key).trans ?_
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show 1 - 2 / z + ε = -(2 / z) + ε + 1 by ring, Real.rpow_add hT0 _ 1, Real.rpow_one]
  ring

/-- **Proposition 3.7, the occupation time**, §13.6. -/
theorem MotionOccupation.proof_of (hK : StreamKernelExists.Stmt) (hU : DiffusionUnique.Stmt)
    (hS : StreamSublinear.Stmt) (hE : DiffusionDensity.Stmt) (hD : DimensionGtOne.Stmt)
    (hR : StreamRebase.Stmt) (hs : DiffusionScaling.Stmt) (hB : TheoremB.Stmt)
    (h1 : MeanDensity.Stmt) (h2 : MeanNorm.Stmt) (h3 : SmallBallsOccupation.Stmt) :
    MotionOccupation.Stmt := by
  refine MotionOccupation.of_large hK hU hS hD ?_
  intro φ μ _ hφ hμ γ hγ α hα ν ε hν hε
  rcases lt_or_ge (excess γ α) 0 with h | h
  · exact occupationLarge_neg hS hB h3 φ μ hφ hμ γ hγ α hα ν ε hν hε h
  · exact occupationLarge_nonneg hS hE hD hR hs h1 h2 φ μ hφ hμ γ hγ α hα ν ε hν hε h

end PlanarASD
