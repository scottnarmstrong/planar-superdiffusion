module

public import PlanarASD.Proofs.Barrier.AssemblyLower
public import PlanarASD.Statements.Section3.Moments
public import PlanarASD.Statements.Field.Stream
public import PlanarASD.Statements.Field.Shells
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Lemma 8.2 from `AffineResponse`, §8.5: the second moment of `Z`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD

namespace BarrierAsm

/-- Cauchy-Schwarz for the sum over the scales, with weights. -/
theorem tsum_sqrt_sq_le (a : ℕ → ℝ≥0∞) (w : ℕ → ℝ≥0∞) (h0 : ∀ j, w j ≠ 0) (h1 : ∀ j, w j ≠ ∞) :
    (∑' j, a j ^ (1 / 2 : ℝ)) ^ 2 ≤ (∑' j, w j) * ∑' j, a j / w j := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℕ)
    Real.HolderConjugate.two_two (f := fun j => w j ^ (1 / 2 : ℝ))
    (g := fun j => (a j / w j) ^ (1 / 2 : ℝ)) (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable
  have e : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [lintegral_count, Pi.mul_apply, e] at h
  have h2 : ∀ j, a j ^ (1 / 2 : ℝ) = w j ^ (1 / 2 : ℝ) * (a j / w j) ^ (1 / 2 : ℝ) := fun j => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_div_cancel (h0 j) (h1 j)]
  simp only [← h2] at h
  calc _ ≤ _ := pow_le_pow_left' h 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast]
      simp only [Nat.cast_ofNat, e]

theorem continuous_coarseNorm (hC : InverseContinuous.Stmt) (z : Plane) {l ν : ℝ} (hl : 0 < l)
    (hν : 0 < ν) : Continuous fun f : C(Plane, ℝ) => coarseNorm (openSquare z l) ν f := by
  have h : Continuous (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  exact (h.comp (hC z l ν hl hν)).norm

/-- The function `c` depends on the law of the stream only. -/
theorem meanInv_congr (hS : StreamExists.Stmt) (hC : InverseContinuous.Stmt) {φ : Plane → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ψ : Ω → C(Plane, ℝ)} {ψ' : Ω' → C(Plane, ℝ)} (h : IsStream φ μ γ P ψ)
    (h' : IsStream φ μ γ P' ψ') {ν : ℝ} (hν : 0 < ν) :
    meanInv P (fun ω => ψ ω) ν = meanInv P' (fun ω => ψ' ω) ν := by
  have hl := (hS φ μ hφ hμ γ hγ).2 Ω Ω' P P' ψ ψ' h h'
  have hm : Measurable ψ := by obtain ⟨W, -, h⟩ := h; exact h.measurable
  have hm' : Measurable ψ' := by obtain ⟨W, -, h⟩ := h'; exact h.measurable
  have hc : Continuous fun f : C(Plane, ℝ) => (coarseInv (openSquare 0 1) ν f).trace :=
    (hC 0 1 ν one_pos hν).matrix_trace
  have e1 := integral_map (μ := P) hm.aemeasurable hc.aestronglyMeasurable
  have e2 := integral_map (μ := P') hm'.aemeasurable hc.aestronglyMeasurable
  rw [meanInv, meanInv, ← e1, ← e2, hl]

/-- The fourth moment of the oscillation on a square of side `l`, proof of Lemma 8.2. -/
theorem lintegral_osc_four (hH : StreamHolder.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) : ∃ K : ℝ, 0 < K ∧ EveryStream φ μ γ fun P ψ =>
      ∀ (z : Plane) (l : ℝ), 0 < l →
        ∫⁻ ω, ENNReal.ofReal (osc (ψ ω) (closedSquare z l) ^ 4) ∂P ≤
          ENNReal.ofReal (K * l ^ (4 * γ)) := by
  let b : ℝ := min γ (1 - γ) / 2
  have hm : 0 < min γ (1 - γ) := lt_min hγ.1 (by linarith [hγ.2])
  have hb : 0 < b := by positivity
  have hb1 : b + b ≤ γ := by have := min_le_left γ (1 - γ); simp only [b]; linarith
  have hb2 : γ ≤ 1 - b := by have := min_le_right γ (1 - γ); simp only [b]; linarith
  obtain ⟨c, C, hc, h⟩ := hH φ μ hφ hμ b hb
  refine ⟨32 / c ^ 2 * max C 1, by positivity, fun Ω _ P _ ψ hψ z l hl => ?_⟩
  obtain ⟨N, hN, hN1, hN2⟩ := h b γ le_rfl hb1 hb2 Ω P ψ hψ z l hl
  have key : ∀ᵐ ω ∂P, ENNReal.ofReal (osc (ψ ω) (closedSquare z l) ^ 4) ≤
      ENNReal.ofReal (32 / c ^ 2 * l ^ (4 * γ)) * ENNReal.ofReal (Real.exp (c * N ω ^ 2)) := by
    filter_upwards [hN1] with ω hω
    have hsub : closedSquare z l ⊆ Metric.closedBall z l := fun x hx => by
      rw [mem_closedBall_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_two]
      have h0 := hx 0
      have h1 := hx 1
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      exact ⟨hl.le, by nlinarith [abs_nonneg (x 0 - z 0), abs_nonneg (x 1 - z 1)]⟩
    have ho : osc (ψ ω) (closedSquare z l) ≤ 2 * |N ω| * l ^ γ := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hxy : ‖x - y‖ ≤ 2 * l := by
        have h1 := hsub hx
        have h2 := hsub hy
        rw [Metric.mem_closedBall] at h1 h2
        rw [← dist_eq_norm]
        linarith [dist_triangle_right x y z]
      have h2 : ‖x - y‖ ^ b ≤ 2 * l ^ b := by
        calc ‖x - y‖ ^ b ≤ (2 * l) ^ b := Real.rpow_le_rpow (norm_nonneg _) hxy hb.le
          _ = 2 ^ b * l ^ b := Real.mul_rpow (by norm_num) hl.le
          _ ≤ 2 ^ (1 : ℝ) * l ^ b := by
            gcongr
            · norm_num
            · linarith [hγ.2]
          _ = _ := by rw [Real.rpow_one]
      rw [Real.dist_eq]
      calc |ψ ω x - ψ ω y| ≤ N ω * l ^ (γ - b) * ‖x - y‖ ^ b := hω x (hsub hx) y (hsub hy)
        _ ≤ |N ω| * l ^ (γ - b) * (2 * l ^ b) := by
          gcongr
          exact le_abs_self _
        _ = 2 * |N ω| * (l ^ (γ - b) * l ^ b) := by ring
        _ = _ := by rw [← Real.rpow_add hl]; ring_nf
    have ho0 : 0 ≤ osc (ψ ω) (closedSquare z l) := Metric.diam_nonneg
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : (c * N ω ^ 2) ^ 2 / 2 ≤ Real.exp (c * N ω ^ 2) := by
      have := Real.quadratic_le_exp_of_nonneg (x := c * N ω ^ 2) (by positivity)
      have : 0 ≤ c * N ω ^ 2 := by positivity
      linarith
    calc osc (ψ ω) (closedSquare z l) ^ 4 ≤ (2 * |N ω| * l ^ γ) ^ 4 :=
          pow_le_pow_left₀ ho0 ho 4
      _ = 32 / c ^ 2 * l ^ (4 * γ) * ((c * N ω ^ 2) ^ 2 / 2) := by
          have e : l ^ (4 * γ) = (l ^ γ) ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; congr 1; push_cast; ring
          have e2 : |N ω| ^ 4 = N ω ^ 4 := by
            rw [show |N ω| ^ 4 = (|N ω| ^ 2) ^ 2 by ring, sq_abs]; ring
          rw [e, mul_pow, mul_pow, e2]; field_simp; ring
      _ ≤ _ := by gcongr
  calc _ ≤ _ := lintegral_mono_ae key
    _ = ENNReal.ofReal (32 / c ^ 2 * l ^ (4 * γ)) * ∫⁻ ω, ENNReal.ofReal
        (Real.exp (c * N ω ^ 2)) ∂P := lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal (32 / c ^ 2 * l ^ (4 * γ)) * ENNReal.ofReal (max C 1) := by
        gcongr
        exact hN2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- The mean of `(osc f)² |C_ν(S)|` for one square `S` of side `l`, proof of Lemma 8.2, with the
constant before the stream; `M` bounds `c` on `(0,1]`. -/
theorem lintegral_cell (hH : StreamHolder.Stmt) (hMo : Moments.Stmt) (hMm : MeanInvMonotone.Stmt)
    (hC : InverseContinuous.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (M : ℝ)
    (hM : 1 ≤ M) : ∃ K : ℝ, 0 < K ∧ EveryStream φ μ γ fun P ψ =>
      (∀ ν ∈ Ioc (0 : ℝ) 1, meanInv P (fun ω => ψ ω) ν ≤ M) → ∀ (z : Plane) (l ν : ℝ),
        IsTriadic l → l ≤ 1 → 0 < ν →
        ∫⁻ ω, ENNReal.ofReal (osc (ψ ω) (closedSquare z (5 * l)) ^ 2 *
          coarseNorm (openSquare z l) ν (ψ ω)) ∂P ≤ ENNReal.ofReal (K * l ^ γ) := by
  obtain ⟨K₁, hK₁, h1⟩ := lintegral_osc_four hH hφ hμ hγ
  obtain ⟨K₂, hK₂, h2⟩ := hMo φ μ hφ hμ γ hγ 2 (by norm_num)
  refine ⟨√(K₁ * 5 ^ (4 * γ)) * (K₂ * M), by positivity, fun Ω _ P _ ψ hψ hb z l ν hl hl1 hν => ?_⟩
  have hl0 : 0 < l := by obtain ⟨n, rfl⟩ := hl; positivity
  have hψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have hbd : ∀ y : ℝ, 0 < y → meanInv P (fun ω => ψ ω) y ≤ M := fun y hy => by
    rcases le_total y 1 with h | h
    · exact hb y ⟨hy, h⟩
    · exact ((hMm Ω P ψ hψm y hy).2.1.trans (inv_le_one_of_one_le₀ h)).trans hM
  have hO : Measurable fun ω => osc (ψ ω) (closedSquare z (5 * l)) :=
    (continuous_osc (isCompact_closedSquare z (5 * l))).measurable.comp hψm
  have hN : Measurable fun ω => coarseNorm (openSquare z l) ν (ψ ω) :=
    (continuous_coarseNorm hC z hl0 hν).measurable.comp hψm
  have hs := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (f := fun ω => ENNReal.ofReal (osc (ψ ω) (closedSquare z (5 * l)) ^ 2))
    (g := fun ω => ENNReal.ofReal (coarseNorm (openSquare z l) ν (ψ ω)))
    (hO.pow_const 2).ennreal_ofReal.aemeasurable hN.ennreal_ofReal.aemeasurable
  have hn0 : ∀ ω, 0 ≤ coarseNorm (openSquare z l) ν (ψ ω) := fun ω => norm_nonneg _
  have e1 : ∀ ω, ENNReal.ofReal (osc (ψ ω) (closedSquare z (5 * l)) ^ 2) ^ (2 : ℝ) =
      ENNReal.ofReal (osc (ψ ω) (closedSquare z (5 * l)) ^ 4) := fun ω => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (by positivity)]
    ring_nf
  have a1 : (∫⁻ ω, ENNReal.ofReal (osc (ψ ω) (closedSquare z (5 * l)) ^ 4) ∂P) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (√(K₁ * 5 ^ (4 * γ)) * l ^ (2 * γ)) := by
    calc _ ≤ ENNReal.ofReal (K₁ * (5 * l) ^ (4 * γ)) ^ (1 / 2 : ℝ) := by
          gcongr
          exact h1 Ω P ψ hψ z (5 * l) (by positivity)
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.mul_rpow (by norm_num) hl0.le, ← mul_assoc, Real.sqrt_mul (by positivity)]
          congr 2
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl0.le]; congr 1; ring
  have a2 : (∫⁻ ω, ENNReal.ofReal (coarseNorm (openSquare z l) ν (ψ ω)) ^ (2 : ℝ) ∂P) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (K₂ * M * l ^ (-γ)) := by
    have h := (h2 Ω P ψ hψ).2 ν hν z l hl hl1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hN.aestronglyMeasurable] at h
    simp only [Real.enorm_of_nonneg (hn0 _), ENNReal.toReal_ofReal (zero_le_two (α := ℝ))] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have := hbd (ν * l ^ (-γ)) (by positivity)
    calc _ ≤ K₂ * l ^ (-γ) * M := by gcongr
      _ = _ := by ring
  simp only [Pi.mul_apply, e1] at hs
  calc _ = ∫⁻ ω, ENNReal.ofReal (osc (ψ ω) (closedSquare z (5 * l)) ^ 2) *
        ENNReal.ofReal (coarseNorm (openSquare z l) ν (ψ ω)) ∂P :=
        lintegral_congr fun ω => ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := hs.trans (mul_le_mul' a1 a2)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : l ^ γ = l ^ (2 * γ) * l ^ (-γ) := by rw [← Real.rpow_add hl0]; congr 1; ring
      rw [this]; ring

/-- The terms of `Z`. -/
noncomputable def scaleTerm (ν : ℝ) (f : Plane → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑ k : Fin 2 → Fin (3 ^ (j + 1)), ENNReal.ofReal (((9 : ℝ) ^ (j + 1))⁻¹ *
    osc f (closedSquare (subCentre 0 1 (3 ^ (j + 1)) k) (5 / 3 ^ (j + 1))) ^ 2 *
    coarseNorm (cell 0 1 (j + 1) k) ν f)

theorem measurable_scaleTerm (hC : InverseContinuous.Stmt) {ν : ℝ} (hν : 0 < ν) (j : ℕ) :
    Measurable fun f : C(Plane, ℝ) => scaleTerm ν f j := by
  refine Finset.measurable_sum _ fun k _ => Measurable.ennreal_ofReal ?_
  refine (((continuous_osc (isCompact_closedSquare _ _)).measurable.pow_const 2).const_mul _).mul ?_
  exact (continuous_coarseNorm hC _ (by positivity) hν).measurable

end BarrierAsm

open BarrierAsm

/-- **Lemma 8.2**, §8.5. The law of the stream is determined by the model, and so one bound
of `c` serves all streams. -/
theorem BoundedBelow.proof_of (hA : AffineResponse.Stmt) (hS : StreamExists.Stmt)
    (hH : StreamHolder.Stmt) (hMo : Moments.Stmt) (hF : CoarseInvForm.Stmt)
    (hM : InverseMean.Stmt) (hMm : MeanInvMonotone.Stmt) (hC : InverseContinuous.Stmt) :
    BoundedBelow.Stmt := by
  intro φ μ _ hφ hμ γ hγ hbd
  obtain ⟨Ω₀, m₀, P₀, ψ₀, hP₀, hψ₀⟩ := (hS φ μ hφ hμ γ hγ).1
  obtain ⟨M, hbM⟩ := hbd Ω₀ P₀ ψ₀ hψ₀
  obtain ⟨K, hK, hcell⟩ := lintegral_cell hH hMo hMm hC hφ hμ hγ (max M 1) (le_max_right _ _)
  let q : ℝ := (3 : ℝ) ^ (-(γ / 2))
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hγ.1])
  let A : ℝ := 2 + (1 - q)⁻¹ * (K * (1 - q)⁻¹)
  have h1q : 0 < 1 - q := by linarith
  have hA0 : 0 < A := by positivity
  refine ⟨A⁻¹, by positivity, fun Ω _ P _ ψ hψ ν hν => ?_⟩
  have hψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have hb : ∀ ν ∈ Ioc (0 : ℝ) 1, meanInv P (fun ω => ψ ω) ν ≤ max M 1 := fun y hy => by
    rw [meanInv_congr hS hC hφ hμ hγ hψ hψ₀ hy.1]
    exact (hbM y hy).trans (le_max_left _ _)
  have hterm : ∀ j, ∫⁻ ω, scaleTerm ν (ψ ω) j ∂P ≤ ENNReal.ofReal (K * q ^ j * q ^ j) := by
    intro j
    have hl : (1 : ℝ) / 3 ^ (j + 1) = (3 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, one_div]
    have h9 : (0 : ℝ) < 9 ^ (j + 1) := by positivity
    have hle1 : (1 : ℝ) / 3 ^ (j + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    simp only [scaleTerm]
    rw [lintegral_finsetSum]
    swap
    · intro k _
      exact ((((continuous_osc (isCompact_closedSquare _ _)).measurable.pow_const 2).const_mul
        _).mul (continuous_coarseNorm hC _ (by positivity) hν.1).measurable).ennreal_ofReal.comp hψm
    have each : ∀ k : Fin 2 → Fin (3 ^ (j + 1)), ∫⁻ ω, ENNReal.ofReal (((9 : ℝ) ^ (j + 1))⁻¹ *
        osc (ψ ω) (closedSquare (subCentre 0 1 (3 ^ (j + 1)) k) (5 / 3 ^ (j + 1))) ^ 2 *
        coarseNorm (cell 0 1 (j + 1) k) ν (ψ ω)) ∂P ≤
        ENNReal.ofReal (((9 : ℝ) ^ (j + 1))⁻¹ * (K * (1 / 3 ^ (j + 1)) ^ γ)) := by
      intro k
      have h := hcell Ω P ψ hψ hb (subCentre 0 1 (3 ^ (j + 1)) k) (1 / 3 ^ (j + 1)) ν ⟨_, hl⟩
        hle1 hν.1
      rw [ENNReal.ofReal_mul (by positivity)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_one_div]
      rfl
    refine (Finset.sum_le_sum fun k _ => each k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (((3 ^ (j + 1)) ^ 2 : ℕ) : ℝ) = 9 ^ (j + 1) := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : ((1 : ℝ) / 3 ^ (j + 1)) ^ γ = q ^ (2 * (j + 1)) := by
      simp only [q]
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (-(γ / 2))), ← Real.rpow_mul (by norm_num), one_div,
        ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [e1, e2, ← mul_assoc, mul_inv_cancel₀ h9.ne', one_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [← pow_add]
    exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  -- the second moment of `Z`
  have hgeo : ∑' j : ℕ, ENNReal.ofReal (q ^ j) = ENNReal.ofReal (1 - q)⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      (summable_geometric_of_lt_one hq0.le hq1), tsum_geometric_of_lt_one hq0.le hq1]
  have hmt : ∀ j, Measurable fun ω => scaleTerm ν (ψ ω) j := fun j =>
    (measurable_scaleTerm hC hν.1 j).comp hψm
  have hZ : ∫⁻ ω, scaleSum 0 ν (ψ ω) ^ 2 ∂P ≤ ENNReal.ofReal ((1 - q)⁻¹ * (K * (1 - q)⁻¹)) := by
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (1 - q)⁻¹ *
          ∑' j, scaleTerm ν (ψ ω) j / ENNReal.ofReal (q ^ j) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← hgeo]
          exact tsum_sqrt_sq_le (scaleTerm ν (ψ ω)) _
            (fun j => (ENNReal.ofReal_pos.2 (by positivity)).ne') fun j => ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (1 - q)⁻¹ *
          ∑' j, (∫⁻ ω, scaleTerm ν (ψ ω) j ∂P) / ENNReal.ofReal (q ^ j) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_tsum fun j => ((hmt j).div_const _).aemeasurable]
          congr 1
          refine tsum_congr fun j => ?_
          simp only [div_eq_mul_inv]
          exact lintegral_mul_const _ (hmt j)
      _ ≤ ENNReal.ofReal (1 - q)⁻¹ * ∑' j, ENNReal.ofReal K * ENNReal.ofReal (q ^ j) := by
          gcongr with j
          refine ENNReal.div_le_of_le_mul ((hterm j).trans (le_of_eq ?_))
          rw [← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
          rw [ENNReal.tsum_mul_left, hgeo, ← ENNReal.ofReal_mul hK.le,
            ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨hX, hXc⟩ := lintegral_response hF hM hφ hμ hγ hψ 0 hν.1
  have hZm : Measurable fun ω => scaleSum 0 ν (ψ ω) :=
    Measurable.tsum fun j => (hmt j).pow_const _
  have key := measure_sq_le (κ := P) hX ((hZm.pow_const 2).const_add _).aemeasurable
    (Filter.Eventually.of_forall fun ω => hA 0 (ψ ω) ν hν.1)
  rw [measure_univ, one_pow, hXc, lintegral_add_left measurable_const] at key
  simp only [measure_univ, mul_one, lintegral_const] at key
  have hm := (hMm Ω P ψ hψm ν hν.1).1
  have key2 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (meanInv P (fun ω => ψ ω) ν * A) := by
    rw [ENNReal.ofReal_one, ENNReal.ofReal_mul hm.le]
    refine key.trans (mul_le_mul_right ?_ _)
    simp only [A]
    rw [ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith [hν.2])) hZ
  have key3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key2
  rw [inv_le_iff_one_le_mul₀ hA0]
  exact key3

end PlanarASD
