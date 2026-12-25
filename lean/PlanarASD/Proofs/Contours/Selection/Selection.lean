module

public import PlanarASD.Statements.Contours.Selection
import PlanarASD.Proofs.Closing.Close2
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Inverse.AssemblyMoments
import PlanarASD.Proofs.PDE.Spaces.Response
import PlanarASD.Proofs.PDE.Spaces.Basic

/-!
# Solutions with a small dissipation

Proof of `Selection.Stmt` (Lemma 9.1).
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace Matrix

namespace PlanarASD

open InverseAsm

/-- The inequality of Paley and Zygmund together with that of Markov, proof of Lemma 9.1. -/
private theorem prob_middle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω)
    (hXi : Integrable X P) (hX2 : Integrable (fun ω => X ω ^ 2) P) (h1 : ∫ ω, X ω ∂P = 1)
    {K : ℝ} (hK : 0 < K) (h2 : ∫ ω, X ω ^ 2 ∂P ≤ K) :
    1 / (8 * K) ≤ P.real {ω | 1 / 2 ≤ X ω ∧ X ω ≤ 8 * K} := by
  set A := {ω | 1 / 2 ≤ X ω} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hXm
  have hind : Integrable (A.indicator fun _ => K) P := (integrable_const K).indicator hAm
  have hpz : 1 / (4 * K) ≤ P.real A := by
    have hle : ∀ ω, X ω ≤ 1 / 2 + X ω ^ 2 / (4 * K) + A.indicator (fun _ => K) ω := by
      intro ω
      have h3 : 0 ≤ X ω ^ 2 / (4 * K) := by positivity
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]
        have h4 : X ω ≤ X ω ^ 2 / (4 * K) + K := by
          rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (X ω - 2 * K)]
        linarith
      · rw [indicator_of_notMem h]
        have h4 : X ω < 1 / 2 := not_le.1 h
        linarith
    have hi1 : Integrable (fun ω => 1 / 2 + X ω ^ 2 / (4 * K)) P :=
      (integrable_const _).add (hX2.div_const _)
    have h5 : ∫ ω, X ω ∂P ≤ ∫ ω, (1 / 2 + X ω ^ 2 / (4 * K) + A.indicator (fun _ => K) ω) ∂P :=
      integral_mono hXi (hi1.add hind) hle
    rw [integral_add hi1 hind, integral_add (integrable_const _) (hX2.div_const _),
      integral_indicator_const _ hAm, integral_const, probReal_univ, one_smul,
      h1, smul_eq_mul] at h5
    have e5 : ∫ ω, X ω ^ 2 / (4 * K) ∂P = (∫ ω, X ω ^ 2 ∂P) / (4 * K) := integral_div _ _
    rw [e5] at h5
    have h6 : (∫ ω, X ω ^ 2 ∂P) / (4 * K) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set B := {ω | 8 * K < X ω} with hB
  have hmk : P.real B ≤ 1 / (8 * K) := by
    have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hX0) hXi (8 * K)
    rw [h1] at h3
    have h4 : P.real B ≤ P.real {ω | 8 * K ≤ X ω} :=
      measureReal_mono fun ω (hω : 8 * K < X ω) => hω.le
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ 8 * K by positivity)]
  have hsub : A ⊆ {ω | 1 / 2 ≤ X ω ∧ X ω ≤ 8 * K} ∪ B := fun ω hω => by
    by_cases h : X ω ≤ 8 * K
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr (not_le.1 h)
  have h7 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  have h8 : 1 / (4 * K) = 1 / (8 * K) + 1 / (8 * K) := by field_simp; ring
  linarith

/-- **Lemma 9.1**. -/
theorem Selection.proof : Selection.Stmt := by
  intro φ μ _ hφ hμ γ hγ b hb Ω _ P _ ψ hψ hunb z
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  have hb0 := hb.1
  have hb1 := hb.2
  have mψ : Measurable ψ := by
    obtain ⟨W, -, h⟩ := hψ
    exact h.measurable
  set c : ℝ → ℝ := meanInv P (fun ω => ψ ω) with hc
  have hmono := fun y hy => MeanInvMonotone.proof Ω P ψ mψ y hy
  have hcpos : ∀ y, 0 < y → 0 < c y := fun y hy => (hmono y hy).1
  have hcle : ∀ y, 0 < y → c y ≤ y⁻¹ := fun y hy => (hmono y hy).2.1
  -- the viscosities
  set V : ℕ → Set ℝ := fun j => (fun y => y ^ b * c y) '' Ici (1 / ((j : ℝ) + 1)) with hV
  set m : ℕ → ℝ := fun j => sSup (V j) with hm
  have hj0 : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hpow : ∀ y : ℝ, 0 < y → y ^ b * c y ≤ y ^ (b - 1) := fun y hy => by
    rw [Real.rpow_sub_one hy.ne', div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hcle y hy) (Real.rpow_nonneg hy.le _)
  have hVbdd : ∀ j, BddAbove (V j) := by
    intro j
    refine ⟨(1 / ((j : ℝ) + 1)) ^ (b - 1), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hpow y ((hj0 j).trans_le hy)).trans
      (Real.rpow_le_rpow_of_nonpos (hj0 j) hy (by linarith))
  have hVne : ∀ j, (V j).Nonempty := fun j => ⟨_, mem_image_of_mem _ self_mem_Ici⟩
  have hmpos : ∀ j, 0 < m j := fun j =>
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (hj0 j) _) (hcpos _ (hj0 j)))
      (le_csSup (hVbdd j) (mem_image_of_mem _ self_mem_Ici))
  have hchoose : ∀ j : ℕ, ∃ ν, 1 / ((j : ℝ) + 1) ≤ ν ∧ m j / 2 < ν ^ b * c ν := by
    intro j
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hVne j) (half_lt_self (hmpos j))
    exact ⟨y, hy, h⟩
  choose ν hνj hνm using hchoose
  have hν0 : ∀ j, 0 < ν j := fun j => (hj0 j).trans_le (hνj j)
  have hmtop : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have h1 : ∃ y ∈ Ioc (0 : ℝ) 1, M < y ^ b * c y := by
      by_contra h
      push Not at h
      exact hunb ⟨M, h⟩
    obtain ⟨y, hy, hM⟩ := h1
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hy.1]
      with j hj
    exact hM.le.trans (le_csSup (hVbdd j) (mem_image_of_mem _ hj))
  have hνlim : Tendsto ν atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => (m j / 2) ^ (1 - b)⁻¹) atTop atTop :=
      (tendsto_rpow_atTop (inv_pos.2 (by linarith : 0 < 1 - b))).comp
        (hmtop.atTop_div_const two_pos)
    refine squeeze_zero (fun j => (hν0 j).le) (fun j => ?_) (tendsto_inv_atTop_zero.comp h1)
    have h2 : m j / 2 ≤ (ν j)⁻¹ ^ (1 - b) := by
      refine (hνm j).le.trans ((hpow _ (hν0 j)).trans (le_of_eq ?_))
      rw [Real.inv_rpow (hν0 j).le, ← Real.rpow_neg (hν0 j).le, neg_sub]
    have h3 := Real.rpow_le_rpow (by linarith [hmpos j]) h2
      (inv_nonneg.2 (by linarith : 0 ≤ 1 - b))
    rw [Real.rpow_rpow_inv (inv_nonneg.2 (hν0 j).le) (by linarith : (1 - b) ≠ 0)] at h3
    change ν j ≤ ((m j / 2) ^ (1 - b)⁻¹)⁻¹
    exact (le_inv_comm₀ (Real.rpow_pos_of_pos (by linarith [hmpos j]) _) (hν0 j)).1 h3
  set cj : ℕ → ℝ := fun j => c (ν j) with hcj
  have hcj0 : ∀ j, 0 < cj j := fun j => hcpos _ (hν0 j)
  have hcjtop : Tendsto cj atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hmtop.atTop_div_const two_pos)
    filter_upwards [hνlim.eventually_le_const one_pos] with j hj
    refine (hνm j).le.trans ?_
    exact mul_le_of_le_one_left (hcj0 j).le (Real.rpow_le_one (hν0 j).le hj hb0)
  -- (9.2)
  have hnear : ∀ (j i : ℕ), c (ν j * (3 : ℝ) ^ (γ * i)) ≤ 2 * (3 : ℝ) ^ (-(γ * b * i)) * cj j := by
    intro j i
    set y := ν j * (3 : ℝ) ^ (γ * i) with hy
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (γ * i) := Real.one_le_rpow (by norm_num) (by positivity)
    have hy1 : ν j ≤ y := le_mul_of_one_le_right (hν0 j).le h3
    have hy0 : 0 < y := (hν0 j).trans_le hy1
    have h1 : y ^ b * c y ≤ m j :=
      le_csSup (hVbdd j) (mem_image_of_mem _ ((hνj j).trans hy1))
    have h2 : y ^ b = (ν j) ^ b * (3 : ℝ) ^ (γ * b * i) := by
      rw [hy, Real.mul_rpow (hν0 j).le (by positivity), ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    have h4 : (ν j) ^ b * ((3 : ℝ) ^ (γ * b * i) * c y) ≤ (ν j) ^ b * (2 * cj j) := by
      rw [← mul_assoc, ← h2]
      have h5 := hνm j
      have e : (ν j) ^ b * (2 * cj j) = 2 * ((ν j) ^ b * c (ν j)) := by rw [hcj]; ring
      rw [e]
      linarith
    have h6 := le_of_mul_le_mul_left h4 (Real.rpow_pos_of_pos (hν0 j) b)
    have h7 : (0 : ℝ) < (3 : ℝ) ^ (γ * b * i) := Real.rpow_pos_of_pos (by norm_num) _
    rw [Real.rpow_neg (by norm_num), mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ h7, mul_comm]
    exact h6
  -- the variables `X_j`
  set Q := openSquare z 1 with hQ
  set e₀ : Plane := EuclideanSpace.single 0 1 with he₀
  have he₀n : ‖e₀‖ = 1 := by simp [he₀]
  set X : ℕ → Ω → ℝ := fun j ω => (cj j)⁻¹ * coarseInv Q (ν j) (ψ ω) 0 0 with hX
  have hform : ∀ j ω, coarseInv Q (ν j) (ψ ω) 0 0 = responseForm Q (ν j) (ψ ω) e₀ ∧
      0 ≤ coarseInv Q (ν j) (ψ ω) 0 0 ∧
      coarseInv Q (ν j) (ψ ω) 0 0 ≤ coarseNorm Q (ν j) (ψ ω) := by
    intro j ω
    have hbd : MemLp (ψ ω) ∞ (volume.restrict Q) :=
      memLp_top_of_continuousOn (ψ ω).continuous.continuousOn
    obtain ⟨h1, h2, -⟩ := CoarseInvForm.proof z 1 one_pos (ν j) (hν0 j) (ψ ω) hbd
    have e : e₀.ofLp ⬝ᵥ (coarseInv Q (ν j) (ψ ω)).mulVec e₀.ofLp =
        coarseInv Q (ν j) (ψ ω) 0 0 := by
      simp [he₀, dotProduct, Matrix.mulVec]
    have h3 := h1 e₀
    rw [e] at h3
    refine ⟨h3, h2.posSemidef.diag_nonneg, ?_⟩
    have h4 := (CoarseNormBounds.proof z 1 (ν j) one_pos (hν0 j) (ψ ω)
      (ψ ω).continuous.continuousOn).2.2.1 e₀
    rw [he₀n, one_pow, mul_one] at h4
    exact h3.trans_le h4
  have hXm : ∀ j, Measurable (X j) := fun j => by
    have h1 := InverseContinuous.proof z 1 (ν j) one_pos (hν0 j)
    have h2 : Continuous fun f : C(Plane, ℝ) => coarseInv Q (ν j) f 0 0 :=
      (continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp h1)
    exact (h2.measurable.comp mψ).const_mul _
  have hX0 : ∀ j ω, 0 ≤ X j ω := fun j ω =>
    mul_nonneg (inv_nonneg.2 (hcj0 j).le) (hform j ω).2.1
  obtain ⟨C₂, hC₂, hmom⟩ := Moments.proof φ μ hφ hμ γ hγ 2 two_pos
  set K : ℝ := C₂ ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hmid : ∀ j, 1 / (8 * K) ≤ P.real {ω | 1 / 2 ≤ X j ω ∧ X j ω ≤ 8 * K} := by
    intro j
    obtain ⟨hint, hval⟩ := InverseMean.proof φ μ hφ hμ γ hγ Ω P ψ hψ z (ν j) (hν0 j) 0 0
    rw [ite_eq_left rfl] at hval
    have hXi : Integrable (X j) P := hint.const_mul _
    have h1 : ∫ ω, X j ω ∂P = 1 := by
      rw [integral_const_mul, hval]
      exact inv_mul_cancel₀ (hcj0 j).ne'
    have h2 := (hmom Ω P ψ hψ).2 (ν j) (hν0 j) z 1 ⟨0, (zpow_zero _).symm⟩ le_rfl
    rw [Real.one_rpow, mul_one, mul_one, ENNReal.ofReal_ofNat] at h2
    have hN : MemLp (fun ω => coarseNorm Q (ν j) (ψ ω)) 2 P := h2.trans_lt ENNReal.ofReal_lt_top
    have hXle : ∀ ω, X j ω ≤ (cj j)⁻¹ * coarseNorm Q (ν j) (ψ ω) := fun ω =>
      mul_le_mul_of_nonneg_left (hform j ω).2.2 (inv_nonneg.2 (hcj0 j).le)
    have hXL : MemLp (X j) 2 P := by
      refine (hN.const_mul (cj j)⁻¹).mono (hXm j).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (hX0 j ω), Real.norm_of_nonneg
        (mul_nonneg (inv_nonneg.2 (hcj0 j).le) (coarseNorm_nonneg _ _ _))]
      exact hXle ω
    have hN2 : ∫ ω, coarseNorm Q (ν j) (ψ ω) ^ 2 ∂P ≤ (C₂ * cj j) ^ 2 := by
      have h3 := hN.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
      rw [h3] at h2
      have h4 : (0 : ℝ) ≤ C₂ * cj j := mul_nonneg hC₂.le (hcj0 j).le
      rw [ENNReal.ofReal_le_ofReal_iff h4] at h2
      have e : (∫ ω, ‖coarseNorm Q (ν j) (ψ ω)‖ ^ (2 : ℝ≥0∞).toReal ∂P) =
          ∫ ω, coarseNorm Q (ν j) (ψ ω) ^ 2 ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [e, ENNReal.toReal_ofNat] at h2
      have h5 : 0 ≤ ∫ ω, coarseNorm Q (ν j) (ψ ω) ^ 2 ∂P :=
        integral_nonneg fun ω => sq_nonneg _
      have h6 := pow_le_pow_left₀ (Real.rpow_nonneg h5 _) h2 2
      rwa [← Real.rpow_mul_natCast h5, show ((2 : ℝ)⁻¹ * (2 : ℕ)) = 1 by norm_num,
        Real.rpow_one] at h6
    refine prob_middle (hXm j) (hX0 j) hXi hXL.integrable_sq h1 hK0 ?_
    have h7 : ∫ ω, X j ω ^ 2 ∂P ≤ ∫ ω, (cj j)⁻¹ ^ 2 * coarseNorm Q (ν j) (ψ ω) ^ 2 ∂P := by
      refine integral_mono hXL.integrable_sq (hN.integrable_sq.const_mul _) fun ω => ?_
      change X j ω ^ 2 ≤ (cj j)⁻¹ ^ 2 * coarseNorm Q (ν j) (ψ ω) ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hX0 j ω) (hXle ω) 2
    rw [integral_const_mul] at h7
    refine h7.trans ((mul_le_mul_of_nonneg_left hN2 (sq_nonneg _)).trans ?_)
    rw [← mul_pow, ← mul_assoc, mul_comm (cj j)⁻¹ C₂, mul_assoc,
      inv_mul_cancel₀ (hcj0 j).ne', mul_one, hK]
    linarith
  -- the bounds in all squares
  set p₀ : ℝ := 1 / (8 * K) with hp₀
  have hp0 : 0 < p₀ := by positivity
  have hone : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun P ψ => ∀ (z : Plane) (ν : ℝ), 0 < ν →
      ∫⁻ ω, (⨆ (i : ℕ) (k : Fin 2 → Fin (3 ^ i)),
        ENNReal.ofReal (coarseNorm (cell z 1 i k) ν (ψ ω) /
          ((3 : ℝ) ^ ((γ + 1 / ((n : ℝ) + 1)) * i) *
            meanInv P (fun ω => ψ ω) (ν * (3 : ℝ) ^ (γ * i))))) ^ (1 : ℝ) ∂P ≤
        ENNReal.ofReal C := fun n =>
    OneConstant.proof φ μ hφ hμ γ hγ (1 / ((n : ℝ) + 1)) 1 (by positivity) one_pos
  choose Co hCo hbound using hone
  set R : ℕ → ℝ := fun n => Co n * 2 ^ (n + 2) / p₀ with hR
  have hR0 : ∀ n, 0 < R n := fun n => by
    have := hCo n
    positivity
  set T : ℕ → ℝ := fun n => 2 * R n with hT
  set Y : ℕ → ℕ → Ω → ℝ≥0∞ := fun j n ω => ⨆ (i : ℕ) (k : Fin 2 → Fin (3 ^ i)),
    ENNReal.ofReal (coarseNorm (cell z 1 i k) (ν j) (ψ ω) /
      ((3 : ℝ) ^ ((γ + 1 / ((n : ℝ) + 1)) * i) * c (ν j * (3 : ℝ) ^ (γ * i)))) with hY
  have hYm : ∀ j n, Measurable (Y j n) := fun j n =>
    .iSup fun i => .iSup fun k => ((measurable_coarseNorm InverseContinuous.proof mψ _
      (InverseAsm.side_pos one_pos i) (hν0 j)).div_const _).ennreal_ofReal
  set A : ℕ → Set Ω := fun j => {ω | 1 / 2 ≤ X j ω ∧ X j ω ≤ 8 * K} \
    ⋃ n, {ω | ENNReal.ofReal (R n) < Y j n ω} with hA
  have hbadm : ∀ j, MeasurableSet (⋃ n, {ω | ENNReal.ofReal (R n) < Y j n ω}) := fun j =>
    .iUnion fun n => measurableSet_lt measurable_const (hYm j n)
  have hAm : ∀ j, MeasurableSet (A j) := fun j =>
    MeasurableSet.diff (MeasurableSet.inter (measurableSet_le measurable_const (hXm j))
      (measurableSet_le (hXm j) measurable_const)) (hbadm j)
  have hbad : ∀ j, P (⋃ n, {ω | ENNReal.ofReal (R n) < Y j n ω}) ≤ ENNReal.ofReal (p₀ / 2) := by
    intro j
    have h1 : ∀ n, P {ω | ENNReal.ofReal (R n) < Y j n ω} ≤
        ENNReal.ofReal (p₀ / 4) * (2⁻¹ : ℝ≥0∞) ^ n := by
      intro n
      have h2 := hbound n Ω P ψ hψ z (ν j) (hν0 j)
      simp only [ENNReal.rpow_one] at h2
      have h3 : ENNReal.ofReal (R n) * P {ω | ENNReal.ofReal (R n) < Y j n ω} ≤
          ENNReal.ofReal (Co n) := by
        have h5 : {ω | ENNReal.ofReal (R n) < Y j n ω} ⊆ {ω | ENNReal.ofReal (R n) ≤ Y j n ω} :=
          fun ω (hω : ENNReal.ofReal (R n) < Y j n ω) => hω.le
        refine le_trans (mul_le_mul_right (measure_mono h5) _) ?_
        exact (mul_meas_ge_le_lintegral (hYm j n) _).trans h2
      have h4 : ENNReal.ofReal (R n) * (ENNReal.ofReal (p₀ / 4) * (2⁻¹ : ℝ≥0∞) ^ n) =
          ENNReal.ofReal (Co n) := by
        have e : (2⁻¹ : ℝ≥0∞) ^ n = ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) := by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat]
        rw [e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hR0 n).le]
        congr 1
        rw [hR]
        simp only
        rw [inv_pow, pow_add]
        field_simp
        ring
      rw [← h4] at h3
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (hR0 n)).ne'
        ENNReal.ofReal_ne_top).1 h3
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hPA : ∀ j, ENNReal.ofReal (p₀ / 2) ≤ P (A j) := by
    intro j
    have h1 : ENNReal.ofReal p₀ ≤ P {ω | 1 / 2 ≤ X j ω ∧ X j ω ≤ 8 * K} := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hmid j)
    have h2 : P {ω | 1 / 2 ≤ X j ω ∧ X j ω ≤ 8 * K} ≤
        P (A j) + ENNReal.ofReal (p₀ / 2) := by
      refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
        (add_le_add le_rfl (hbad j)))
      by_cases h : ω ∈ ⋃ n, {ω | ENNReal.ofReal (R n) < Y j n ω}
      · exact Or.inr h
      · exact Or.inl ⟨hω, h⟩
    have h3 := h1.trans h2
    have e : ENNReal.ofReal p₀ = ENNReal.ofReal (p₀ / 2) + ENNReal.ofReal (p₀ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [e] at h3
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3
  -- infinitely many `j`
  set E : Set Ω := ⋂ n : ℕ, ⋃ j ≥ n, A j with hE
  have hEm : MeasurableSet E := .iInter fun n => .iUnion fun j => .iUnion fun _ => hAm j
  have hPE : 0 < P E := by
    have h1 : ENNReal.ofReal (p₀ / 2) ≤ P E := by
      have hanti : Antitone fun n => ⋃ j ≥ n, A j := fun n n' h =>
        iUnion₂_subset fun j hj => subset_biUnion_of_mem (u := A) (show j ≥ n from h.trans hj)
      rw [hE, hanti.measure_iInter (fun n => (MeasurableSet.iUnion fun j =>
        .iUnion fun _ => hAm j).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
      exact le_iInf fun n => (hPA n).trans
        (measure_mono (subset_biUnion_of_mem (u := A) (show n ≥ n from le_rfl)))
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) h1
  -- the constants `N_s`
  have hNs : ∀ s : ℝ, ∃ N : ℝ, 0 < s → s < 1 - γ * (1 - b) / 2 →
      ∀ (j : ℕ) (ω : Ω), ω ∈ A j → ∀ (u : Plane → ℝ) (p : Plane → Plane),
        IsWeakSolution Q (ν j) (ψ ω) 0 u p → ∫ x in Q, u x = 0 →
        ν j * ∫ x in Q, ‖p x‖ ^ 2 ≤ (cj j)⁻¹ * X j ω →
        hsNormSq s Q u ≤ ENNReal.ofReal (N ^ 2) := by
    intro s
    by_cases hs : 0 < s ∧ s < 1 - γ * (1 - b) / 2
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
    have hgap : 0 < 2 * (1 - s) - γ * (1 - b) := by linarith [hs.2]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgap
    set σ := (γ * (1 - b) + 1 / ((n : ℝ) + 1)) / 2 with hσ
    have hγb : 0 ≤ γ * (1 - b) := mul_nonneg hγ0.le (by linarith)
    have hσ0 : 0 ≤ σ := by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      rw [hσ]; linarith
    have hσs : s < 1 - σ := by rw [hσ]; linarith
    obtain ⟨C, hC, hsob⟩ := SquaresToSobolev.proof σ s hσ0 (by linarith [hs.1]) hs.1 hσs
    have hT0 : 0 < T n := by rw [hT]; exact mul_pos two_pos (hR0 n)
    refine ⟨√(C * T n * (8 * K)), fun _ _ j ω hω u p hu hmean hdis => ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    set M := √(T n * cj j) with hM
    have hM2 : M ^ 2 = T n * cj j := Real.sq_sqrt (mul_nonneg hT0.le (hcj0 j).le)
    have hsq : ∀ (i : ℕ) (k : Fin 2 → Fin (3 ^ i)),
        coarseNorm (cell z 1 i k) (ν j) (ψ ω) ≤ M ^ 2 * (3 : ℝ) ^ (2 * σ * i) := by
      intro i k
      have h1 : Y j n ω ≤ ENNReal.ofReal (R n) := not_lt.1 fun h => hω.2 (mem_iUnion.2 ⟨n, h⟩)
      set D := (3 : ℝ) ^ ((γ + 1 / ((n : ℝ) + 1)) * i) * c (ν j * (3 : ℝ) ^ (γ * i)) with hD
      have h3 : (0 : ℝ) < (3 : ℝ) ^ (γ * i) := Real.rpow_pos_of_pos (by norm_num) _
      have hD0 : 0 < D := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (hcpos _ (mul_pos (hν0 j) h3))
      have h2 : ENNReal.ofReal (coarseNorm (cell z 1 i k) (ν j) (ψ ω) / D) ≤
          ENNReal.ofReal (R n) := le_trans (le_iSup₂ (f := fun i (k : Fin 2 → Fin (3 ^ i)) =>
            ENNReal.ofReal (coarseNorm (cell z 1 i k) (ν j) (ψ ω) /
              ((3 : ℝ) ^ ((γ + 1 / ((n : ℝ) + 1)) * i) * c (ν j * (3 : ℝ) ^ (γ * i))))) i k) h1
      rw [ENNReal.ofReal_le_ofReal_iff (hR0 n).le, div_le_iff₀ hD0] at h2
      refine h2.trans ?_
      have h4 : D ≤ (3 : ℝ) ^ ((γ + 1 / ((n : ℝ) + 1)) * i) *
          (2 * (3 : ℝ) ^ (-(γ * b * i)) * cj j) :=
        mul_le_mul_of_nonneg_left (hnear j i) (Real.rpow_nonneg (by norm_num) _)
      refine (mul_le_mul_of_nonneg_left h4 (hR0 n).le).trans (le_of_eq ?_)
      have e : (3 : ℝ) ^ (2 * σ * i) = (3 : ℝ) ^ ((γ + 1 / ((n : ℝ) + 1)) * i) *
          (3 : ℝ) ^ (-(γ * b * i)) := by
        rw [← Real.rpow_add (by norm_num), hσ]; congr 1; ring
      rw [hM2, e, hT]
      ring
    have h5 := hsob z (ν j) M (hν0 j) (Real.sqrt_nonneg _) (ψ ω) (ψ ω).continuous.continuousOn
      hsq u p hu
    have havg : ⨍ y in openSquare z 1, u y = 0 := by
      rw [setAverage_square z one_pos, hmean, smul_zero]
    simp only [havg, sub_zero] at h5
    refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hM2]
    have h6 : X j ω ≤ 8 * K := hω.1.2
    calc C * (T n * cj j) * (ν j * ∫ x in openSquare z 1, ‖p x‖ ^ 2)
        ≤ C * (T n * cj j) * ((cj j)⁻¹ * X j ω) :=
          mul_le_mul_of_nonneg_left hdis (mul_nonneg hC.le (mul_nonneg hT0.le (hcj0 j).le))
      _ = C * T n * X j ω := by
          have := (hcj0 j).ne'
          field_simp
      _ ≤ C * T n * (8 * K) := mul_le_mul_of_nonneg_left h6 (mul_nonneg hC.le hT0.le)
  choose N hN using hNs
  refine ⟨ν, fun j => 8 * K * (cj j)⁻¹, N, E, hν0, hνlim, ?_, hEm, hPE, fun ω hω => ?_⟩
  · have h := (tendsto_inv_atTop_zero.comp hcjtop).const_mul (8 * K)
    rwa [mul_zero] at h
  have hfreq : ∃ᶠ j in atTop, ω ∈ A j := by
    refine frequently_atTop.2 fun n => ?_
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 (mem_iInter.1 hω n)
    exact ⟨j, hj, h⟩
  refine hfreq.mono fun j hj => ?_
  -- the solution
  have hbd : MemLp (ψ ω) ∞ (volume.restrict Q) :=
    memLp_top_of_continuousOn (ψ ω).continuous.continuousOn
  obtain ⟨-, w, q, hw, hmeanq, hdisq⟩ := ResponseAttained.proof z 1 one_pos (ν j) (hν0 j) (ψ ω)
    hbd e₀
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_square z one_pos
  set k : ℝ := ⨍ x in openSquare z 1, w x with hk
  set d : ℝ := (cj j)⁻¹ with hd
  set u : Plane → ℝ := fun x => d * (w x - k) with hu
  set p : Plane → Plane := fun x => d • q x with hp
  have hH1 : IsH1 Q u p := by
    have h := (hw.toIsH1.sub (IsH1.const (U := Q) k)).const_smul d
    rw [sub_zero] at h
    exact h
  have hsol : IsWeakSolution Q (ν j) (ψ ω) 0 u p := by
    refine ⟨hH1, fun v r hv => ?_⟩
    have h1 := hw.eqn v r hv
    simp only [Pi.zero_apply, zero_mul, integral_zero] at h1 ⊢
    have e : ∀ x, ⟪flux (ν j) (ψ ω) p x, r x⟫ = d * ⟪flux (ν j) (ψ ω) q x, r x⟫ := fun x => by
      have h2 : flux (ν j) (ψ ω) p x = d • flux (ν j) (ψ ω) q x := by
        have h3 : rot (d • q x) = d • rot (q x) := by
          ext i; fin_cases i <;> simp [rot]
        simp only [flux, hp, h3, smul_add, smul_smul, mul_comm d]
      rw [h2, real_inner_smul_left]
    simp only [e, integral_const_mul]
    exact (congrArg (d * ·) h1).trans (mul_zero d)
  have hwi : Integrable w (volume.restrict Q) := hw.memLp.integrable one_le_two
  have hmean : ∫ x in Q, u x = 0 := by
    have h1 : ∫ x in Q, w x = k := by
      rw [hk, setAverage_square z one_pos]
      simp [hQ]
    simp only [hu]
    rw [integral_const_mul, integral_sub hwi (integrable_const _), integral_const, h1,
      measureReal_restrict_apply_univ, hQ, volume_real_openSquare z one_pos]
    simp
  have hqi : Integrable q (volume.restrict Q) := hw.gradMemLp.integrable one_le_two
  have hres : responseForm Q (ν j) (ψ ω) e₀ = coarseInv Q (ν j) (ψ ω) 0 0 := (hform j ω).1.symm
  have havg : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Plane → F),
      ⨍ x in openSquare z 1, f x = ∫ x in Q, f x := fun f => by
    rw [setAverage_square z one_pos]
    simp [hQ]
  have hslope : ∫ x in Q, p x 0 = X j ω := by
    have h1 : ∫ x in Q, q x 0 = ⟪e₀, ⨍ x in openSquare z 1, q x⟫ := by
      rw [havg, he₀, EuclideanSpace.inner_single_left, map_one, one_mul]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hqi
    have h2 : ∫ x in Q, p x 0 = d * ∫ x in Q, q x 0 := by
      rw [← integral_const_mul]
      rfl
    rw [h2, h1, hmeanq, hres]
  have hdis : ν j * ∫ x in Q, ‖p x‖ ^ 2 = d * X j ω := by
    have h1 : ∫ x in Q, ‖p x‖ ^ 2 = d ^ 2 * ∫ x in Q, ‖q x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : ν j * ∫ x in Q, ‖q x‖ ^ 2 = coarseInv Q (ν j) (ψ ω) 0 0 := by
      rw [← havg, hdisq, hres]
    have e : ν j * (d ^ 2 * ∫ x in Q, ‖q x‖ ^ 2) = d ^ 2 * (ν j * ∫ x in Q, ‖q x‖ ^ 2) := by
      ring
    rw [h1, e, h2, hX]
    ring
  refine ⟨u, p, hsol, hmean, ?_, ?_, fun s hs0 hs1 => ?_⟩
  · rw [hslope]; exact hj.1.1
  · change ν j * ∫ x in Q, ‖p x‖ ^ 2 ≤ 8 * K * (cj j)⁻¹
    rw [hdis, mul_comm (8 * K)]
    exact mul_le_mul_of_nonneg_left hj.1.2 (inv_nonneg.2 (hcj0 j).le)
  · exact hN s hs0 hs1 j ω hj u p hsol hmean hdis.le

end PlanarASD
