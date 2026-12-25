module

public import PlanarASD.Statements.Insertion.Typical
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Field.AssemblyFields
import PlanarASD.Proofs.Gauss.Invariance.Symmetry
import PlanarASD.Proofs.Gauss.Kernels.FieldLaw
import PlanarASD.Proofs.Gauss.Kernels.HolderTail
import PlanarASD.Proofs.Gauss.Kernels.PartField
import PlanarASD.Proofs.Insertion.Sites.Fields
import PlanarASD.Proofs.Insertion.Sites.Shifts

/-! # The part that is replaced, at most radii (proof of Lemma 10.5)

Proof of `TypicalReplaced.Stmt`. The restriction of the noise to a disk is removed by symmetry: with
`Ψ = Y + Z`, where `Z` is independent of `Y` and symmetric, `E sup |Y| ≤ E sup |Ψ|`. Then the
shells sum `Ψ` is rescaled, and the disk of radius `2/λ` is covered by unit disks. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD.Sites

/-- `sup |f (y + R x)|` over `|x| ≤ 2`. -/
private noncomputable def supDisk (y : Plane) (R : ℝ) (f : C(Plane, ℝ)) : ℝ≥0∞ :=
  ⨆ x ∈ Metric.closedBall (0 : Plane) 2, ‖f (y + R • x)‖ₑ

private theorem measurable_supDisk (y : Plane) (R : ℝ) : Measurable (supDisk y R) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_biSup fun x _ => ?_
  exact ((continuous_eval_const (y + R • x)).enorm).lowerSemicontinuous

private theorem supDisk_add (y : Plane) (R : ℝ) (f g : C(Plane, ℝ)) :
    supDisk y R (f + g) ≤ supDisk y R f + supDisk y R g := by
  refine iSup₂_le fun x hx => ?_
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun x (_ : x ∈ Metric.closedBall (0 : Plane) 2) => ‖f (y + R • x)‖ₑ) x hx
  · exact le_iSup₂ (f := fun x (_ : x ∈ Metric.closedBall (0 : Plane) 2) => ‖g (y + R • x)‖ₑ) x hx

/-- **Symmetry in place of Jensen's inequality**, proof of Lemma 10.5, for a seminorm `S`. -/
private theorem lintegral_le_of_symm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z : Ω → C(Plane, ℝ)} (hY : Measurable Y) (hZ : Measurable Z)
    (hind : IndepFun Y Z P) (hsym : P.map (fun ω => -Z ω) = P.map Z) (S : C(Plane, ℝ) → ℝ≥0∞)
    (hS : Measurable S) (htri : ∀ f g, S (f + g) ≤ S f + S g) (htwo : ∀ f, S (f + f) = 2 * S f) :
    ∫⁻ ω, S (Y ω) ∂P ≤ ∫⁻ ω, S (Y ω + Z ω) ∂P := by
  have hn : Measurable fun ω => -Z ω := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact ((continuous_eval_const x).measurable.comp hZ).neg
  have hneg : Measurable fun f : C(Plane, ℝ) => -f := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact (continuous_eval_const x).measurable.neg
  have hlaw : P.map (fun ω => (Y ω, -Z ω)) = P.map fun ω => (Y ω, Z ω) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).1 hind
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hn.aemeasurable).1
      (hind.comp measurable_id hneg)
    rw [h1, h2, hsym]
  have hadd : Measurable fun q : C(Plane, ℝ) × C(Plane, ℝ) => S (q.1 + q.2) := by
    refine hS.comp ?_
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact ((continuous_eval_const x).measurable.comp measurable_fst).add
      ((continuous_eval_const x).measurable.comp measurable_snd)
  have he : ∫⁻ ω, S (Y ω + -Z ω) ∂P = ∫⁻ ω, S (Y ω + Z ω) ∂P := by
    have h1 := lintegral_map (μ := P) hadd (hY.prodMk hn)
    have h2 := lintegral_map (μ := P) hadd (hY.prodMk hZ)
    rw [hlaw, h2] at h1
    exact h1.symm
  have hpt : ∀ ω, 2 * S (Y ω) ≤ S (Y ω + Z ω) + S (Y ω + -Z ω) := by
    intro ω
    have e : (Y ω + Z ω) + (Y ω + -Z ω) = Y ω + Y ω := by abel
    rw [← htwo, ← e]
    exact htri _ _
  have h := lintegral_mono (μ := P) hpt
  have hm : Measurable fun ω => S (Y ω + Z ω) := hadd.comp (hY.prodMk hZ)
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hm, he, ← two_mul] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h

private theorem supDisk_two (y : Plane) (R : ℝ) (f : C(Plane, ℝ)) :
    supDisk y R (f + f) = 2 * supDisk y R f := by
  unfold supDisk
  simp only [ENNReal.mul_iSup]
  refine iSup_congr fun x => iSup_congr fun _ => ?_
  rw [ContinuousMap.add_apply, ← two_mul, enorm_mul]
  congr 1
  rw [← ofReal_norm, Real.norm_two, ENNReal.ofReal_ofNat]

/-- A maximum of variables with bounded `p`-th moments. -/
private theorem lintegral_le_of_moments {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ≥0∞} {I : Finset ι} {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i)) (hS : ∀ ω, ∃ i ∈ I, S ω ≤ X i ω) {p : ℕ} (hp : 1 ≤ p)
    {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t) (h : ∀ i ∈ I, ∫⁻ ω, X i ω ^ p ∂P ≤ ENNReal.ofReal M) :
    ∫⁻ ω, S ω ∂P ≤ ENNReal.ofReal (t + (t ^ (p - 1))⁻¹ * (I.card * M)) := by
  have hpt : ∀ ω, S ω ≤ ENNReal.ofReal t +
      ENNReal.ofReal (t ^ (p - 1))⁻¹ * ∑ i ∈ I, X i ω ^ p := by
    intro ω
    obtain ⟨i, hi, hSi⟩ := hS ω
    refine hSi.trans ?_
    rcases le_or_gt (X i ω) (ENNReal.ofReal t) with h1 | h1
    · exact h1.trans le_self_add
    refine le_trans ?_ le_add_self
    have h2 : X i ω * ENNReal.ofReal (t ^ (p - 1)) ≤ X i ω ^ p := by
      rw [ENNReal.ofReal_pow ht.le]
      refine (mul_le_mul_right (pow_le_pow_left' h1.le _) _).trans_eq ?_
      rw [← pow_succ']; congr 1; omega
    have h3 : ENNReal.ofReal (t ^ (p - 1)) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have h4 : X i ω ^ p ≤ ∑ j ∈ I, X j ω ^ p :=
      Finset.single_le_sum (f := fun j => X j ω ^ p) (fun _ _ => zero_le) hi
    rw [ENNReal.ofReal_inv_of_pos (by positivity), mul_comm,
      ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (.inl h3) (.inl ENNReal.ofReal_ne_top)).2 (h2.trans h4)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun i _ => (hX i).pow_const p,
    ENNReal.ofReal_add ht.le (by positivity), ENNReal.ofReal_mul (by positivity)]
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The unit disks with the centres `k + (1/2, 1/2)` cover the disk of radius `2/λ`. -/
private theorem exists_cover {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ I : Finset (ℤ × ℤ), (I.card : ℝ) ≤ 81 * (lam ^ 2)⁻¹ ∧ ∀ w : Plane, ‖w‖ ≤ 2 / lam →
      ∃ i ∈ I, ∃ v : Plane, ‖v‖ ≤ 1 ∧
        w = WithLp.toLp 2 ![(i.1 : ℝ) + 1 / 2, (i.2 : ℝ) + 1 / 2] + v := by
  set K : ℕ := ⌈2 / lam⌉₊ + 1 with hK
  refine ⟨Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K, ?_, fun w hw => ?_⟩
  · rw [Finset.card_product, Int.card_Icc]
    have e : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
    rw [e]
    have h1 : (K : ℝ) ≤ 2 / lam + 2 := by
      rw [hK]; push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 / lam by positivity)]
    have h2 : ((2 * K + 1 : ℕ) : ℝ) ≤ 9 / lam := by
      push_cast
      have h3 : (1 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
      have h4 : 9 / lam = 2 * (2 / lam) + 5 * (1 / lam) := by ring
      linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul h2 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    ring
  · have hc : ∀ i : Fin 2, |w i| ≤ 2 / lam := fun i =>
      (Real.norm_eq_abs (w i) ▸ PiLp.norm_apply_le w i).trans hw
    have hfl : ∀ i : Fin 2, -(K : ℤ) ≤ ⌊w i⌋ ∧ ⌊w i⌋ ≤ K := by
      intro i
      have h1 := abs_le.1 (hc i)
      have h2 : 2 / lam ≤ (⌈2 / lam⌉₊ : ℝ) := Nat.le_ceil _
      constructor
      · rw [Int.le_floor]; rw [hK]; push_cast; linarith
      · refine Int.floor_le_iff.2 ?_
        rw [hK]; push_cast; linarith
    refine ⟨(⌊w 0⌋, ⌊w 1⌋), ?_, w - WithLp.toLp 2 ![(⌊w 0⌋ : ℝ) + 1 / 2, (⌊w 1⌋ : ℝ) + 1 / 2], ?_,
      by abel⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨hfl 0, hfl 1⟩
    · rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
      have h : ∀ a : ℝ, ‖a - ((⌊a⌋ : ℝ) + 1 / 2)‖ ^ 2 ≤ 1 / 4 := by
        intro a
        have h1 := Int.floor_le a
        have h2 := Int.lt_floor_add_one a
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linarith [h (w 0), h (w 1)]

/-- The mean of `sup |Y_{y,R}|`, proof of Lemma 10.5. -/
private theorem exists_mean_bound {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam ρ₀ : ℝ), IsTriadic lam → lam ≤ 1 → ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P →
      ∀ (y : Plane) (R : ℝ), IsTriadic R → ∀ Y : Ω → C(Plane, ℝ),
      IsFieldOf (partKernel (replacedNoise lam ρ₀ y R) (shellKernel γ φ)) W P Y →
      ∫⁻ ω, ⨆ x ∈ Metric.closedBall (0 : Plane) 2, ‖Y ω (y + R • x)‖ₑ ∂P ≤
        ENNReal.ofReal (C * lam ^ (γ / 2) * R ^ γ) := by
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  set b := min (γ / 2) (1 - γ) with hb
  have hb0 : 0 < b := lt_min (by linarith) (by linarith)
  obtain ⟨c, C₀, hc, hHT⟩ := FieldHolderTail.proof φ μ hφ hμ b hb0
  obtain ⟨p, hp⟩ := exists_nat_ge (4 / γ + 1)
  have hp1 : 1 ≤ p := by
    have h1 : (0 : ℝ) < 4 / γ := by positivity
    have h2 : (1 : ℝ) ≤ p := by linarith
    exact_mod_cast h2
  have hpγ : 2 ≤ γ / 2 * p := by
    have h1 : 4 / γ ≤ p := by linarith
    rw [div_le_iff₀ hγ0] at h1
    linarith
  set M : ℝ := (1 + p.factorial / c ^ p) * max C₀ 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨1 + 81 * M, by positivity, fun lam ρ₀ hlam hlam1 Ω _ P _ W hW y R hR Y hY => ?_⟩
  obtain ⟨nl, rfl⟩ := hlam
  obtain ⟨m, rfl⟩ := hR
  set lam : ℝ := (3 : ℝ) ^ nl with hlamdef
  set R : ℝ := (3 : ℝ) ^ m with hRdef
  have hlam0 : 0 < lam := by positivity
  have hR0 : 0 < R := by positivity
  set n : ℤ := nl + m with hn
  have h3n : (3 : ℝ) ^ n = lam * R := by
    rw [hn, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  set D : Set NoisePoint := {q | physicalPoint q ∈ Metric.ball y ((2 - ρ₀ / 4) * R)} with hD
  have hDm : MeasurableSet D := by
    have h1 : Measurable (physicalPoint) := by
      unfold physicalPoint scale
      fun_prop
    exact h1 Metric.isOpen_ball.measurableSet
  have eY : replacedNoise lam ρ₀ y R = shells (Iic n) ∩ D := by
    ext q
    simp only [replacedNoise, shells, mem_ofPred_eq, mem_inter_iff, mem_Iic, hD]
    refine and_congr_left fun _ => ?_
    rw [← h3n, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)]
  rw [eY] at hY
  have hSm := measurableSet_shells (Iic n)
  obtain ⟨Ψ, hΨ⟩ := (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ _ hSm).2.2 n subset_rfl
  obtain ⟨Z, hZ⟩ := (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ _ (hSm.diff hDm)).2.2 n
    sdiff_subset
  have hsplit : ∀ᵐ ω ∂P, ∀ x, Ψ ω x = Y ω x + Z ω x := by
    refine field_add hW hΨ hY hZ fun x q => ?_
    simp only [partKernel]
    by_cases h1 : q ∈ shells (Iic n)
    · by_cases h2 : q ∈ D
      · rw [indicator_of_mem h1, indicator_of_mem (mem_inter h1 h2),
          indicator_of_notMem (fun h => h.2 h2), add_zero]
      · rw [indicator_of_mem h1, indicator_of_notMem (fun h => h2 h.2),
          indicator_of_mem (show q ∈ shells (Iic n) \ D from ⟨h1, h2⟩), zero_add]
    · rw [indicator_of_notMem h1, indicator_of_notMem (fun h => h1 h.1),
        indicator_of_notMem (fun h => h1 h.1), add_zero]
  have hind : IndepFun Y Z P := by
    have h := IndependentParts.proof μ Ω P W hW (Fin 2)
      ![shells (Iic n) ∩ D, shells (Iic n) \ D] (fun _ => shellKernel γ φ) ![Y, Z]
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact disjoint_left.2 fun q h1 h2 => h2.2 h1.2
        · exact disjoint_left.2 fun q h1 h2 => h1.2 h2.2
        · exact absurd rfl hij)
      (fun i => by
        fin_cases i
        · exact hY
        · exact hZ)
    exact h.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have hsym : P.map (fun ω => -Z ω) = P.map Z := Invariance.map_neg FieldLaw.proof hW hZ
  have h1 := lintegral_le_of_symm hY.measurable hZ.measurable hind hsym (supDisk y R)
    (measurable_supDisk y R) (supDisk_add y R) (supDisk_two y R)
  have h2 : ∫⁻ ω, supDisk y R (Y ω + Z ω) ∂P = ∫⁻ ω, supDisk y R (Ψ ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsplit] with ω h
    congr 1
    ext x
    exact (h x).symm
  change ∫⁻ ω, supDisk y R (Y ω) ∂P ≤ _
  refine h1.trans (h2.trans_le ?_)
  -- scaling
  obtain ⟨Ψ₀, hΨ₀⟩ := (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ _
    (measurableSet_shells (Iic 0))).2.2 0 subset_rfl
  have hlaw : ∀ (n' : ℤ) (z : Plane) (Φ : Ω → C(Plane, ℝ)),
      IsFieldOf (partKernel (shells (Iic n')) (shellKernel γ φ)) W P Φ →
      P.map (fun ω => (3 : ℝ) ^ (-(γ * n')) •
        (Φ ω).comp ⟨fun x : Plane => z + (3 : ℝ) ^ n' • x, by fun_prop⟩) = P.map Ψ₀ := by
    intro n' z Φ hΦ
    refine ShellsLaw.proof φ μ hφ hμ γ Ω Ω P P W W hW hW (Iic n') n' z Φ Ψ₀ hΦ ?_
    have e : {j : ℤ | j + n' ∈ Iic n'} = Iic 0 := by
      ext j; simp
    rw [e]; exact hΨ₀
  obtain ⟨I, hIc, hcov⟩ := exists_cover hlam0 (show lam ≤ 1 from hlam1)
  set S : C(Plane, ℝ) → ℝ≥0∞ :=
    fun f => ⨆ x ∈ Metric.closedBall (0 : Plane) 2, ‖f (lam⁻¹ • x)‖ₑ with hS
  have hSm' : Measurable S := by
    refine LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun x _ => ?_)
    exact (continuous_eval_const (lam⁻¹ • x)).enorm.lowerSemicontinuous
  have hscale : ∫⁻ ω, supDisk y R (Ψ ω) ∂P =
      ENNReal.ofReal ((3 : ℝ) ^ (γ * n)) * ∫⁻ ω, S (Ψ₀ ω) ∂P := by
    have hm : Measurable fun ω => (3 : ℝ) ^ (-(γ * n)) •
        (Ψ ω).comp ⟨fun x : Plane => y + (3 : ℝ) ^ n • x, by fun_prop⟩ := by
      refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
      exact ((continuous_eval_const (y + (3 : ℝ) ^ n • x)).measurable.comp
        hΨ.measurable).const_smul _
    have h3 := lintegral_map (μ := P) hSm' hm
    have h4 := lintegral_map (μ := P) hSm' hΨ₀.measurable
    rw [hlaw n y Ψ hΨ, h4] at h3
    rw [h3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    simp only [hS, supDisk, ENNReal.mul_iSup]
    refine iSup_congr fun x => iSup_congr fun _ => ?_
    change _ = ENNReal.ofReal _ *
      ‖(3 : ℝ) ^ (-(γ * n)) * Ψ ω (y + (3 : ℝ) ^ n • (lam⁻¹ • x))‖ₑ
    have e : (3 : ℝ) ^ n • (lam⁻¹ • x) = R • x := by
      rw [smul_smul, h3n]; congr 1; field_simp
    rw [e, enorm_mul, Real.enorm_of_nonneg (show (0 : ℝ) ≤ 3 ^ (-(γ * n)) by positivity),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  -- the cover
  set z : ℤ × ℤ → Plane := fun i => WithLp.toLp 2 ![(i.1 : ℝ) + 1 / 2, (i.2 : ℝ) + 1 / 2] with hz
  set B : C(Plane, ℝ) → ℝ≥0∞ :=
    fun f => ⨆ x ∈ Metric.closedBall (0 : Plane) 1, ‖f x‖ₑ with hB
  have hBm : Measurable B := by
    refine LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun x _ => ?_)
    exact (continuous_eval_const x).enorm.lowerSemicontinuous
  set T : ℤ × ℤ → Ω → C(Plane, ℝ) := fun i ω => (3 : ℝ) ^ (-(γ * (0 : ℤ))) •
    (Ψ₀ ω).comp ⟨fun x : Plane => z i + (3 : ℝ) ^ (0 : ℤ) • x, by fun_prop⟩ with hT
  have hTm : ∀ i, Measurable (T i) := fun i => by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact ((continuous_eval_const (z i + (3 : ℝ) ^ (0 : ℤ) • x)).measurable.comp
      hΨ₀.measurable).const_smul _
  have hTv : ∀ i ω v, T i ω v = Ψ₀ ω (z i + v) := by
    intro i ω v
    change (3 : ℝ) ^ (-(γ * (0 : ℤ))) * Ψ₀ ω (z i + (3 : ℝ) ^ (0 : ℤ) • v) = _
    rw [Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul, zpow_zero, one_smul]
  have hmom : ∫⁻ ω, B (Ψ₀ ω) ^ p ∂P ≤ ENNReal.ofReal M := by
    have hk : partKernel (shells (Iic 0)) (tildeKernel γ φ) =
        partKernel (shells (Iic 0)) (shellKernel γ φ) := by
      funext x
      refine indicator_congr fun q hq => ?_
      rw [tildeKernel, ite_eq_right (not_lt.2 hq), sub_zero]
    obtain ⟨N, hNm, hae, hexp⟩ := hHT b γ le_rfl
      (by linarith [min_le_left (γ / 2) (1 - γ)])
      (by linarith [min_le_right (γ / 2) (1 - γ)]) (tildeKernel γ φ) (Or.inr rfl) _
      (measurableSet_shells (Iic 0)) Ω P W Ψ₀ hW (hk ▸ hΨ₀)
    have h1 : ∀ᵐ ω ∂P, B (Ψ₀ ω) ^ p ≤ ENNReal.ofReal (1 + p.factorial / c ^ p) *
        ENNReal.ofReal (Real.exp (c * N ω ^ 2)) := by
      filter_upwards [hae] with ω hω
      have h2 : B (Ψ₀ ω) ≤ ENNReal.ofReal |N ω| := by
        refine iSup₂_le fun x hx => ?_
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal ((hω x hx x hx).1.trans (le_abs_self _))
      refine (pow_le_pow_left' h2 p).trans ?_
      rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (abs_pow_le_exp hc _ _)
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hM,
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 + p.factorial / c ^ p by positivity)]
    exact mul_le_mul_right (hexp.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
  have hmomT : ∀ i, ∫⁻ ω, B (T i ω) ^ p ∂P ≤ ENNReal.ofReal M := by
    intro i
    have h3 := lintegral_map (μ := P) (hBm.pow_const p) (hTm i)
    have h4 := lintegral_map (μ := P) (hBm.pow_const p) hΨ₀.measurable
    rw [show P.map (T i) = P.map Ψ₀ from hlaw 0 (z i) Ψ₀ hΨ₀, h4] at h3
    exact h3.symm.trans_le hmom
  set t : ℝ := lam ^ (-(γ / 2)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hlam0 _
  have hmax := lintegral_le_of_moments (P := P) (S := fun ω => S (Ψ₀ ω)) (I := I)
    (X := fun i ω => B (T i ω)) (fun i => hBm.comp (hTm i)) (fun ω => by
      have hne : I.Nonempty := by
        obtain ⟨i, hi, -⟩ := hcov 0 (by rw [norm_zero]; positivity)
        exact ⟨i, hi⟩
      obtain ⟨i₀, hi₀, hmax⟩ := I.exists_max_image (fun i => B (T i ω)) hne
      refine ⟨i₀, hi₀, iSup₂_le fun x hx => ?_⟩
      rw [mem_closedBall_zero_iff] at hx
      obtain ⟨i, hi, v, hv, e⟩ := hcov (lam⁻¹ • x) (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam0.le, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hx hlam0.le)
      refine le_trans ?_ (hmax i hi)
      rw [e, ← hTv i ω v]
      exact le_iSup₂ (f := fun x (_ : x ∈ Metric.closedBall (0 : Plane) 1) => ‖T i ω x‖ₑ) v
        (mem_closedBall_zero_iff.2 hv)) hp1 hM0.le ht0 fun i _ => hmomT i
  rw [hscale]
  refine (mul_le_mul_right hmax _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3γ : (3 : ℝ) ^ (γ * n) = lam ^ γ * R ^ γ := by
    rw [← Real.mul_rpow hlam0.le hR0.le, ← h3n, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
      mul_comm]
  have h5 : (t ^ (p - 1))⁻¹ * (I.card * M) ≤ 81 * M * t := by
    have e1 : (t ^ (p - 1))⁻¹ = t * (t ^ p)⁻¹ := by
      have : t ^ p = t ^ (p - 1) * t := by rw [← pow_succ]; congr 1; omega
      rw [this, mul_inv, mul_comm (t ^ (p - 1))⁻¹, mul_inv_cancel_left₀ ht0.ne']
    have e2 : (t ^ p)⁻¹ ≤ lam ^ 2 := by
      have : (t ^ p)⁻¹ = lam ^ (γ / 2 * p) := by
        rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le, ← Real.rpow_neg hlam0.le]
        congr 1; ring
      rw [this, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hlam0 (show lam ≤ 1 from hlam1) hpγ
    have e3 : (t ^ p)⁻¹ * I.card ≤ 81 := by
      refine (mul_le_mul e2 hIc (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    rw [e1]
    have := mul_le_mul_of_nonneg_left e3 (show 0 ≤ t * M by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
  have h6 : lam ^ γ * t = lam ^ (γ / 2) := by
    rw [ht, ← Real.rpow_add hlam0]; congr 1; ring
  rw [h3γ]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h5) (by positivity)).trans_eq ?_
  rw [← h6]; ring

/-- The shift changes the replaced part by little, proof of Lemma 10.5. -/
private theorem exists_shift_bound {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {γ Cs lam ρ₀ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hCs : 0 < Cs)
    (hshell : ∀ h : NoiseSpace μ, ∃ F, ShellFns γ Cs φ h F) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : NoiseSpace μ → Ω → ℝ} (y : Plane) (m : ℤ)
    {Y : Ω → C(Plane, ℝ)} (hY : IsFieldOf
      (partKernel (replacedNoise lam ρ₀ y ((3 : ℝ) ^ m)) (shellKernel γ φ)) W P Y)
    (h : NoiseSpace μ) :
    ∃ F : C(Plane, ℝ),
      (∀ x, ∫ p, partKernel (replacedNoise lam ρ₀ y ((3 : ℝ) ^ m)) (shellKernel γ φ) x p *
        h p ∂noiseMeasure μ = F x) ∧
      ∀ x, |((3 : ℝ) ^ m) ^ (-γ) * F x| ≤
        Cs * lam ^ (γ / 2) * ∑' n : ℤ, shellNorm h n * weight (γ / 2) (n - m) := by
  have hγ0 := hγ.1
  have hκ0 : 0 < γ / 2 := by linarith
  set lg : ℝ := lam ^ (γ / 2) with hlg
  have hlg0 : 0 < lg := Real.rpow_pos_of_pos hlam0 _
  set R : ℝ := (3 : ℝ) ^ m with hR
  have hR0 : 0 < R := by positivity
  set S : Set NoisePoint := replacedNoise lam ρ₀ y R with hS
  have hSm : MeasurableSet S := by
    have h1 : Measurable (physicalPoint) := by
      unfold physicalPoint scale
      fun_prop
    have h2 : Measurable fun q : NoisePoint => (3 : ℝ) ^ q.1 :=
      (measurable_of_countable fun k : ℤ => (3 : ℝ) ^ k).comp measurable_fst
    exact (h2 (measurableSet_Iic (a := lam * R))).inter (h1 Metric.isOpen_ball.measurableSet)
  set hSp : NoiseSpace μ := ((Lp.memLp h).indicator hSm).toLp _ with hhS
  have hcoe : hSp =ᵐ[noiseMeasure μ] S.indicator h := MemLp.coeFn_toLp _
  obtain ⟨F, hF⟩ := hshell hSp
  have hsn : ∀ n, shellNorm hSp n ≤ shellNorm h n := by
    intro n
    refine Real.sqrt_le_sqrt (integral_mono_ae (Lp.memLp hSp).integrable_sq.integrableOn
      (Lp.memLp h).integrable_sq.integrableOn (ae_restrict_of_ae ?_))
    filter_upwards [hcoe] with p hp
    rw [hp]
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS]
    · rw [indicator_of_notMem hpS, sq, mul_zero]
      exact sq_nonneg _
  have hzero : ∀ n : ℤ, lam * R < (3 : ℝ) ^ n → shellNorm hSp n = 0 := by
    intro n hn
    rw [shellNorm, Real.sqrt_eq_zero (integral_nonneg fun _ => sq_nonneg _)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_mem (measurableSet_shells {n})]
      with p hp hpn
    rw [hp, indicator_of_notMem, Pi.zero_apply, sq, mul_zero]
    intro hpS
    have h1 : (3 : ℝ) ^ p.1 ≤ lam * R := hpS.1
    rw [show p.1 = n from hpn] at h1
    exact (h1.trans_lt hn).false
  have hbound : ∀ n x, R ^ (-γ) * |F n x| ≤
      Cs * lg * (shellNorm h n * weight (γ / 2) (n - m)) := by
    intro n x
    have h0 := hF.deriv n 0 (by norm_num) x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at h0
    have hrhs : 0 ≤ Cs * lg * (shellNorm h n * weight (γ / 2) (n - m)) :=
      mul_nonneg (mul_nonneg hCs.le hlg0.le)
        (mul_nonneg (shellNorm_nonneg h n) (weight_pos _ _).le)
    rcases le_or_gt ((3 : ℝ) ^ n) (lam * R) with hn | hn
    · have hs : (3 : ℝ) ^ (n - m) ≤ lam := by
        rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), ← hR, div_le_iff₀ hR0]; exact hn
      have hnm : n - m ≤ 0 := by
        have h2 : (3 : ℝ) ^ (n - m) ≤ (3 : ℝ) ^ (0 : ℤ) := by
          rw [zpow_zero]; exact hs.trans hlam1
        exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h2
      have h1 : R ^ (-γ) * (3 : ℝ) ^ (γ * n) ≤ lg * weight (γ / 2) (n - m) := by
        have e1 : R ^ (-γ) * (3 : ℝ) ^ (γ * n) =
            ((3 : ℝ) ^ (n - m)) ^ (γ / 2) * ((3 : ℝ) ^ (n - m)) ^ (γ / 2) := by
          rw [hR, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 1; push_cast; ring
        have e2 : ((3 : ℝ) ^ (n - m)) ^ (γ / 2) = weight (γ / 2) (n - m) := by
          have hc : ((n - m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hnm
          rw [weight, abs_of_nonpos hc, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [e1]
        refine mul_le_mul (Real.rpow_le_rpow (by positivity) hs hκ0.le) e2.le
          (by positivity) hlg0.le
      refine (mul_le_mul_of_nonneg_left h0 (by positivity)).trans ?_
      have h3 := mul_le_mul h1 (hsn n) (shellNorm_nonneg hSp n)
        (mul_nonneg hlg0.le (weight_pos _ _).le)
      have h4 := mul_le_mul_of_nonneg_left h3 hCs.le
      refine le_trans (le_of_eq (by ring)) (h4.trans_eq (by ring))
    · rw [hzero n hn, mul_zero] at h0
      have : |F n x| = 0 := le_antisymm h0 (abs_nonneg _)
      rw [this, mul_zero]
      exact hrhs
  set G : Plane → ℝ := fun x => ∫ p, partKernel S (shellKernel γ φ) x p * h p ∂noiseMeasure μ
    with hG
  have hsum : ∀ x, HasSum (fun n => F n x) (G x) := by
    intro x
    have h1 := hasSum_shellPart (hY.memLp x) h
    have e : ∀ n, (∫ p, partKernel S (shellKernel γ φ) x p * shellPart h n p ∂noiseMeasure μ) =
        F n x := by
      intro n
      rw [← hF.shell]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_shellPart h n, coeFn_shellPart hSp n, hcoe] with p a b c
      rw [a, b, partKernel]
      by_cases hpn : p ∈ shells {n}
      · rw [indicator_of_mem hpn, indicator_of_mem hpn, c]
        by_cases hpS : p ∈ S
        · rw [indicator_of_mem hpS, indicator_of_mem hpS]
        · rw [indicator_of_notMem hpS, indicator_of_notMem hpS, zero_mul, mul_zero]
      · rw [indicator_of_notMem hpn, indicator_of_notMem hpn, mul_zero, mul_zero]
    rwa [funext e] at h1
  have hGc : Continuous G := by
    have hb : ∀ n x, ‖F n x‖ ≤ Cs * R ^ γ * lg *
        (‖h‖ * weight (γ / 2) (n - m)) := by
      intro n x
      have h1 := hbound n x
      have h2 : |F n x| ≤ R ^ γ * (Cs * lg * (shellNorm h n * weight (γ / 2) (n - m))) := by
        have e : R ^ γ * R ^ (-γ) = 1 := by
          rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ R ^ γ by positivity)
        rwa [← mul_assoc, e, one_mul] at this
      rw [Real.norm_eq_abs]
      refine h2.trans ?_
      have h3 : shellNorm h n * weight (γ / 2) (n - m) ≤ ‖h‖ * weight (γ / 2) (n - m) :=
        mul_le_mul_of_nonneg_right (shellNorm_le h n) (weight_pos _ _).le
      have h4 := mul_le_mul_of_nonneg_left h3
        (show 0 ≤ Cs * R ^ γ * lg from mul_nonneg
          (mul_nonneg hCs.le (by positivity)) hlg0.le)
      refine le_trans (le_of_eq (by ring)) h4
    have hsw : Summable fun n => weight (γ / 2) (n - m) :=
      (summable_weight' hκ0).comp_injective (sub_left_injective (b := m))
    have hc := continuous_tsum (fun n => (hF.smooth n).continuous)
      ((hsw.mul_left ‖h‖).mul_left (Cs * R ^ γ * lg)) hb
    exact hc.congr fun x => (hsum x).tsum_eq
  refine ⟨⟨G, hGc⟩, fun x => rfl, fun x => ?_⟩
  have h1 : HasSum (fun n => R ^ (-γ) * F n x) (R ^ (-γ) * G x) := (hsum x).mul_left _
  have h2 : HasSum (fun n : ℤ => Cs * lg * (shellNorm h n * weight (γ / 2) (n - m)))
      (Cs * lg * ∑' n : ℤ, shellNorm h n * weight (γ / 2) (n - m)) :=
    (summable_shellNorm_mul h hκ0 m).hasSum.mul_left _
  change |R ^ (-γ) * G x| ≤ _
  rw [← h1.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded h2 fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ R ^ (-γ) by positivity)]
  exact hbound n x
/-- `sup |R^{-γ} f (y + R x)|` over `|x| ≤ 2`. -/
private noncomputable def zsup (γ : ℝ) (y : Plane) (R : ℝ) (f : C(Plane, ℝ)) : ℝ≥0∞ :=
  ⨆ x ∈ Metric.closedBall (0 : Plane) 2, ‖zoom γ y R f x‖ₑ

private theorem measurable_zsup (γ : ℝ) (y : Plane) (R : ℝ) : Measurable (zsup γ y R) := by
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun x _ => ?_)
  refine Continuous.lowerSemicontinuous (Continuous.enorm ?_)
  change Continuous fun f : C(Plane, ℝ) => R ^ (-γ) * f (y + R • x)
  exact continuous_const.mul (continuous_eval_const _)

private theorem le_zsup (γ : ℝ) (y : Plane) (R : ℝ) (f : C(Plane, ℝ)) {x : Plane}
    (hx : x ∈ Metric.closedBall (0 : Plane) 2) : ‖zoom γ y R f x‖ₑ ≤ zsup γ y R f :=
  le_iSup₂ (f := fun x (_ : x ∈ Metric.closedBall (0 : Plane) 2) => ‖zoom γ y R f x‖ₑ) x hx

private theorem zsup_ne_top (γ : ℝ) (y : Plane) (R : ℝ) (f : C(Plane, ℝ)) : zsup γ y R f ≠ ∞ := by
  have hc : Continuous fun x : Plane => ‖zoom γ y R f x‖ := (zoom γ y R f).continuous.norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) 2).bddAbove_image hc.continuousOn
  refine ((iSup₂_le fun x hx => ?_).trans_lt (ENNReal.ofReal_lt_top (r := M))).ne
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ hx))

private theorem abs_le_zsup (γ : ℝ) (y : Plane) (R : ℝ) (f : C(Plane, ℝ)) {x : Plane}
    (hx : x ∈ Metric.closedBall (0 : Plane) 2) : |zoom γ y R f x| ≤ (zsup γ y R f).toReal := by
  have := ENNReal.toReal_mono (zsup_ne_top γ y R f) (le_zsup γ y R f hx)
  rwa [toReal_enorm, Real.norm_eq_abs] at this

/-- The change of `sup |R^{-γ} f (y + R x)|` when a small function is added to `f`. -/
private theorem abs_zsup_sub_le (γ : ℝ) (y : Plane) {R B : ℝ} (hB : 0 ≤ B) (f g : C(Plane, ℝ))
    (hg : ∀ x, |R ^ (-γ) * g x| ≤ B) :
    |(zsup γ y R (f + g)).toReal - (zsup γ y R f).toReal| ≤ B := by
  have hG : (zsup γ y R g).toReal ≤ B := by
    refine ENNReal.toReal_le_of_le_ofReal hB (iSup₂_le fun x _ => ?_)
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hg (y + R • x))
  have hadd : zsup γ y R (f + g) ≤ zsup γ y R f + zsup γ y R g := by
    refine iSup₂_le fun x hx => ?_
    have e : zoom γ y R (f + g) x = zoom γ y R f x + zoom γ y R g x := by
      change _ * (f _ + g _) = _ * f _ + _ * g _
      ring
    rw [e]
    exact (enorm_add_le _ _).trans (add_le_add (le_zsup γ y R f hx) (le_zsup γ y R g hx))
  have hsub : zsup γ y R f ≤ zsup γ y R (f + g) + zsup γ y R g := by
    refine iSup₂_le fun x hx => ?_
    have e : zoom γ y R f x = zoom γ y R (f + g) x - zoom γ y R g x := by
      change _ * f _ = _ * (f _ + g _) - _ * g _
      ring
    rw [e]
    exact enorm_sub_le.trans (add_le_add (le_zsup γ y R (f + g) hx) (le_zsup γ y R g hx))
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨zsup_ne_top γ y R _, zsup_ne_top γ y R _⟩) hadd
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨zsup_ne_top γ y R _, zsup_ne_top γ y R _⟩) hsub
  rw [ENNReal.toReal_add (zsup_ne_top γ y R _) (zsup_ne_top γ y R _)] at h1 h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- The mean in terms of the rescaled function. -/
private theorem lintegral_zsup_le {γ CY lam : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {y : Plane} {R : ℝ} (hR : 0 < R) {Y : Ω → C(Plane, ℝ)}
    (hmean : ∫⁻ ω, ⨆ x ∈ Metric.closedBall (0 : Plane) 2, ‖Y ω (y + R • x)‖ₑ ∂P ≤
      ENNReal.ofReal (CY * lam ^ (γ / 2) * R ^ γ)) :
    ∫⁻ ω, zsup γ y R (Y ω) ∂P ≤ ENNReal.ofReal (CY * lam ^ (γ / 2)) := by
  have e : ∀ ω, zsup γ y R (Y ω) = ENNReal.ofReal (R ^ (-γ)) *
      ⨆ x ∈ Metric.closedBall (0 : Plane) 2, ‖Y ω (y + R • x)‖ₑ := by
    intro ω
    unfold zsup
    simp only [ENNReal.mul_iSup]
    refine iSup_congr fun x => iSup_congr fun _ => ?_
    change ‖R ^ (-γ) * Y ω (y + R • x)‖ₑ = _
    rw [enorm_mul, Real.enorm_of_nonneg (by positivity)]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hmean _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : R ^ (-γ) * R ^ γ = 1 := by
    rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
  linear_combination (CY * lam ^ (γ / 2)) * h1

end PlanarASD.Sites

namespace PlanarASD

open Sites in
/-- Step `u.typ.Y`, proof of Lemma 10.5. -/
theorem TypicalReplaced.proof : TypicalReplaced.Stmt := by
  intro φ μ _ hφ hμ γ hγ ζ hζ
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  obtain ⟨CY, hCY, hmean⟩ := exists_mean_bound hφ hμ hγ
  obtain ⟨Cs, hCs, hshell⟩ := exists_shellFns hφ hμ hγ
  have hκ0 : 0 < γ / 2 := by linarith
  obtain ⟨T, hT, hMR⟩ := exists_mostRadii hκ0
  set CA : ℝ := max CY Cs with hCA
  have hCA0 : 0 < CA := lt_max_of_lt_left hCY
  set ε : ℝ := ζ / (8 * T * CA) with hε
  have hT0 : 0 < T := by linarith
  have hε0 : 0 < ε := by positivity
  refine ⟨ε ^ (2 / γ), Real.rpow_pos_of_pos hε0 _, fun lam hlam hll hlam1 ρ₀ _ => ?_⟩
  have hlam0 : 0 < lam := by obtain ⟨k, rfl⟩ := hlam; positivity
  have hlg0 : 0 < lam ^ (γ / 2) := Real.rpow_pos_of_pos hlam0 _
  have hlgε : lam ^ (γ / 2) ≤ ε := by
    refine (Real.rpow_le_rpow hlam0.le hll hκ0.le).trans_eq ?_
    rw [← Real.rpow_mul hε0.le, show 2 / γ * (γ / 2) = 1 by field_simp, Real.rpow_one]
  have hsmall : T * (CA * lam ^ (γ / 2)) ≤ ζ / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hlgε (show 0 ≤ T * CA by positivity)
    have h2 : T * CA * ε = ζ / 8 := by rw [hε]; field_simp
    linarith
  have hzoom : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P → ∀ (y : Plane) (R : ℝ), IsTriadic R →
      ∀ Y : Ω → C(Plane, ℝ),
      IsFieldOf (partKernel (replacedNoise lam ρ₀ y R) (shellKernel γ φ)) W P Y →
      ∫⁻ ω, zsup γ y R (Y ω) ∂P ≤ ENNReal.ofReal (CY * lam ^ (γ / 2)) := by
    intro Ω _ P _ W hW y R hR Y hY
    have hR0 : 0 < R := by obtain ⟨k, rfl⟩ := hR; positivity
    exact lintegral_zsup_le hR0 (hmean lam ρ₀ hlam hlam1 Ω P W hW y R hR Y hY)
  have hCYs : CY * lam ^ (γ / 2) ≤ ζ / 8 := by
    refine le_trans ?_ hsmall
    have h1 : CY * lam ^ (γ / 2) ≤ CA * lam ^ (γ / 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlg0.le
    exact h1.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  refine ⟨fun Ω _ P _ W ψ Y hY y R hR _ => (hzoom Ω P W hY.isonormal y R hR _ (hY.part y R)).trans
    (ENNReal.ofReal_le_ofReal hCYs), (3 : ℝ) ^ (-(20 : ℕ) : ℤ), by positivity, ?_⟩
  intro Ω _ P _ W ψ Y hY L hL hLle y
  obtain ⟨N, hN, rfl⟩ := exists_nat_of_triadic hL hLle
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℤ → (↥(radiusIndex N) → C(Plane, ℝ)) → ℝ, ∀ m (hm : m ∈ radiusIndex N) f,
      Φ m f = (zsup γ y ((3 : ℝ) ^ m) (f ⟨m, hm⟩)).toReal :=
    ⟨fun m f => if h : m ∈ radiusIndex N then (zsup γ y ((3 : ℝ) ^ m) (f ⟨m, h⟩)).toReal else 0,
      fun m hm f => dite_eq_left hm⟩
  refine hMR μ Ω P W hY.isonormal ↥(radiusIndex N)
    (fun i => partKernel (replacedNoise lam ρ₀ y ((3 : ℝ) ^ (i : ℤ))) (shellKernel γ φ))
    (fun i => Y y ((3 : ℝ) ^ (i : ℤ))) (fun i => hY.part _ _) N hN Φ (CA * lam ^ (γ / 2))
    (by positivity) (fun m hm => ?_) (fun h => ?_) _ (.of_forall fun ω m hm hbad => ?_)
  · have e : Φ m = fun f => (zsup γ y ((3 : ℝ) ^ m) (f ⟨m, hm⟩)).toReal := funext (hΦ m hm)
    rw [e]
    refine ⟨?_, fun f => ENNReal.toReal_nonneg, ?_⟩
    · exact ((measurable_zsup γ y _).comp (measurable_pi_apply
        (X := fun _ : ↥(radiusIndex N) => C(Plane, ℝ)) ⟨m, hm⟩)).ennreal_toReal
    · have h1 := hzoom Ω P W hY.isonormal y ((3 : ℝ) ^ m) ⟨m, rfl⟩ _ (hY.part y ((3 : ℝ) ^ m))
      refine (lintegral_mono fun ω => ?_).trans (h1.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hlg0.le)))
      exact ENNReal.ofReal_toReal_le
  · have key := fun i : ↥(radiusIndex N) =>
      exists_shift_bound hγ hCs hshell hlam0 hlam1 y (i : ℤ) (hY.part y ((3 : ℝ) ^ (i : ℤ))) h
    choose F hF hFb using key
    refine ⟨F, hF, .of_forall fun ω m hm => ?_⟩
    have hS0 : 0 ≤ ∑' n : ℤ, shellNorm h n * weight (γ / 2) (n - m) := tsum_nonneg fun n =>
      mul_nonneg (shellNorm_nonneg h n) (weight_pos _ _).le
    rw [hΦ m hm, hΦ m hm]
    refine (abs_zsup_sub_le γ y (mul_nonneg (mul_nonneg hCs.le hlg0.le) hS0) _ _
      (hFb ⟨m, hm⟩)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hlg0.le) hS0
  · rw [hΦ m hm]
    by_contra hle'
    rw [not_lt] at hle'
    refine hbad fun x hx => ?_
    refine (abs_le_zsup γ y _ _ hx).trans (hle'.trans ?_)
    linarith

end PlanarASD
