module

public import PlanarASD.Proofs.Inverse.AssemblyFixed
public import PlanarASD.Statements.Background.PDE.Means

/-! Assembly of Lemma 5.7 (§5.3), from `DualPotential`, `H10MeanGrad`, `ResponseAttained`,
`MultiscalePoincare` and the properties of `C_ν(S)`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

open InverseAsm

namespace InverseAsm

theorem abs_integral_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : Measure Plane} {a b : Plane → E} (ha : MemLp a 2 κ) (hb : MemLp b 2 κ) :
    |∫ x, ⟪a x, b x⟫ ∂κ| ≤ √(∫ x, ‖a x‖ ^ 2 ∂κ) * √(∫ x, ‖b x‖ ^ 2 ∂κ) := by
  have h1 : ∀ {f g : Plane → E} (hf : MemLp f 2 κ) (hg : MemLp g 2 κ),
      ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, ⟪f x, g x⟫ ∂κ := fun hf hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h h'
    rw [h, h']
  have h2 : ∀ {f : Plane → E} (hf : MemLp f 2 κ), ‖hf.toLp f‖ = √(∫ x, ‖f x‖ ^ 2 ∂κ) := by
    intro f hf
    rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, h1 hf hf]
    simp only [real_inner_self_eq_norm_sq]
  rw [← h1 ha hb, ← h2 ha, ← h2 hb]
  exact abs_real_inner_le_norm _ _

/-- The Cauchy-Schwarz inequality for means. -/
theorem abs_average_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : Plane} {l : ℝ} (hl : 0 < l) {a b : Plane → E}
    (ha : MemLp a 2 (volume.restrict (openSquare z l)))
    (hb : MemLp b 2 (volume.restrict (openSquare z l))) :
    |⨍ x in openSquare z l, ⟪a x, b x⟫| ≤
      √(⨍ x in openSquare z l, ‖a x‖ ^ 2) * √(⨍ x in openSquare z l, ‖b x‖ ^ 2) := by
  have hp : 0 ≤ (l ^ 2)⁻¹ := by positivity
  rw [setAverage_square z hl, setAverage_square z hl, setAverage_square z hl]
  simp only [smul_eq_mul]
  rw [abs_mul, abs_of_nonneg hp, Real.sqrt_mul hp, Real.sqrt_mul hp]
  calc _ ≤ (l ^ 2)⁻¹ * (√(∫ x in openSquare z l, ‖a x‖ ^ 2) *
        √(∫ x in openSquare z l, ‖b x‖ ^ 2)) := by
        gcongr; exact abs_integral_inner_le ha hb
    _ = √(l ^ 2)⁻¹ * √(l ^ 2)⁻¹ * (√(∫ x in openSquare z l, ‖a x‖ ^ 2) *
        √(∫ x in openSquare z l, ‖b x‖ ^ 2)) := by rw [Real.mul_self_sqrt hp]
    _ = _ := by ring

theorem sqrt_iSup {ι : Type*} [Finite ι] [Nonempty ι] (a : ι → ℝ) : √(⨆ i, a i) ≤ ⨆ i, √(a i) := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := a)
  rw [← hi]
  exact le_ciSup (f := fun i => √(a i)) (Set.finite_range _).bddAbove i

theorem average_sq_nonneg {E : Type*} [NormedAddCommGroup E] (z : Plane) {l : ℝ} (hl : 0 < l)
    (f : Plane → E) : 0 ≤ ⨍ x in openSquare z l, ‖f x‖ ^ 2 := by
  rw [setAverage_square z hl]
  exact smul_nonneg (by positivity) (integral_nonneg fun x => by positivity)

theorem cellSumB_nonneg (z : Plane) (l ν : ℝ) (ψ : Plane → ℝ) : 0 ≤ cellSumB z l ν ψ :=
  tsum_nonneg fun j => mul_nonneg (scaleWeight_pos j).le
    (Real.iSup_nonneg fun _ => Real.sqrt_nonneg _)

end InverseAsm

/-- (5.14) and (5.15): the dual potential and its size. -/
theorem DualSize.proof_of (hD : DualPotential.Stmt) (hM : H10MeanGrad.Stmt)
    (hA : ResponseAttained.Stmt) (hN : CoarseNormBounds.Stmt) (hS : SignSymmetry.Stmt)
    (hC : CellMeans.Stmt) (hP : MultiscalePoincare.Stmt) : DualSize.Stmt := by
  obtain ⟨C, C0, hP⟩ := hP
  refine ⟨C, C0, fun z l ν hl hν ψ hψ e he => ?_⟩
  have hψ' := memLp_top_of_continuousOn hψ
  have hψn : MemLp (fun x => -ψ x) ∞ (volume.restrict (openSquare z l)) := hψ'.neg
  have : IsFiniteMeasure (volume.restrict (openSquare z l)) := isFiniteMeasure_square z hl
  obtain ⟨V, pV, w, r, hV, hw, h1, h2⟩ := hD z l hl ν hν ψ hψ' e
  have mV := hV.gradMemLp
  have mr := hw.gradMemLp
  have hmean : ∀ ζ q, IsH10 (openSquare z l) ζ q → ∫ x in openSquare z l, ⟪e, q x⟫ = 0 := by
    intro ζ q hζ
    rw [integral_inner (hζ.gradMemLp.integrable one_le_two) e,
      hM _ (isOpen_openSquare z l) (isBounded_openSquare z l) _ _ hζ, inner_zero_right]
  have m1 : MemLp (fun x => ν • pV x + ψ x • rot (r x)) 2 (volume.restrict (openSquare z l)) :=
    (mV.const_smul ν).add (memLp_stream hψ' mr)
  have m2 : MemLp (fun x => ν • r x + ψ x • rot (pV x)) 2 (volume.restrict (openSquare z l)) :=
    (mr.const_smul ν).add (memLp_stream hψ' mV)
  -- the two solutions
  have sP : IsWeakSolution (openSquare z l) ν ψ 0 ((1 : ℝ) • V + (1 : ℝ) • w)
      ((1 : ℝ) • pV + (1 : ℝ) • r) := by
    refine ⟨IsH1.lin hV hw.toIsH1 1 1, fun ζ q hζ => ?_⟩
    have e1 : ∀ x, ⟪flux ν ψ ((1 : ℝ) • pV + (1 : ℝ) • r) x, q x⟫ =
        ⟪ν • pV x + ψ x • rot (r x), q x⟫ + ⟪ν • r x + ψ x • rot (pV x), q x⟫ := fun x => by
      simp only [flux, inner_eq, Pi.add_apply, one_smul, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, rot_zero', rot_one']
      ring
    simp only [e1, Pi.zero_apply, zero_mul, integral_zero]
    rw [integral_add (integrable_inner m1 hζ.gradMemLp) (integrable_inner m2 hζ.gradMemLp),
      h1 ζ q hζ.toIsH1, h2 ζ q hζ, hmean ζ q hζ, add_zero]
  have sM : IsWeakSolution (openSquare z l) ν (fun x => -ψ x) 0 ((1 : ℝ) • V + (-1 : ℝ) • w)
      ((1 : ℝ) • pV + (-1 : ℝ) • r) := by
    refine ⟨IsH1.lin hV hw.toIsH1 1 (-1), fun ζ q hζ => ?_⟩
    have e1 : ∀ x, ⟪flux ν (fun x => -ψ x) ((1 : ℝ) • pV + (-1 : ℝ) • r) x, q x⟫ =
        ⟪ν • pV x + ψ x • rot (r x), q x⟫ - ⟪ν • r x + ψ x • rot (pV x), q x⟫ := fun x => by
      simp only [flux, inner_eq, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, rot_zero', rot_one']
      ring
    simp only [e1, Pi.zero_apply, zero_mul, integral_zero]
    rw [integral_sub (integrable_inner m1 hζ.gradMemLp) (integrable_inner m2 hζ.gradMemLp),
      h1 ζ q hζ.toIsH1, h2 ζ q hζ, hmean ζ q hζ, sub_zero]
  -- the energies
  set K := ∫ x in openSquare z l, ⟪e, pV x⟫ with hK
  have cross : ν * ∫ x in openSquare z l, ⟪pV x, r x⟫ = 0 := by
    rw [← integral_const_mul, ← hmean _ _ hw, ← h1 _ _ hw.toIsH1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot_zero', rot_one']
    ring
  have en : ν * ∫ x in openSquare z l, (‖pV x‖ ^ 2 + ‖r x‖ ^ 2) = K := by
    rw [hK, ← h1 _ _ hV, ← integral_const_mul, ← add_zero (∫ x in openSquare z l, inner ℝ _ _),
      ← h2 _ _ hw, ← integral_add (integrable_inner m1 mV) (integrable_inner m2 mr)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_eq, norm_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot_zero',
      rot_one']
    ring
  have energy : ∀ t : ℝ, t ^ 2 = 1 →
      ν * ∫ x in openSquare z l, ‖((1 : ℝ) • pV + t • r) x‖ ^ 2 = K := by
    intro t ht
    have e1 : ∀ x, ‖((1 : ℝ) • pV + t • r) x‖ ^ 2 =
        (‖pV x‖ ^ 2 + ‖r x‖ ^ 2) + 2 * t * ⟪pV x, r x⟫ := fun x => by
      simp only [inner_eq, norm_sq_eq, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      linear_combination (r x 0 ^ 2 + r x 1 ^ 2) * ht
    simp only [e1]
    have i1 : Integrable (fun x => ‖pV x‖ ^ 2 + ‖r x‖ ^ 2) (volume.restrict (openSquare z l)) :=
      (integrable_sq mV).add (integrable_sq mr)
    rw [integral_add i1 ((integrable_inner mV mr).const_mul _), integral_const_mul, mul_add, en]
    linear_combination 2 * t * cross
  have eP := energy 1 (by norm_num)
  have eM := energy (-1) (by norm_num)
  set N := coarseNorm (openSquare z l) ν ψ with hN'
  set κ := (l ^ 2)⁻¹ * K with hκ
  have aP : ν * ⨍ x in openSquare z l, ‖((1 : ℝ) • pV + (1 : ℝ) • r) x‖ ^ 2 = κ := by
    rw [setAverage_square z hl, smul_eq_mul, hκ, ← eP]; ring
  have aM : ν * ⨍ x in openSquare z l, ‖((1 : ℝ) • pV + (-1 : ℝ) • r) x‖ ^ 2 = κ := by
    rw [setAverage_square z hl, smul_eq_mul, hκ, ← eM]; ring
  have kN : κ ≤ N := by
    have h3 := (hA z l hl ν hν ψ hψ' e).1.2 ⟨_, _, sP, rfl⟩
    have h4 := (hN z l ν hl hν ψ hψ).2.2.1 e
    have h5 : ⟪e, ⨍ x in openSquare z l, ((1 : ℝ) • pV + (1 : ℝ) • r) x⟫ = κ := by
      rw [setAverage_square z hl, inner_smul_right,
        ← integral_inner (sP.gradMemLp.integrable one_le_two) e, hκ, hK]
      congr 1
      have e1 : ∀ x, ⟪e, ((1 : ℝ) • pV + (1 : ℝ) • r) x⟫ = ⟪e, pV x⟫ + ⟪e, r x⟫ := fun x => by
        simp [inner_add_right]
      simp only [e1]
      rw [integral_add ((mV.integrable one_le_two).const_inner e)
        ((mr.integrable one_le_two).const_inner e), hmean _ _ hw, add_zero]
    rw [h5, aP] at h3
    rw [he] at h4
    linarith
  have k0 : 0 ≤ κ := by rw [← aP]; exact mul_nonneg hν.le (average_sq_nonneg z hl _)
  refine ⟨V, pV, w, r, hV, hw, h1, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) kN
    rw [← aP]; simp
  -- the size of `w`
  have means : ∀ j : ℕ, √(⨍ x in openSquare z l, ‖cellMean z l j r x‖ ^ 2) ≤
      (⨆ k, √(coarseNorm (cell z l j k) ν ψ)) * √κ := by
    intro j
    have c1 := hC z l ν hl hν ψ hψ _ _ sP j
    have c2 := hC z l ν hl hν _ hψ.neg _ _ sM j
    have c3 : ∀ k, coarseNorm (cell z l j k) ν (fun x => -ψ x) = coarseNorm (cell z l j k) ν ψ :=
      fun k => by
        have h1 := hS _ _ ν (side_pos hl j) hν ψ (continuousOn_cell hl hψ k)
        rw [coarseNorm, coarseNorm, cell, h1]
    change _ ≤ (⨆ k, coarseNorm (cell z l j k) ν (fun x => -ψ x)) * _ at c2
    rw [aP] at c1
    rw [iSup_congr c3, aM] at c2
    rw [average_comp_cellMean hl j _ fun y => ‖y‖ ^ 2, smul_eq_mul] at c1 c2
    have c4 : ⨍ x in openSquare z l, ‖cellMean z l j r x‖ ^ 2 ≤
        (⨆ k, coarseNorm (cell z l j k) ν ψ) * κ := by
      rw [average_comp_cellMean hl j r fun y => ‖y‖ ^ 2, smul_eq_mul]
      have c5 : ∀ k, ‖⨍ y in cell z l j k, r y‖ ^ 2 ≤
          2⁻¹ * ‖⨍ y in cell z l j k, ((1 : ℝ) • pV + (1 : ℝ) • r) y‖ ^ 2 +
          2⁻¹ * ‖⨍ y in cell z l j k, ((1 : ℝ) • pV + (-1 : ℝ) • r) y‖ ^ 2 := by
        intro k
        have sub := cell_subset (z := z) hl k
        have iV : IntegrableOn pV (cell z l j k) :=
          IntegrableOn.mono_set (mV.integrable one_le_two) sub
        have ir : IntegrableOn r (cell z l j k) :=
          IntegrableOn.mono_set (mr.integrable one_le_two) sub
        have g : ∀ t : ℝ, ⨍ y in cell z l j k, ((1 : ℝ) • pV + t • r) y =
            (⨍ y in cell z l j k, pV y) + t • ⨍ y in cell z l j k, r y := by
          intro t
          simp only [Pi.add_apply, Pi.smul_apply, one_smul, setAverage_eq]
          have ir' : IntegrableOn (fun y => t • r y) (cell z l j k) := ir.smul t
          rw [integral_add iV ir', integral_smul, smul_add, smul_comm t]
        rw [g, g]
        simp only [norm_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg ((⨍ y in cell z l j k, pV y) 0),
          sq_nonneg ((⨍ y in cell z l j k, pV y) 1)]
      have c6 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => c5 k)
        (by positivity : 0 ≤ ((9 : ℝ) ^ j)⁻¹)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at c6
      linarith
    refine (Real.sqrt_le_sqrt c4).trans ?_
    rw [Real.sqrt_mul (Real.iSup_nonneg fun k => coarseNorm_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right (sqrt_iSup _) (Real.sqrt_nonneg _)
  have h5 := (hP z l hl w r).2 hw
  have b0 : ∀ j : ℕ, 0 ≤ ⨆ k, √(coarseNorm (cell z l j k) ν ψ) := fun j =>
    Real.iSup_nonneg fun k => Real.sqrt_nonneg _
  have b1 : ∀ j : ℕ, ⨆ k, √(coarseNorm (cell z l j k) ν ψ) ≤ √ν⁻¹ := fun j =>
    ciSup_le fun k => Real.sqrt_le_sqrt
      (hN _ _ ν (side_pos hl j) hν ψ (continuousOn_cell hl hψ k)).2.1
  have h6 : ∑' j : ℕ, scaleWeight j * √(⨍ x in openSquare z l, ‖cellMean z l j r x‖ ^ 2) ≤
      cellSumB z l ν ψ * √κ := by
    rw [cellSumB, ← tsum_mul_right]
    have s1 := (summable_weight b0 b1).mul_right √κ
    have le : ∀ j, scaleWeight j * √(⨍ x in openSquare z l, ‖cellMean z l j r x‖ ^ 2) ≤
        scaleWeight j * (⨆ k, √(coarseNorm (cell z l j k) ν ψ)) * √κ := fun j => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (means j) (scaleWeight_pos j).le
    exact (Summable.of_nonneg_of_le (fun j => mul_nonneg (scaleWeight_pos j).le
      (Real.sqrt_nonneg _)) le s1).tsum_le_tsum le s1
  calc _ ≤ _ := h5
    _ ≤ C * l * (cellSumB z l ν ψ * √κ) := by gcongr
    _ ≤ C * l * (cellSumB z l ν ψ * √N) := by
        have := cellSumB_nonneg z l ν ψ
        gcongr
    _ = _ := by ring

/-- Lemma 5.7, (5.12). -/
theorem SourceGrad.proof_of (hD : DualSize.Stmt) : SourceGrad.Stmt := by
  obtain ⟨C, C0, hD⟩ := hD
  refine ⟨1 + C, by positivity, fun z l ν hl hν ψ f hψ hf u p hu => ?_⟩
  have hψ' := memLp_top_of_continuousOn hψ
  have : IsFiniteMeasure (volume.restrict (openSquare z l)) := isFiniteMeasure_square z hl
  set N := coarseNorm (openSquare z l) ν ψ
  set b := ⨍ x in openSquare z l, p x with hb
  have B0 := cellSumB_nonneg z l ν ψ
  rcases eq_or_ne b 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have nb : 0 < ‖b‖ := norm_pos_iff.2 h0
  set e : Plane := ‖b‖⁻¹ • b with he
  have ne : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm]; field_simp
  obtain ⟨V, pV, w, r, hV, hw, h1, h2, h3⟩ := hD z l ν hl hν ψ hψ e ne
  have mr := hw.gradMemLp
  have ms : MemLp (fun x => pV x + r x) 2 (volume.restrict (openSquare z l)) :=
    hV.gradMemLp.add mr
  have e1 : ‖b‖ = ν * (⨍ x in openSquare z l, ⟪pV x + r x, p x⟫) -
      ⨍ x in openSquare z l, ⟪f x, w x⟫ := by
    have a1 : ‖b‖ = ⟪e, b⟫ := by
      rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
    rw [a1, hb, setAverage_square z hl, setAverage_square z hl, setAverage_square z hl,
      inner_smul_right, ← integral_inner (hu.gradMemLp.integrable one_le_two) e,
      ← h1 u p hu.toIsH1]
    have a2 : ∫ x in openSquare z l, ⟪f x, w x⟫ = ∫ x in openSquare z l, ⟪flux ν ψ p x, r x⟫ := by
      rw [hu.eqn w r hw]
      simp [mul_comm]
    have a3 : ∀ x, inner ℝ (ν • pV x + ψ x • rot (r x)) (p x) =
        ν * ⟪pV x + r x, p x⟫ - ⟪flux ν ψ p x, r x⟫ := fun x => by
      simp only [flux, inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot_zero',
        rot_one']
      ring
    simp only [a3]
    rw [integral_sub ((integrable_inner ms hu.gradMemLp).const_mul ν)
      (integrable_inner (memLp_flux hψ' hu.gradMemLp) mr), integral_const_mul, a2]
    simp only [smul_eq_mul]; ring
  have c1 := (le_abs_self _).trans (abs_average_inner_le hl ms hu.gradMemLp)
  have c2 := (neg_le_abs _).trans (abs_average_inner_le hl hf hw.memLp)
  simp only [Real.norm_eq_abs, sq_abs] at c2
  have s1 : ν * (√(⨍ x in openSquare z l, ‖pV x + r x‖ ^ 2) *
      √(⨍ x in openSquare z l, ‖p x‖ ^ 2)) ≤ √N * √(ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2) := by
    have := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_mul hν.le] at this ⊢
    calc _ = (√ν * √ν) * (√(⨍ x in openSquare z l, ‖pV x + r x‖ ^ 2) *
          √(⨍ x in openSquare z l, ‖p x‖ ^ 2)) := by rw [Real.mul_self_sqrt hν.le]
      _ = (√ν * √(⨍ x in openSquare z l, ‖pV x + r x‖ ^ 2)) *
          (√ν * √(⨍ x in openSquare z l, ‖p x‖ ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have s2 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (⨍ x in openSquare z l, f x ^ 2))
  have s3 := mul_le_mul_of_nonneg_left c1 hν.le
  have t1 : 0 ≤ C * (√N * √(ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2)) := by positivity
  have t2 : 0 ≤ √N * l * cellSumB z l ν ψ * √(⨍ x in openSquare z l, f x ^ 2) := by positivity
  rw [e1]
  linarith

/-- Lemma 5.7, (5.13). -/
theorem SourceOsc.proof_of (hG : SourceGrad.Stmt) (hP : MultiscalePoincare.Stmt)
    (hB : BKBounds.Stmt) (hR : H1Restrict.Stmt) (hE : H10Extend.Stmt) : SourceOsc.Stmt := by
  obtain ⟨C₁, C1, hG⟩ := hG
  obtain ⟨C₂, C2, hP⟩ := hP
  refine ⟨2 * C₁ * C₂, by positivity, fun z l ν hl hν ψ f hψ hf u p hu => ?_⟩
  set E := √(ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2) with hE'
  set F := √(⨍ x in openSquare z l, f x ^ 2) with hF'
  set b : ℕ → ℝ := fun j => ⨆ k, cellSumB (subCentre z l (3 ^ j) k) (l / 3 ^ j) ν ψ with hb
  have E2 : E ^ 2 = ν * ⨍ x in openSquare z l, ‖p x‖ ^ 2 :=
    Real.sq_sqrt (mul_nonneg hν.le (average_sq_nonneg z hl p))
  have F2 : F ^ 2 = ⨍ x in openSquare z l, f x ^ 2 := by
    refine Real.sq_sqrt ?_
    simpa using average_sq_nonneg z hl f
  have E0 : 0 ≤ E := Real.sqrt_nonneg _
  have F0 : 0 ≤ F := Real.sqrt_nonneg _
  have b0 : ∀ j, 0 ≤ b j := fun j => Real.iSup_nonneg fun k => cellSumB_nonneg _ _ _ _
  have bs : Summable fun j => scaleWeight j * b j := (hB z l ν hl hν ψ hψ).2.1
  have hK : cellSumK z l ν ψ = ∑' j, scaleWeight j * b j := rfl
  set K := cellSumK z l ν ψ
  have a0 : ∀ j, 0 ≤ scaleWeight j * b j := fun j => mul_nonneg (scaleWeight_pos j).le (b0 j)
  have aK : ∀ j, scaleWeight j * b j ≤ K := fun j => by
    rw [hK]; exact bs.le_tsum j fun i _ => a0 i
  have K0 : 0 ≤ K := (a0 0).trans (aK 0)
  have hf2 : IntegrableOn (fun x => f x ^ 2) (openSquare z l) := by
    have := hf.integrable_norm_pow (p := 2) (by norm_num)
    simp only [Real.norm_eq_abs, sq_abs] at this
    exact this
  -- the means on the squares of one generation
  have means : ∀ j : ℕ, √(⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2) ≤
      2 * C₁ * (b j * E + b j ^ 2 * (l / 3 ^ j) * F) := by
    intro j
    have h1 : ∀ k, ‖⨍ y in cell z l j k, p y‖ ^ 2 ≤
        2 * C₁ ^ 2 * b j ^ 2 * (ν * ⨍ x in cell z l j k, ‖p x‖ ^ 2) +
        2 * C₁ ^ 2 * (b j ^ 2 * (l / 3 ^ j)) ^ 2 * ⨍ x in cell z l j k, f x ^ 2 := by
      intro k
      have hc := continuousOn_cell hl hψ k
      have hs := side_pos hl j
      have g := hG _ _ ν hs hν ψ f hc (hf.mono_measure
        (Measure.restrict_mono (cell_subset hl k) le_rfl)) u p
        (sol_restrict hR hE (isOpen_openSquare z l) (isOpen_openSquare _ _) (cell_subset hl k) hu)
      have Bb : cellSumB (subCentre z l (3 ^ j) k) (l / 3 ^ j) ν ψ ≤ b j :=
        le_ciSup (f := fun k => cellSumB (subCentre z l (3 ^ j) k) (l / 3 ^ j) ν ψ)
          (Set.finite_range _).bddAbove k
      have B0 := cellSumB_nonneg (subCentre z l (3 ^ j) k) (l / 3 ^ j) ν ψ
      have Nb : √(coarseNorm (openSquare (subCentre z l (3 ^ j) k) (l / 3 ^ j)) ν ψ) ≤ b j :=
        (hB _ _ ν hs hν ψ hc).2.2.1.trans Bb
      set e := √(ν * ⨍ x in openSquare (subCentre z l (3 ^ j) k) (l / 3 ^ j), ‖p x‖ ^ 2) with he
      set φ := √(⨍ x in openSquare (subCentre z l (3 ^ j) k) (l / 3 ^ j), f x ^ 2) with hφ
      have e2 : e ^ 2 = ν * ⨍ x in cell z l j k, ‖p x‖ ^ 2 :=
        Real.sq_sqrt (mul_nonneg hν.le (average_sq_nonneg _ hs p))
      have φ2 : φ ^ 2 = ⨍ x in cell z l j k, f x ^ 2 := by
        refine Real.sq_sqrt ?_
        simpa using average_sq_nonneg (subCentre z l (3 ^ j) k) hs f
      have e0 : 0 ≤ e := Real.sqrt_nonneg _
      have φ0 : 0 ≤ φ := Real.sqrt_nonneg _
      have g2 : ‖⨍ y in cell z l j k, p y‖ ≤ C₁ * (b j * e) + C₁ * (b j ^ 2 * (l / 3 ^ j) * φ) := by
        refine g.trans (add_le_add ?_ ?_)
        · rw [mul_assoc]; gcongr
        · calc _ ≤ C₁ * b j * (l / 3 ^ j) * b j * φ := by
                have := b0 j
                gcongr
            _ = _ := by ring
      rw [← e2, ← φ2]
      refine (pow_le_pow_left₀ (norm_nonneg _) g2 2).trans ?_
      nlinarith [sq_nonneg (C₁ * (b j * e) - C₁ * (b j ^ 2 * (l / 3 ^ j) * φ))]
    have h2 : ⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2 ≤
        2 * C₁ ^ 2 * b j ^ 2 * E ^ 2 + 2 * C₁ ^ 2 * (b j ^ 2 * (l / 3 ^ j)) ^ 2 * F ^ 2 := by
      rw [average_comp_cellMean hl j p fun y => ‖y‖ ^ 2, E2, F2,
        average_cells hl j (integrable_sq hu.gradMemLp), average_cells hl j hf2]
      simp only [smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k)
        (by positivity)).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hbj := b0 j
    refine Real.sqrt_le_iff.2 ⟨by positivity, h2.trans ?_⟩
    have p1 : 0 ≤ b j * E := by positivity
    have p2 : 0 ≤ b j ^ 2 * (l / 3 ^ j) * F := by positivity
    have p3 : 0 ≤ C₁ ^ 2 * (b j * E) ^ 2 := by positivity
    have p4 : 0 ≤ C₁ ^ 2 * (b j ^ 2 * (l / 3 ^ j) * F) ^ 2 := by positivity
    have p5 : 0 ≤ C₁ ^ 2 * ((b j * E) * (b j ^ 2 * (l / 3 ^ j) * F)) := by positivity
    nlinarith
  have le : ∀ j, scaleWeight j * √(⨍ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2) ≤
      2 * C₁ * (E + K * l * F) * (scaleWeight j * b j) := by
    intro j
    have w0 := scaleWeight_pos j
    have w1 : b j * (1 / 3 ^ j) ≤ K := by
      refine le_trans ?_ (aK j)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (b0 j)
      rw [scaleWeight, inv_pow, one_div]
      exact le_mul_of_one_le_left (by positivity) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    have w2 : b j ^ 2 * (l / 3 ^ j) * F ≤ b j * (K * l * F) := by
      have := mul_le_mul_of_nonneg_right w1 (by have := b0 j; positivity : 0 ≤ b j * l * F)
      calc _ = b j * (1 / 3 ^ j) * (b j * l * F) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    calc _ ≤ scaleWeight j * (2 * C₁ * (b j * E + b j ^ 2 * (l / 3 ^ j) * F)) := by
          gcongr; exact means j
      _ ≤ scaleWeight j * (2 * C₁ * (b j * E + b j * (K * l * F))) := by gcongr
      _ = _ := by ring
  have s1 := bs.mul_left (2 * C₁ * (E + K * l * F))
  have s2 := (Summable.of_nonneg_of_le (fun j => mul_nonneg (scaleWeight_pos j).le
      (Real.sqrt_nonneg _)) le s1).tsum_le_tsum le s1
  rw [tsum_mul_left, ← hK] at s2
  calc _ ≤ _ := (hP z l hl u p).1 hu.toIsH1
    _ ≤ C₂ * l * (2 * C₁ * (E + K * l * F) * K) := by gcongr
    _ = _ := by ring

end PlanarASD
