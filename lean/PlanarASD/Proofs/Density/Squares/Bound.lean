module

public import PlanarASD.Statements.Density.LargeSquares
import PlanarASD.Proofs.Closing.Close2
import PlanarASD.Proofs.Inverse.AssemblySobolev

/-! `LocalBoundMeasurable.Stmt`, Lemma 12.5: the numbers `A_P` are
measurable in the centre and the stream, commute with the recentring of the stream, do not see its
sign, and are finite. The numbers `C_ν`, `B_ν`, `K_ν` of a square are continuous in the pair
(centre, stream). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

namespace Squares

/-- The stream of the square with centre `z` and side `l`, seen on the unit square. -/
noncomputable def unitStream (l : ℝ) (q : Plane × C(Plane, ℝ)) : C(Plane, ℝ) :=
  ⟨fun x => q.2 (q.1 + l • x) - q.2 q.1, by fun_prop⟩

theorem continuous_unitStream (l : ℝ) : Continuous (unitStream l) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : (Plane × C(Plane, ℝ)) × Plane =>
    q.1.2 (q.1.1 + l • q.2) - q.1.2 q.1.1
  fun_prop

theorem coarseInv_eq_unit {l ν : ℝ} (hl : 0 < l) (hν : 0 < ν) (z : Plane) (f : C(Plane, ℝ)) :
    coarseInv (openSquare z l) ν f = coarseInv (openSquare 0 1) ν (unitStream l (z, f)) := by
  have h := InverseScaling.proof z l ν 1 hl hν one_pos f f.continuous.continuousOn
  simp only [inv_one, one_smul, div_one, one_mul] at h
  exact h

theorem continuous_coarseNorm {l ν : ℝ} (hl : 0 < l) (hν : 0 < ν) :
    Continuous fun q : Plane × C(Plane, ℝ) => coarseNorm (openSquare q.1 l) ν q.2 := by
  have h1 : Continuous fun q : Plane × C(Plane, ℝ) => coarseInv (openSquare q.1 l) ν q.2 := by
    simp only [coarseInv_eq_unit hl hν]
    exact (InverseContinuous.proof 0 1 ν one_pos hν).comp (continuous_unitStream l)
  have h2 := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
    |>.continuous_of_finiteDimensional
  exact (h2.comp h1).norm

theorem summable_scaleWeight : Summable scaleWeight := by
  simpa using InverseAsm.summable_weight_rpow (σ := 0) one_pos

theorem scaleWeight_nonneg (j : ℕ) : 0 ≤ scaleWeight j := by
  unfold scaleWeight; positivity

theorem continuous_iSup_fin {X ι : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι]
    {g : ι → X → ℝ} (hg : ∀ i, Continuous (g i)) : Continuous fun x => ⨆ i, g i x := by
  have := Fintype.ofFinite ι
  have e : (fun x => ⨆ i, g i x) =
      fun x => Finset.univ.sup' Finset.univ_nonempty fun i => g i x := by
    funext x
    rw [Finset.sup'_univ_eq_ciSup]
  rw [e]
  exact Continuous.finset_sup'_apply _ fun i _ => hg i

theorem continuous_subCentre (l : ℝ) (N : ℕ) (k : Fin 2 → Fin N) :
    Continuous fun z => subCentre z l N k := by
  unfold subCentre
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : Continuous fun z : Plane => z i := PiLp.continuous_apply 2 _ i
  fun_prop

/-- The centre of a subsquare moves with the square. -/
theorem subCentre_add (y z : Plane) (l : ℝ) (N : ℕ) (k : Fin 2 → Fin N) :
    subCentre (y + z) l N k = y + subCentre z l N k := by
  ext i
  simp only [subCentre, PiLp.add_apply]
  ring

/-- A series of nonnegative continuous functions under a multiple of the weights. -/
theorem continuous_weighted {X : Type*} [TopologicalSpace X] {g : ℕ → X → ℝ} {M : ℝ}
    (hg : ∀ j, Continuous (g j)) (h0 : ∀ j x, 0 ≤ g j x) (hM : ∀ j x, g j x ≤ M) :
    Continuous fun x => ∑' j, scaleWeight j * g j x := by
  refine continuous_tsum (fun j => (hg j).const_mul _) (summable_scaleWeight.mul_right M)
    fun j x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (scaleWeight_nonneg j) (h0 j x))]
  exact mul_le_mul_of_nonneg_left (hM j x) (scaleWeight_nonneg j)

theorem side_pos {l : ℝ} (hl : 0 < l) (j : ℕ) : 0 < l / 3 ^ j := by positivity

theorem continuous_cellSumB {l ν : ℝ} (hl : 0 < l) (hν : 0 < ν) :
    Continuous fun q : Plane × C(Plane, ℝ) => cellSumB q.1 l ν q.2 := by
  change Continuous fun q : Plane × C(Plane, ℝ) => ∑' j, scaleWeight j *
    ⨆ k, √(coarseNorm (openSquare (subCentre q.1 l (3 ^ j) k) (l / 3 ^ j)) ν q.2)
  refine continuous_weighted (M := √ν⁻¹)
    (g := fun j (q : Plane × C(Plane, ℝ)) =>
      ⨆ k, √(coarseNorm (openSquare (subCentre q.1 l (3 ^ j) k) (l / 3 ^ j)) ν q.2))
    (fun j => continuous_iSup_fin fun k => ?_)
    (fun j q => Real.iSup_nonneg fun k => Real.sqrt_nonneg _)
    fun j q => ciSup_le fun k => Real.sqrt_le_sqrt ?_
  · have h : Continuous fun q : Plane × C(Plane, ℝ) => (subCentre q.1 l (3 ^ j) k, q.2) :=
      ((continuous_subCentre l (3 ^ j) k).comp continuous_fst).prodMk continuous_snd
    exact ((continuous_coarseNorm (side_pos hl j) hν).comp h).sqrt
  · exact (CoarseNormBounds.proof (subCentre q.1 l (3 ^ j) k) (l / 3 ^ j) ν (side_pos hl j) hν
      q.2 q.2.continuous.continuousOn).2.1

theorem cellSumB_nonneg (z : Plane) (l ν : ℝ) (f : Plane → ℝ) : 0 ≤ cellSumB z l ν f :=
  tsum_nonneg fun j =>
    mul_nonneg (scaleWeight_nonneg j) (Real.iSup_nonneg fun _ => Real.sqrt_nonneg _)

theorem continuous_cellSumK {l ν : ℝ} (hl : 0 < l) (hν : 0 < ν) :
    Continuous fun q : Plane × C(Plane, ℝ) => cellSumK q.1 l ν q.2 := by
  change Continuous fun q : Plane × C(Plane, ℝ) => ∑' j, scaleWeight j *
    ⨆ k, cellSumB (subCentre q.1 l (3 ^ j) k) (l / 3 ^ j) ν q.2
  refine continuous_weighted (M := 9 / 4 * √ν⁻¹)
    (g := fun j (q : Plane × C(Plane, ℝ)) =>
      ⨆ k, cellSumB (subCentre q.1 l (3 ^ j) k) (l / 3 ^ j) ν q.2)
    (fun j => continuous_iSup_fin fun k => ?_)
    (fun j q => Real.iSup_nonneg fun k => cellSumB_nonneg _ _ _ _)
    fun j q => ciSup_le fun k => ?_
  · have h : Continuous fun q : Plane × C(Plane, ℝ) => (subCentre q.1 l (3 ^ j) k, q.2) :=
      ((continuous_subCentre l (3 ^ j) k).comp continuous_fst).prodMk continuous_snd
    have h' := (continuous_cellSumB (side_pos hl j) hν).comp h
    simp only [Function.comp_def] at h'
    exact h'
  · exact (BKBounds.proof (subCentre q.1 l (3 ^ j) k) (l / 3 ^ j) ν (side_pos hl j) hν q.2
      q.2.continuous.continuousOn).2.2.2.2.1

theorem cellSumB_recentre {l ν : ℝ} (hl : 0 < l) (hν : 0 < ν) (y z : Plane) (f : C(Plane, ℝ)) :
    cellSumB z l ν (recentre y f) = cellSumB (y + z) l ν f := by
  refine tsum_congr fun j => ?_
  congr 1
  refine iSup_congr fun k => ?_
  have h : unitStream (l / 3 ^ j) (subCentre z l (3 ^ j) k, recentre y f) =
      unitStream (l / 3 ^ j) (subCentre (y + z) l (3 ^ j) k, f) := by
    ext x
    simp only [unitStream, recentre, subCentre_add, ContinuousMap.coe_mk, add_assoc]
    ring
  simp only [coarseNorm, cell]
  rw [coarseInv_eq_unit (side_pos hl j) hν, h, ← coarseInv_eq_unit (side_pos hl j) hν]

theorem cellSumK_recentre {l ν : ℝ} (hl : 0 < l) (hν : 0 < ν) (y z : Plane) (f : C(Plane, ℝ)) :
    cellSumK z l ν (recentre y f) = cellSumK (y + z) l ν f := by
  have h : ∀ (j : ℕ) (k : Fin 2 → Fin (3 ^ j)),
      cellSumB (subCentre z l (3 ^ j) k) (l / 3 ^ j) ν (recentre y f) =
        cellSumB (subCentre (y + z) l (3 ^ j) k) (l / 3 ^ j) ν f := fun j k => by
    have e := cellSumB_recentre (side_pos hl j) hν y (subCentre z l (3 ^ j) k) f
    rw [← subCentre_add] at e
    exact e
  unfold cellSumK
  simp only [h]

theorem localBound_congr {ν H σ ζ : ℝ} {z z' : Plane} {f g : Plane → ℝ}
    (h : ∀ (j : ℕ) (k : Fin 2 → Fin (3 ^ j)), cellSumK (subCentre z 1 (3 ^ j) k) (1 / 3 ^ j) ν f =
      cellSumK (subCentre z' 1 (3 ^ j) k) (1 / 3 ^ j) ν g) :
    localBound ν H σ ζ z f = localBound ν H σ ζ z' g := by
  unfold localBound
  simp only [h]

end Squares

open Squares

/-- **The numbers `A_P`**, Lemma 12.5. -/
theorem LocalBoundMeasurable.proof : LocalBoundMeasurable.Stmt := by
  intro ν H σ ζ hν hH hσ
  have side : ∀ j : ℕ, (0 : ℝ) < 1 / 3 ^ j := fun j => by positivity
  refine ⟨?_, fun f z => ⟨fun y => ?_, ?_, ?_⟩⟩
  · refine measurable_const.max (Measurable.iSup fun j => Measurable.iSup fun k => ?_)
    have h : Continuous fun q : Plane × C(Plane, ℝ) => (subCentre q.1 1 (3 ^ j) k, q.2) :=
      ((continuous_subCentre 1 (3 ^ j) k).comp continuous_fst).prodMk continuous_snd
    have h' := (continuous_cellSumK (side j) hν).comp h
    simp only [Function.comp_def] at h'
    exact (h'.div_const _).measurable.ennreal_ofReal
  · refine localBound_congr fun j k => ?_
    have e := cellSumK_recentre (side j) hν y (subCentre z 1 (3 ^ j) k) f
    rw [← subCentre_add] at e
    exact e
  · refine localBound_congr fun j k => ?_
    exact (BKBounds.proof (subCentre z 1 (3 ^ j) k) (1 / 3 ^ j) ν (side j) hν f
      f.continuous.continuousOn).2.2.2.2.2.2.2
  · refine max_lt ENNReal.one_lt_top ?_
    refine lt_of_le_of_lt (b := ENNReal.ofReal ((9 / 4) ^ 2 * √ν⁻¹ / √H))
      (iSup_le fun j => iSup_le fun k => ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_lt_top
    have h1 := (BKBounds.proof (subCentre z 1 (3 ^ j) k) (1 / 3 ^ j) ν (side j) hν f
      f.continuous.continuousOn).2.2.2.2.2.1
    have h2 : (1 : ℝ) ≤ ((3 : ℝ) ^ j) ^ (σ / 2 + ζ) :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num)) hσ
    have h3 : (0 : ℝ) < √H := Real.sqrt_pos.2 hH
    exact div_le_div₀ (by positivity) h1 h3 (le_mul_of_one_le_right h3.le h2)

end PlanarASD
