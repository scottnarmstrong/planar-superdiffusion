module

public import PlanarASD.Statements.Borderline.Means
import PlanarASD.Proofs.Borderline.Cells.Norm
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Inverse.AssemblySobolev
import PlanarASD.Proofs.PDE.Means.Poincare
import PlanarASD.Proofs.PDE.Spaces.Facts

/-! # Lemma 11.2(i)

Proof of `CellNormPoincare`, by the multiscale Poincaré inequality on the
squares of `𝒟_i(B)`, and Minkowski's inequality for the sum over these squares. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

open InverseAsm

namespace BCells

/-- The means on the squares of a square of `𝒟_i(B)` are the means on squares of `𝒟_{i+j}(B)`. -/
theorem cellMean_cell_ae {z : Plane} {s : ℝ} (hs : 0 < s) (i j : ℕ) (k : Fin 2 → Fin (3 ^ i))
    (p : Plane → Plane) : ∀ᵐ x ∂volume.restrict (cell z s i k),
      cellMean (subCentre z s (3 ^ i) k) (s / 3 ^ i) j p x = cellMean z s (i + j) p x := by
  filter_upwards [ae_mem_cell (z := subCentre z s (3 ^ i) k) (side_pos hs i) j] with x hx
  obtain ⟨k', hk⟩ := hx
  obtain ⟨m, hm⟩ := cell_cell z s i j k k'
  rw [cellMean_of_mem (side_pos hs i) p hk]
  rw [hm] at hk ⊢
  rw [cellMean_of_mem hs p hk]

/-- Minkowski's inequality for a series of vectors. -/
theorem sqrt_sum_sq_tsum_le {ι : Type*} [Fintype ι] {a : ℕ → ι → ℝ} {b : ℕ → ℝ}
    (hb : Summable b) (h : ∀ j, √(∑ k, a j k ^ 2) ≤ b j) :
    √(∑ k, (∑' j, a j k) ^ 2) ≤ ∑' j, b j := by
  let v : ℕ → EuclideanSpace ℝ ι := fun j => WithLp.toLp 2 (a j)
  have hv : ∀ j, ‖v j‖ ≤ b j := fun j => by
    rw [EuclideanSpace.norm_eq]
    simpa [v] using h j
  have hs : Summable v := Summable.of_norm_bounded hb hv
  have e : ∀ k, (∑' j, v j) k = ∑' j, a j k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ ι →L[ℝ] ℝ).map_tsum hs
  have h1 := tsum_of_norm_bounded hb.hasSum hv
  rw [EuclideanSpace.norm_eq] at h1
  simpa [e] using h1

end BCells

open BCells

/-- **Lemma 11.2(i)**, from the multiscale Poincaré inequality. -/
theorem CellNormPoincare.proof : CellNormPoincare.Stmt := by
  intro σ hσ
  obtain ⟨C, hC, hP⟩ := MultiscalePoincare.proof
  have hW := summable_weight_rpow (σ := σ) (by linarith [hσ.2])
  set T := ∑' j : ℕ, scaleWeight j * (3 : ℝ) ^ (σ * j) with hT
  have w0 : ∀ j, 0 ≤ scaleWeight j := fun j => by unfold scaleWeight; positivity
  have T0 : 0 ≤ T := tsum_nonneg fun j => mul_nonneg (w0 j) (by positivity)
  refine ⟨C * T + 1, by positivity, fun z s hs w p hw i => ?_⟩
  have hσ0 := hσ.1.le
  have hs' := side_pos hs i
  set N := cellNorm σ z s p with hN
  have N0 : 0 ≤ N := cellNorm_nonneg _ _ _ _
  set r : ℝ := √((9 : ℝ) ^ i * (s ^ 2)⁻¹) with hr
  -- one scale
  let a : ℕ → (Fin 2 → Fin (3 ^ i)) → ℝ := fun j k => scaleWeight j *
    √(⨍ x in cell z s i k, ‖cellMean (subCentre z s (3 ^ i) k) (s / 3 ^ i) j p x‖ ^ 2)
  have ha : ∀ j, √(∑ k, a j k ^ 2) ≤
      r * (3 : ℝ) ^ (σ * i) * N * (scaleWeight j * (3 : ℝ) ^ (σ * j)) := by
    intro j
    have e1 : ∀ k, a j k ^ 2 = scaleWeight j ^ 2 *
        ⨍ x in cell z s i k, ‖cellMean z s (i + j) p x‖ ^ 2 := fun k => by
      simp only [a]
      rw [mul_pow, Real.sq_sqrt (by
        rw [cell, setAverage_square _ hs']
        exact smul_nonneg (by positivity) (integral_nonneg fun x => by positivity))]
      congr 1
      refine average_congr ?_
      filter_upwards [cellMean_cell_ae hs i j k p] with x hx
      rw [hx]
    have hi := integrable_norm_sq (memLp_cellMean (z := z) hs (i + j) p)
    have e2 := average_cells hs i hi
    rw [setAverage_square z hs, ← sq_sqN] at e2
    have e3 : ∑ k, ⨍ x in cell z s i k, ‖cellMean z s (i + j) p x‖ ^ 2 =
        (r * sqN z s (cellMean z s (i + j) p)) ^ 2 := by
      rw [mul_pow, hr, Real.sq_sqrt (by positivity), mul_assoc, ← smul_eq_mul (a := (s ^ 2)⁻¹), e2,
        smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
    simp_rw [e1]
    rw [← Finset.mul_sum, e3, ← mul_pow, Real.sqrt_sq (mul_nonneg (w0 j)
      (mul_nonneg (Real.sqrt_nonneg _) (sqN_nonneg _ _ _)))]
    have h1 := sqN_cellMean_le_cellNorm hσ0 hs hw.gradMemLp (i + j)
    have e4 : (3 : ℝ) ^ (σ * (i + j : ℕ)) = (3 : ℝ) ^ (σ * i) * (3 : ℝ) ^ (σ * j) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    rw [e4] at h1
    calc scaleWeight j * (r * sqN z s (cellMean z s (i + j) p))
        ≤ scaleWeight j * (r * ((3 : ℝ) ^ (σ * i) * (3 : ℝ) ^ (σ * j) * N)) := by
          have := w0 j; gcongr
      _ = _ := by ring
  have h2 := sqrt_sum_sq_tsum_le (hW.mul_left (r * (3 : ℝ) ^ (σ * i) * N)) ha
  rw [tsum_mul_left, ← hT] at h2
  -- the oscillation on one square
  have h3 : ∀ k, ⨍ x in cell z s i k, (w x - cellMean z s i w x) ^ 2 ≤
      (C * (s / 3 ^ i)) ^ 2 * (∑' j, a j k) ^ 2 := fun k => by
    have hk := (hP _ _ hs' w p).1 (H1Restrict.proof _ _ (isOpen_openSquare _ _)
      (cell_subset hs k) _ _ hw)
    have e1 : ⨍ x in cell z s i k, (w x - cellMean z s i w x) ^ 2 =
        ⨍ x in cell z s i k, (w x - ⨍ y in cell z s i k, w y) ^ 2 :=
      setAverage_congr_fun (measurableSet_cell k) (.of_forall fun x hx => by
        simp only [cellMean_of_mem hs w hx])
    rw [e1, ← mul_pow]
    exact (Real.sqrt_le_iff.1 hk).2
  have hi : IntegrableOn (fun x => (w x - cellMean z s i w x) ^ 2) (openSquare z s) :=
    (hw.memLp.sub (memLp_cellMean hs i w)).integrable_sq
  have e5 := average_cells hs i hi
  rw [setAverage_square z hs, smul_eq_mul, smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ (by positivity)] at e5
  have h4 : ∫ x in openSquare z s, (w x - cellMean z s i w x) ^ 2 ≤
      (C * T * s * (3 : ℝ) ^ (-((1 - σ) * i)) * N) ^ 2 := by
    rw [e5]
    calc s ^ 2 * (((9 : ℝ) ^ i)⁻¹ * ∑ k, ⨍ x in cell z s i k, (w x - cellMean z s i w x) ^ 2)
        ≤ s ^ 2 * (((9 : ℝ) ^ i)⁻¹ * ∑ k, (C * (s / 3 ^ i)) ^ 2 * (∑' j, a j k) ^ 2) := by
          gcongr with k; exact h3 k
      _ = s ^ 2 * ((9 : ℝ) ^ i)⁻¹ * (C * (s / 3 ^ i)) ^ 2 * √(∑ k, (∑' j, a j k) ^ 2) ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _), ← Finset.mul_sum]; ring
      _ ≤ s ^ 2 * ((9 : ℝ) ^ i)⁻¹ * (C * (s / 3 ^ i)) ^ 2 *
          (r * (3 : ℝ) ^ (σ * i) * N * T) ^ 2 := by
          gcongr
      _ = _ := by
          have e6 : (3 : ℝ) ^ (-((1 - σ) * i)) = (3 : ℝ) ^ (σ * i) / 3 ^ i := by
            rw [← Real.rpow_natCast 3 i, ← Real.rpow_sub (by norm_num)]; congr 1; ring
          have r2 : r ^ 2 = (9 : ℝ) ^ i * (s ^ 2)⁻¹ := Real.sq_sqrt (by positivity)
          have e7 : ∀ x y : ℝ, (r * x * N * T) ^ 2 * y = r ^ 2 * ((x * N * T) ^ 2 * y) :=
            fun x y => by ring
          rw [e6, mul_comm, e7, r2]
          field_simp
  have h5 := Real.sqrt_le_sqrt h4
  rw [Real.sqrt_sq (by positivity)] at h5
  refine h5.trans ?_
  gcongr
  linarith

end PlanarASD
