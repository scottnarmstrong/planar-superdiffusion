module

public import PlanarASD.Statements.Borderline.Means
import PlanarASD.Proofs.Borderline.Cells.Norm
import PlanarASD.Proofs.Borderline.Cells.Poincare
import PlanarASD.Proofs.Closing.Close2
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Inverse.AssemblyFixed
import PlanarASD.Proofs.Inverse.AssemblySobolev
import PlanarASD.Proofs.PDE.Resolvent.Basic
import PlanarASD.Proofs.PDE.Spaces.Equations
import PlanarASD.Proofs.PDE.Spaces.Facts
import PlanarASD.Proofs.PDE.Spaces.Skew

/-! # Lemma 11.3

Proof of `RoughSource`. On every square of `𝒟_i(B)` the function `v` is replaced by the solution
of the homogeneous equation with the same boundary values. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

open InverseAsm

namespace BCells

variable {z : Plane} {s ν : ℝ} {ψ : Plane → ℝ} {v : Plane → ℝ} {p : Plane → Plane}

/-- The two streams `ψ` and `-ψ` give adjoint matrices. -/
theorem inner_flux_neg (ν : ℝ) (ψ : Plane → ℝ) (p q : Plane → Plane) (x : Plane) :
    ⟪flux ν ψ q x, p x⟫ = ⟪flux ν (fun y => -ψ y) p x, q x⟫ := by
  simp only [flux, inner_add_left, real_inner_smul_left]
  rw [inner_rot_left (q x) (p x), real_inner_comm (p x) (q x)]
  ring

/-- The replacement on the squares of `𝒟_i(B)`, proof of Lemma 11.3: `r` is the gradient of
`h_i - v`. -/
private theorem exists_replacement (hs : 0 < s) (hν : 0 < ν)
    (hψ : ContinuousOn ψ (closedSquare z s))
    (hv : IsH1 (openSquare z s) v p) (i : ℕ) :
    ∃ (w : Plane → ℝ) (r : Plane → Plane), IsH10 (openSquare z s) w r ∧
      (∀ k, ∫ x in cell z s i k, r x = 0) ∧
      (∀ k, ∃ u, IsWeakSolution (cell z s i k) ν ψ 0 u (fun x => p x + r x)) ∧
      ν * ∫ x in openSquare z s, ‖p x + r x‖ ^ 2 =
        ∫ x in openSquare z s, ⟪flux ν (fun y => -ψ y) p x, p x + r x⟫ := by
  have hψm := memLp_top_of_continuousOn hψ
  have hoc : ∀ k : Fin 2 → Fin (3 ^ i), IsOpen (cell z s i k) := fun k => isOpen_openSquare _ _
  have hvk : ∀ k : Fin 2 → Fin (3 ^ i), IsH1 (cell z s i k) v p := fun k =>
    H1Restrict.proof _ _ (hoc k) (cell_subset hs k) v p hv
  have hD : ∀ k : Fin 2 → Fin (3 ^ i), ∃ u q, IsH10 (cell z s i k) (u - v) (q - p) ∧
      IsH1 (cell z s i k) u q ∧ ∀ w r, IsH10 (cell z s i k) w r →
        ∫ x in cell z s i k, ⟪flux ν ψ q x, r x⟫ = 0 := fun k => by
    obtain ⟨u, q, h1, h2, h3, -⟩ := DirichletProblem.proof _ (hoc k)
      (isBounded_openSquare _ _) ν hν ψ (memLp_top_of_continuousOn (continuousOn_cell hs hψ k))
      v p (hvk k) (fun _ => 0) (fun _ => 0) MemLp.zero' MemLp.zero'
    exact ⟨u, q, h1, h2, fun w r h => by simpa using h3 w r h⟩
  choose u q h10 h1 heq using hD
  let w : Plane → ℝ := ∑ k, (cell z s i k).indicator (u k - v)
  let r : Plane → Plane := ∑ k, (cell z s i k).indicator (q k - p)
  have hw : IsH10 (openSquare z s) w r := by
    have : ∀ t : Finset (Fin 2 → Fin (3 ^ i)), IsH10 (openSquare z s)
        (∑ k ∈ t, (cell z s i k).indicator (u k - v))
        (∑ k ∈ t, (cell z s i k).indicator (q k - p)) := fun t => by
      induction t using Finset.cons_induction with
      | empty => exact Resolvent.isH10_zero
      | cons k t hk ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (H10Extend.proof _ _ (hoc k) (isOpen_openSquare z s) (cell_subset hs k) _ _
          (h10 k)).add ih
    exact this _
  have hval : ∀ {E : Type} [NormedAddCommGroup E] (f : (Fin 2 → Fin (3 ^ i)) → Plane → E),
      ∀ k, ∀ x ∈ cell z s i k, (∑ k, (cell z s i k).indicator (f k)) x = f k x := by
    intro E _ f k x hx
    rw [Finset.sum_apply]
    refine (Finset.sum_eq_single k ?_ ?_).trans (indicator_of_mem hx _)
    · intro k' _ hk
      exact indicator_of_notMem (fun h => Set.disjoint_left.1 (cell_disjoint hs hk) h hx) _
    · simp
  have hr : ∀ k, ∀ x ∈ cell z s i k, r x = q k x - p x := fun k x hx => hval _ k x hx
  have hpr : ∀ k, ∀ x ∈ cell z s i k, p x + r x = q k x := fun k x hx => by
    rw [hr k x hx]; abel
  refine ⟨w, r, hw, fun k => ?_, fun k => ⟨u k, ?_⟩, ?_⟩
  · rw [setIntegral_congr_fun (measurableSet_cell k) (hr k)]
    exact H10MeanGrad.proof _ (hoc k) (isBounded_openSquare _ _) _ _ (h10 k)
  · refine ⟨(h1 k).congr_ae .rfl ?_, fun φ ρ hφ => ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_cell k)] with x hx using (hpr k x hx).symm
    · rw [show ∫ x in cell z s i k, (0 : Plane → ℝ) x * φ x = 0 by simp, ← heq k φ ρ hφ]
      refine setIntegral_congr_fun (measurableSet_cell k) fun x hx => ?_
      simp only [flux, hpr k x hx]
  · have hm : MemLp (fun x => p x + r x) 2 (volume.restrict (openSquare z s)) :=
      hv.gradMemLp.add hw.gradMemLp
    have hF : MemLp (flux ν (fun y => -ψ y) p) 2 (volume.restrict (openSquare z s)) :=
      memLp_flux hψm.neg hv.gradMemLp
    rw [integral_cells hs i (integrable_norm_sq hm), integral_cells hs i (integrable_inner hF hm),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hψk := memLp_top_of_continuousOn (continuousOn_cell hs hψ k)
    have hFk := memLp_flux (ν := ν) hψk (h1 k).gradMemLp
    have h2 : ∫ x in cell z s i k, ⟪flux ν ψ (q k) x, q k x⟫ =
        ∫ x in cell z s i k, ⟪flux ν ψ (q k) x, p x⟫ := by
      have h3 := heq k _ _ (h10 k)
      simp only [Pi.sub_apply, inner_sub_right] at h3
      exact sub_eq_zero.1 ((integral_sub (integrable_inner hFk (h1 k).gradMemLp)
        (integrable_inner hFk (hvk k).gradMemLp)).symm.trans h3)
    simp only [Spaces.inner_flux_self, inner_flux_neg ν ψ p (q k)] at h2
    rw [integral_const_mul] at h2
    refine (congrArg (ν * ·) (setIntegral_congr_fun (measurableSet_cell k) fun x hx => ?_)).trans
      (h2.trans (setIntegral_congr_fun (measurableSet_cell k) fun x hx => ?_))
    · simp only [hpr k x hx]
    · simp only [hpr k x hx]

/-- On finer squares the replacement is still a solution, and (5.3) applies, proof of Lemma 11.3. -/
private theorem sqN_replacement_le {σ a : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hν : 0 < ν)
    (hψ : ContinuousOn ψ (closedSquare z s))
    (hC : ∀ (i : ℕ) (k : Fin 2 → Fin (3 ^ i)),
      coarseNorm (cell z s i k) ν ψ ≤ a ^ 2 * (3 : ℝ) ^ (2 * σ * i))
    {P : Plane → Plane} (hP : MemLp P 2 (volume.restrict (openSquare z s))) (i j : ℕ)
    (hsol : ∀ k, ∃ u, IsWeakSolution (cell z s i k) ν ψ 0 u P) :
    sqN z s (cellMean z s (i + j) P) ≤
      a * (3 : ℝ) ^ (σ * (i + j : ℕ)) * √(ν * ∫ x in openSquare z s, ‖P x‖ ^ 2) := by
  have hs' := side_pos hs i
  have h1 : ∀ k : Fin 2 → Fin (3 ^ i), ∫ x in cell z s i k, ‖cellMean z s (i + j) P x‖ ^ 2 ≤
      a ^ 2 * (3 : ℝ) ^ (2 * σ * (i + j : ℕ)) * (ν * ∫ x in cell z s i k, ‖P x‖ ^ 2) := by
    intro k
    obtain ⟨u, hu⟩ := hsol k
    have h2 := CellMeans.proof _ _ ν hs' hν ψ (continuousOn_cell hs hψ k) u P hu j
    have h3 : (⨆ k', coarseNorm (cell (subCentre z s (3 ^ i) k) (s / 3 ^ i) j k') ν ψ) ≤
        a ^ 2 * (3 : ℝ) ^ (2 * σ * (i + j : ℕ)) := ciSup_le fun k' => by
      obtain ⟨m, hm⟩ := cell_cell z s i j k k'
      rw [hm]; exact hC _ m
    rw [setAverage_square _ hs', setAverage_square _ hs', smul_eq_mul, smul_eq_mul] at h2
    have h4 : ∫ x in cell z s i k, ‖cellMean z s (i + j) P x‖ ^ 2 =
        ∫ x in cell z s i k, ‖cellMean (subCentre z s (3 ^ i) k) (s / 3 ^ i) j P x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [cellMean_cell_ae hs i j k P] with x hx
      rw [hx]
    rw [h4]
    have h0 : 0 ≤ ∫ x in cell z s i k, ‖P x‖ ^ 2 := integral_nonneg fun x => by positivity
    have h5 := h2.trans (mul_le_mul_of_nonneg_right h3 (by
      have : 0 ≤ ∫ x in openSquare (subCentre z s (3 ^ i) k) (s / 3 ^ i), ‖P x‖ ^ 2 := h0
      positivity))
    rw [inv_mul_le_iff₀ (by positivity)] at h5
    refine h5.trans (le_of_eq ?_)
    rw [cell]
    field_simp
  have e : (3 : ℝ) ^ (2 * σ * (i + j : ℕ)) = ((3 : ℝ) ^ (σ * (i + j : ℕ))) ^ 2 := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (σ * (i + j : ℕ))), ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have I0 : 0 ≤ ν * ∫ x in openSquare z s, ‖P x‖ ^ 2 :=
    mul_nonneg hν.le (integral_nonneg fun x => by positivity)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [integral_cells hs i (integrable_norm_sq (memLp_cellMean hs _ P)), mul_pow, mul_pow,
    Real.sq_sqrt I0, integral_cells hs i (integrable_norm_sq hP), Finset.mul_sum, Finset.mul_sum,
    ← e]
  exact Finset.sum_le_sum fun k _ => h1 k

end BCells

open BCells

/-- **Lemma 11.3**. -/
theorem RoughSource.proof : RoughSource.Stmt := by
  intro σ hσ z s ν a b hs hν ha hb ψ hψ hC v p hv hsrc
  choose w r hw hmean hsol hen using exists_replacement hs hν hψ hv
  let P : ℕ → Plane → Plane := fun i x => p x + r i x
  have hp := hv.gradMemLp
  have hPm : ∀ i, MemLp (P i) 2 (volume.restrict (openSquare z s)) :=
    fun i => hp.add (hw i).gradMemLp
  have hψm := memLp_top_of_continuousOn hψ
  have hF : MemLp (flux ν (fun y => -ψ y) p) 2 (volume.restrict (openSquare z s)) :=
    memLp_flux hψm.neg hp
  let Y : ℕ → ℝ := fun i => √(ν * ∫ x in openSquare z s, ‖P i x‖ ^ 2)
  have I0 : ∀ f : Plane → Plane, 0 ≤ ν * ∫ x in openSquare z s, ‖f x‖ ^ 2 := fun f =>
    mul_nonneg hν.le (integral_nonneg fun x => by positivity)
  have Ysq : ∀ i, Y i ^ 2 = ν * ∫ x in openSquare z s, ‖P i x‖ ^ 2 := fun i => Real.sq_sqrt (I0 _)
  have Y0 : ∀ i, 0 ≤ Y i := fun i => Real.sqrt_nonneg _
  -- the supremum is finite
  have hbdd : BddAbove (range Y) := by
    refine ⟨√ν * (sqN z s (flux ν (fun y => -ψ y) p) / ν), ?_⟩
    rintro _ ⟨i, rfl⟩
    have h1 : ν * sqN z s (P i) ^ 2 ≤ sqN z s (flux ν (fun y => -ψ y) p) * sqN z s (P i) := by
      rw [sq_sqN]
      exact (hen i).trans_le ((le_abs_self _).trans (abs_integral_inner_le_sqN hF (hPm i)))
    have h2 : sqN z s (P i) ≤ sqN z s (flux ν (fun y => -ψ y) p) / ν := by
      rw [le_div_iff₀ hν]
      rcases (sqN_nonneg z s (P i)).eq_or_lt with h | h
      · rw [← h, zero_mul]; exact sqN_nonneg _ _ _
      · exact le_of_mul_le_mul_right (by linarith) h
    change √(ν * ∫ x in openSquare z s, ‖P i x‖ ^ 2) ≤ _
    rw [Real.sqrt_mul hν.le]
    exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  set Z := ⨆ i, Y i with hZ
  have YZ : ∀ i, Y i ≤ Z := fun i => le_ciSup hbdd i
  have Z0 : 0 ≤ Z := (Y0 0).trans (YZ 0)
  -- the means of `∇h_i`
  have hPk : ∀ i k, i ≤ k → sqN z s (cellMean z s k (P i)) ≤ (3 : ℝ) ^ (σ * k) * (a * Z) := by
    intro i k hik
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
    refine (sqN_replacement_le ha hs hν hψ hC (hPm i) i j (hsol i)).trans ?_
    calc _ ≤ a * (3 : ℝ) ^ (σ * (i + j : ℕ)) * Z :=
          mul_le_mul_of_nonneg_left (YZ i) (by positivity)
      _ = _ := by ring
  have hadd : ∀ i k, ∀ᵐ x ∂volume.restrict (openSquare z s),
      cellMean z s k (P i) x = cellMean z s k p x + cellMean z s k (r i) x := fun i k => by
    filter_upwards [ae_mem_cell hs k] with x hx
    obtain ⟨m, hm⟩ := hx
    have : IsFiniteMeasure (volume.restrict (cell z s k m)) :=
      isFiniteMeasure_square (subCentre z s (3 ^ k) m) (side_pos hs k)
    rw [cellMean_of_mem hs _ hm, cellMean_of_mem hs _ hm, cellMean_of_mem hs _ hm, cell,
      setAverage_square _ (side_pos hs k), setAverage_square _ (side_pos hs k),
      setAverage_square _ (side_pos hs k), ← smul_add]
    congr 1
    exact integral_add ((memLp_cell hs hp m).integrable one_le_two)
      ((memLp_cell hs (hw i).gradMemLp m).integrable one_le_two)
  have hr0 : ∀ i, ∀ᵐ x ∂volume.restrict (openSquare z s), cellMean z s i (r i) x = 0 := fun i => by
    filter_upwards [ae_mem_cell hs i] with x hx
    obtain ⟨m, hm⟩ := hx
    rw [cellMean_of_mem hs _ hm, cell, setAverage_square _ (side_pos hs i)]
    exact (congrArg _ (hmean i m)).trans (smul_zero _)
  have hpk : ∀ k, sqN z s (cellMean z s k p) ≤ (3 : ℝ) ^ (σ * k) * (a * Z) := fun k => by
    refine le_trans (le_of_eq (sqN_congr ?_)) (hPk k k le_rfl)
    filter_upwards [hadd k k, hr0 k] with x h1 h2
    rw [h1, h2, add_zero]
  have hvZ : cellNorm σ z s p ≤ a * Z := cellNorm_le hpk
  have hφZ : ∀ i, cellNorm σ z s (r i) ≤ 2 * a * Z := fun i => cellNorm_le fun k => by
    rcases le_total k i with hk | hk
    · -- the means over larger squares vanish
      have hc : IsCellConst z s i (cellMean z s k (r i)) := by
        have h0 : ∀ j, IsCellConst z s (k + j) (cellMean z s k (r i)) := fun j => by
          induction j with
          | zero => exact isCellConst_cellMean hs k _
          | succ j ih => exact ih.succ hs
        simpa only [Nat.add_sub_cancel' hk] using h0 (i - k)
      have hm := memLp_cellMean (z := z) hs k (r i)
      have h1 := integral_inner_cellMean hs hc hm (hw i).gradMemLp
      have h2 := integral_inner_cellMean hs (isCellConst_cellMean hs k (r i)) hm (hw i).gradMemLp
      have h3 : ∫ x in openSquare z s, ⟪cellMean z s k (r i) x, cellMean z s i (r i) x⟫ = 0 :=
        integral_eq_zero_of_ae (by filter_upwards [hr0 i] with x hx; simp [hx])
      have h4 : sqN z s (cellMean z s k (r i)) = 0 := by
        unfold sqN
        simp only [← real_inner_self_eq_norm_sq]
        rw [h2, ← h1, h3, Real.sqrt_zero]
      rw [h4]; positivity
    · have h1 : sqN z s (cellMean z s k (r i)) =
          sqN z s (fun x => cellMean z s k (P i) x - cellMean z s k p x) := sqN_congr (by
        filter_upwards [hadd i k] with x hx
        rw [hx, add_sub_cancel_left])
      rw [h1]
      refine (sqN_sub_le (memLp_cellMean hs k _) (memLp_cellMean hs k _)).trans ?_
      calc _ ≤ (3 : ℝ) ^ (σ * k) * (a * Z) + (3 : ℝ) ^ (σ * k) * (a * Z) :=
            add_le_add (hPk i k hk) (hpk k)
        _ = _ := by ring
  -- the energies
  set V := √(ν * ∫ x in openSquare z s, ‖p x‖ ^ 2) with hV
  have V0 : 0 ≤ V := Real.sqrt_nonneg _
  have hE : ∀ i, Y i ^ 2 ≤ V ^ 2 + b * (2 * a * Z) := fun i => by
    rw [Ysq, hV, Real.sq_sqrt (I0 p), hen i]
    simp only [inner_add_right]
    rw [integral_add (integrable_inner hF hp) (integrable_inner hF (hw i).gradMemLp)]
    simp only [Spaces.inner_flux_self]
    rw [integral_const_mul]
    refine add_le_add le_rfl ((le_abs_self _).trans ((hsrc _ _ (hw i)).trans ?_))
    exact mul_le_mul_of_nonneg_left (hφZ i) hb
  have hZ1 : Z ≤ √(V ^ 2 + b * (2 * a * Z)) := ciSup_le fun i => Real.le_sqrt_of_sq_le (hE i)
  have hZ2 : Z ^ 2 ≤ V ^ 2 + b * (2 * a * Z) := by
    have h := pow_le_pow_left₀ Z0 hZ1 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hZ3 : Z ≤ V + 2 * a * b := by
    by_contra h
    push Not at h
    have : 0 ≤ a * b := mul_nonneg ha hb
    nlinarith
  calc _ ≤ a * Z := hvZ
    _ ≤ a * (V + 2 * a * b) := mul_le_mul_of_nonneg_left hZ3 ha
    _ = _ := by ring

end PlanarASD
