module

public import PlanarASD.Proofs.Inverse.AssemblySources

/-! Assembly of Lemma 5.6 from (5.6), `MultiscalePoincare` and `CellsToLines`. The paper uses its
Lemma 5.5(i) in place of `CellsToLines`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

open InverseAsm

namespace InverseAsm

/-- A square of `𝒟_i(S')` for `S' ∈ 𝒟_j(S)` is a square of `𝒟_{j+i}(S)`. -/
theorem cell_cell (z : Plane) (l : ℝ) (j i : ℕ) (k : Fin 2 → Fin (3 ^ j))
    (k' : Fin 2 → Fin (3 ^ i)) :
    ∃ m : Fin 2 → Fin (3 ^ (j + i)),
      cell (subCentre z l (3 ^ j) k) (l / 3 ^ j) i k' = cell z l (j + i) m := by
  have hlt : ∀ a, 3 ^ i * (k a : ℕ) + k' a < 3 ^ (j + i) := fun a => by
    have h1 := (k a).2
    have h2 := (k' a).2
    calc 3 ^ i * (k a : ℕ) + k' a < 3 ^ i * (k a : ℕ) + 3 ^ i := by omega
      _ = 3 ^ i * ((k a : ℕ) + 1) := by ring
      _ ≤ 3 ^ i * 3 ^ j := Nat.mul_le_mul_left _ h1
      _ = 3 ^ (j + i) := by ring
  refine ⟨fun a => ⟨3 ^ i * (k a : ℕ) + k' a, hlt a⟩, ?_⟩
  have hc : subCentre (subCentre z l (3 ^ j) k) (l / 3 ^ j) (3 ^ i) k' =
      subCentre z l (3 ^ (j + i)) fun a => ⟨3 ^ i * (k a : ℕ) + k' a, hlt a⟩ := by
    ext a
    rw [subCentre_apply, subCentre_apply, subCentre_apply]
    push_cast
    rw [pow_add]
    field_simp
    ring
  rw [cell, cell, hc, div_div, ← pow_add]

theorem summable_weight_rpow {σ : ℝ} (hσ : σ < 1) :
    Summable fun j : ℕ => scaleWeight j * (3 : ℝ) ^ (σ * j) := by
  set r : ℝ := 3⁻¹ * (3 : ℝ) ^ σ with hr
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := by
    have : (3 : ℝ) ^ σ < 3 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hσ
    rw [Real.rpow_one] at this
    rw [hr]; linarith
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos r0]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).summable.add
    (hasSum_geometric_of_norm_lt_one hn).summable
  refine h.congr fun j => ?_
  rw [scaleWeight, hr, mul_pow, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  ring

end InverseAsm

/-- Lemma 5.6. -/
theorem SquaresToSobolev.proof_of (hC : CellMeans.Stmt) (hP : MultiscalePoincare.Stmt)
    (hL : CellsToLines.Stmt) (hQ : LinesToSquare.Stmt) (hR : H1Restrict.Stmt)
    (hE : H10Extend.Stmt) : SquaresToSobolev.Stmt := by
  obtain ⟨C, C0, hP⟩ := hP
  intro σ s hσ0 hσ1 hs hsσ
  obtain ⟨C₁, C1, hL⟩ := hL s (1 - σ) hs hsσ (by linarith)
  obtain ⟨C₂, C2, hQ⟩ := hQ s hs (by linarith)
  have hW := summable_weight_rpow hσ1
  set W := ∑' j : ℕ, scaleWeight j * (3 : ℝ) ^ (σ * j) with hWd
  have W0 : 0 ≤ W := tsum_nonneg fun j => mul_nonneg (scaleWeight_pos j).le (by positivity)
  refine ⟨(1 + C₂ * C₁) * (C * W) ^ 2 + 1, by positivity, fun z ν M hν hM ψ hψ hN u p hu => ?_⟩
  have one : (0 : ℝ) < 1 := one_pos
  have three : (0 : ℝ) < 3 := by norm_num
  have : IsFiniteMeasure (volume.restrict (openSquare z 1)) := isFiniteMeasure_square z one
  have avg : ∀ g : Plane → ℝ, ⨍ x in openSquare z 1, g x = ∫ x in openSquare z 1, g x :=
    fun g => by rw [setAverage_square z one]; simp
  set G := ν * ∫ x in openSquare z 1, ‖p x‖ ^ 2 with hG
  have G0 : 0 ≤ G := mul_nonneg hν.le (integral_nonneg fun x => by positivity)
  set A := C * W * M * √G with hA
  have A0 : 0 ≤ A := by positivity
  have A2 : A ^ 2 = (C * W) ^ 2 * M ^ 2 * G := by
    rw [hA, mul_pow, Real.sq_sqrt G0]; ring
  -- the oscillation in one square
  have osc : ∀ (j : ℕ) (k : Fin 2 → Fin (3 ^ j)),
      ⨍ x in cell z 1 j k, (u x - ⨍ y in cell z 1 j k, u y) ^ 2 ≤
        (C * W * M) ^ 2 * (3 : ℝ) ^ (-(2 * (1 - σ) * j)) *
          (ν * ⨍ x in cell z 1 j k, ‖p x‖ ^ 2) := by
    intro j k
    have hj := side_pos one j
    have hc := continuousOn_cell one hψ k
    have hsol := sol_restrict hR hE (isOpen_openSquare z 1) (isOpen_openSquare _ _)
      (cell_subset one k) hu
    set g := ν * ⨍ x in cell z 1 j k, ‖p x‖ ^ 2 with hg
    have g0 : 0 ≤ g := mul_nonneg hν.le (average_sq_nonneg _ hj p)
    have h1 := (hP _ _ hj u p).1 hsol.toIsH1
    have h2 : ∀ i : ℕ, scaleWeight i * √(⨍ x in cell z 1 j k,
        ‖cellMean (subCentre z 1 (3 ^ j) k) (1 / 3 ^ j) i p x‖ ^ 2) ≤
        M * (3 : ℝ) ^ (σ * j) * √g * (scaleWeight i * (3 : ℝ) ^ (σ * i)) := by
      intro i
      have h3 := hC _ _ ν hj hν ψ hc u p hsol i
      have h4 : ⨆ k', coarseNorm (cell (subCentre z 1 (3 ^ j) k) (1 / 3 ^ j) i k') ν ψ ≤
          (M * (3 : ℝ) ^ (σ * j) * (3 : ℝ) ^ (σ * i)) ^ 2 := by
        refine ciSup_le fun k' => ?_
        obtain ⟨m, hm⟩ := cell_cell z 1 j i k k'
        rw [hm]
        refine (hN _ m).trans (le_of_eq ?_)
        have e1 : M * (3 : ℝ) ^ (σ * j) * (3 : ℝ) ^ (σ * i) = M * (3 : ℝ) ^ (σ * (j + i : ℕ)) := by
          rw [mul_assoc, ← Real.rpow_add three]
          congr 2; push_cast; ring
        rw [e1, mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul three.le]
        congr 2; push_cast; ring
      have h5 := Real.sqrt_le_sqrt (h3.trans (mul_le_mul_of_nonneg_right h4 g0))
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h5
      calc _ ≤ scaleWeight i * (M * (3 : ℝ) ^ (σ * j) * (3 : ℝ) ^ (σ * i) * √g) :=
            mul_le_mul_of_nonneg_left h5 (scaleWeight_pos i).le
        _ = _ := by ring
    have s1 := hW.mul_left (M * (3 : ℝ) ^ (σ * j) * √g)
    have s2 := (Summable.of_nonneg_of_le (fun i => mul_nonneg (scaleWeight_pos i).le
      (Real.sqrt_nonneg _)) h2 s1).tsum_le_tsum h2 s1
    rw [tsum_mul_left, ← hWd] at s2
    have h6 := h1.trans (mul_le_mul_of_nonneg_left s2 (by positivity))
    have h7 := (Real.sqrt_le_iff.1 h6).2
    refine h7.trans (le_of_eq ?_)
    have e1 : (3 : ℝ) ^ (-(2 * (1 - σ) * j)) = ((1 / 3 ^ j) * (3 : ℝ) ^ (σ * j)) ^ 2 := by
      rw [one_div, ← Real.rpow_natCast 3 j, ← Real.rpow_neg three.le,
        ← Real.rpow_add three, ← Real.rpow_natCast (_ ^ _) 2,
        ← Real.rpow_mul three.le]
      congr 1; push_cast; ring
    rw [e1]
    simp only [mul_pow, Real.sq_sqrt g0]
    ring
  have hu2 := hu.memLp
  -- the oscillation at the scale `j`
  have oscj : ∀ j : ℕ, ∫ x in openSquare z 1, (u x - cellMean z 1 j u x) ^ 2 ≤
      A ^ 2 * (3 : ℝ) ^ (-(2 * (1 - σ) * j)) := by
    intro j
    have hmean : MemLp (cellMean z 1 j u) 2 (volume.restrict (openSquare z 1)) := by
      unfold cellMean
      exact memLp_finsetSum _ fun k _ => (memLp_const _).indicator (measurableSet_cell k)
    have hi : IntegrableOn (fun x => (u x - cellMean z 1 j u x) ^ 2) (openSquare z 1) := by
      have := (hu2.sub hmean).integrable_norm_pow (p := 2) (by norm_num)
      simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] at this
      exact this
    rw [← avg, average_cells one j hi, smul_eq_mul]
    have e1 : ∀ k, ⨍ x in cell z 1 j k, (u x - cellMean z 1 j u x) ^ 2 =
        ⨍ x in cell z 1 j k, (u x - ⨍ y in cell z 1 j k, u y) ^ 2 := fun k =>
      setAverage_congr_fun (measurableSet_cell k) (Filter.Eventually.of_forall fun x hx => by
        simp only [cellMean_of_mem one u hx])
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      (e1 k).le.trans (osc j k)) (by positivity)).trans (le_of_eq ?_)
    have e2 := average_cells one j (integrable_sq hu.gradMemLp)
    rw [avg, smul_eq_mul] at e2
    rw [A2, hG, e2, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have l1 := hL z A u p A0 hu.toIsH1 oscj
  have l2 := (hQ z 1 one u hu2.aestronglyMeasurable).trans (mul_le_mul_right l1 _)
  have l3 : ∫⁻ x in openSquare z 1, ENNReal.ofReal (|u x - ⨍ y in openSquare z 1, u y| ^ 2) ≤
      ENNReal.ofReal (A ^ 2) := by
    have hi : IntegrableOn (fun x => (u x - ⨍ y in openSquare z 1, u y) ^ 2) (openSquare z 1) := by
      have := (hu2.sub (memLp_const (⨍ y in openSquare z 1, u y))).integrable_norm_pow
        (p := 2) (by norm_num)
      simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] at this
      exact this
    simp only [sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := osc 0 fun _ => ⟨0, by norm_num⟩
    simp only [cell_zero, avg] at h0
    simp only [avg]
    refine h0.trans (le_of_eq ?_)
    rw [A2, hG, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]; ring
  rw [hsNormSq]
  have e3 : hsSeminormSq s (openSquare z 1) (fun x => u x - ⨍ y in openSquare z 1, u y) =
      hsSeminormSq s (openSquare z 1) u := by simp only [hsSeminormSq, sub_sub_sub_cancel_right]
  rw [e3]
  refine (add_le_add l3 l2).trans ?_
  rw [← ENNReal.ofReal_mul C2.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [A2]
  have : 0 ≤ M ^ 2 * G := by positivity
  linarith

end PlanarASD
