module

public import PlanarASD.Statements.Density.LargeSquares
import PlanarASD.Proofs.Density.Squares.Bound
import PlanarASD.Proofs.Closing.Close2
import PlanarASD.Proofs.Inverse.AssemblySobolev

/-! `LocalInverse.Stmt`, Lemma 12.5 and its proof: the moments of `A_P`. One supremum
over all triadic squares of the unit square bounds all the numbers `K_ν(S)`, so no norm of a sum is
needed. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

namespace Squares

/-- The sum of the weights with a power `3^{α j}`, `α < 1`. -/
noncomputable def weightSum (α : ℝ) : ℝ := ∑' j : ℕ, scaleWeight j * (3 : ℝ) ^ (α * j)

theorem three_rpow_add (α : ℝ) (i j : ℕ) :
    (3 : ℝ) ^ (α * (i + j : ℕ)) = 3 ^ (α * i) * 3 ^ (α * j) := by
  rw [Nat.cast_add, mul_add, Real.rpow_add three_pos]

/-- A series with the weights is at most the weighted sum of the bounds of its terms. -/
theorem tsum_weight_le {α B : ℝ} (hα : α < 1) {a : ℕ → ℝ}
    (ha : Summable fun j => scaleWeight j * a j) (h : ∀ j, a j ≤ B * (3 : ℝ) ^ (α * j)) :
    ∑' j, scaleWeight j * a j ≤ B * weightSum α := by
  have hs := (InverseAsm.summable_weight_rpow hα).mul_left B
  rw [weightSum, ← tsum_mul_left]
  refine ha.tsum_le_tsum (fun j => ?_) hs
  refine (mul_le_mul_of_nonneg_left (h j) (scaleWeight_nonneg j)).trans_eq ?_
  ring

/-- If `√|C_ν(T)| ≤ S 3^{α n}` for every square `T` of level `n` of the unit square, then every
`K_ν` of a square of level `j` is at most `S 3^{α j}` times a constant. -/
theorem cellSumK_le {α ν S : ℝ} (hα : α < 1) (hν : 0 < ν) (z : Plane) (f : C(Plane, ℝ))
    (h : ∀ (n : ℕ) (m : Fin 2 → Fin (3 ^ n)),
      √(coarseNorm (cell z 1 n m) ν f) ≤ S * (3 : ℝ) ^ (α * n))
    (j : ℕ) (k : Fin 2 → Fin (3 ^ j)) :
    cellSumK (subCentre z 1 (3 ^ j) k) (1 / 3 ^ j) ν f ≤
      S * weightSum α ^ 2 * (3 : ℝ) ^ (α * j) := by
  have hl : (0 : ℝ) < 1 / 3 ^ j := by positivity
  set z' := subCentre z 1 (3 ^ j) k with hz'
  have hB : ∀ (i : ℕ) (k' : Fin 2 → Fin (3 ^ i)),
      cellSumB (subCentre z' (1 / 3 ^ j) (3 ^ i) k') (1 / 3 ^ j / 3 ^ i) ν f ≤
        S * (3 : ℝ) ^ (α * j) * weightSum α * (3 : ℝ) ^ (α * i) := by
    intro i k'
    have hl' : (0 : ℝ) < 1 / 3 ^ j / 3 ^ i := by positivity
    refine (tsum_weight_le (B := S * (3 : ℝ) ^ (α * j) * (3 : ℝ) ^ (α * i)) hα
      (BKBounds.proof (subCentre z' (1 / 3 ^ j) (3 ^ i) k') (1 / 3 ^ j / 3 ^ i) ν hl' hν f
        f.continuous.continuousOn).1 fun m => ciSup_le fun k'' => ?_).trans_eq (by ring)
    obtain ⟨b1, hb1⟩ := InverseAsm.cell_cell z' (1 / 3 ^ j) i m k' k''
    obtain ⟨b2, hb2⟩ := InverseAsm.cell_cell z 1 j (i + m) k b1
    rw [hb1, hz', hb2]
    refine (h _ b2).trans_eq ?_
    rw [three_rpow_add, three_rpow_add]
    ring
  refine (tsum_weight_le (B := S * (3 : ℝ) ^ (α * j) * weightSum α) hα
    (BKBounds.proof z' (1 / 3 ^ j) ν hl hν f f.continuous.continuousOn).2.1
    fun i => ciSup_le (hB i)).trans_eq (by ring)

/-- The normalised number of the square `m` of level `n`. -/
noncomputable def cellNumber (α ν H : ℝ) (z : Plane) (f : Plane → ℝ) (n : ℕ)
    (m : Fin 2 → Fin (3 ^ n)) : ℝ :=
  √(coarseNorm (cell z 1 n m) ν f) / ((3 : ℝ) ^ (α * n) * √H)

theorem cellNumber_nonneg (α ν H : ℝ) (z : Plane) (f : Plane → ℝ) (n : ℕ)
    (m : Fin 2 → Fin (3 ^ n)) : 0 ≤ cellNumber α ν H z f n m := by
  unfold cellNumber; positivity

/-- `A_P` is at most a constant times the supremum of the normalised numbers, or one. -/
theorem localBound_le {ν H σ ζ : ℝ} (hα : σ / 2 + ζ < 1) (hν : 0 < ν) (hH : 0 < H) (z : Plane)
    (f : C(Plane, ℝ)) :
    localBound ν H σ ζ z f ≤ max 1 (ENNReal.ofReal (weightSum (σ / 2 + ζ) ^ 2) *
      ⨆ (n : ℕ) (m : Fin 2 → Fin (3 ^ n)),
        ENNReal.ofReal (cellNumber (σ / 2 + ζ) ν H z f n m)) := by
  set α := σ / 2 + ζ with hαd
  set X := ⨆ (n : ℕ) (m : Fin 2 → Fin (3 ^ n)), ENNReal.ofReal (cellNumber α ν H z f n m) with hX
  have hsH : (0 : ℝ) < √H := Real.sqrt_pos.2 hH
  refine max_le_max le_rfl (iSup_le fun j => iSup_le fun k => ?_)
  rcases eq_or_ne X ∞ with htop | htop
  · rcases eq_or_lt_of_le (sq_nonneg (weightSum α)) with h0 | h0
    · have hW : weightSum α = 0 := by
        exact pow_eq_zero_iff two_ne_zero |>.1 h0.symm
      have h1 : scaleWeight 0 * (3 : ℝ) ^ (α * (0 : ℕ)) ≤ weightSum α :=
        (InverseAsm.summable_weight_rpow hα).le_tsum 0 fun i _ =>
          mul_nonneg (scaleWeight_nonneg i) (by positivity)
      rw [hW] at h1
      norm_num [scaleWeight] at h1
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 h0).ne']
      exact le_top
  have h : ∀ (n : ℕ) (m : Fin 2 → Fin (3 ^ n)),
      √(coarseNorm (cell z 1 n m) ν f) ≤ X.toReal * √H * (3 : ℝ) ^ (α * n) := by
    intro n m
    have h1 : ENNReal.ofReal (cellNumber α ν H z f n m) ≤ X :=
      le_iSup_of_le n (le_iSup_of_le m le_rfl)
    have h2 := (ENNReal.ofReal_le_iff_le_toReal htop).1 h1
    rw [cellNumber, div_le_iff₀ (by positivity)] at h2
    exact h2.trans_eq (by ring)
  have h1 := cellSumK_le hα hν z f h j k
  have h2 : ((3 : ℝ) ^ j) ^ α = (3 : ℝ) ^ (α * j) := by
    rw [← Real.rpow_natCast 3 j, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hαd, h2, div_le_iff₀ (by positivity)]
  exact h1.trans_eq (by ring)

theorem max_one_rpow_le {a : ℝ≥0∞} {q p : ℝ} (hqp : q ≤ p) :
    max 1 a ^ q ≤ 1 + a ^ p := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, ENNReal.one_rpow]
    exact le_self_add
  · rw [max_eq_right h]
    exact (ENNReal.rpow_le_rpow_of_exponent_le h hqp).trans le_add_self

theorem isTriadic_inv_pow (n : ℕ) : IsTriadic (1 / 3 ^ n) :=
  ⟨-n, by rw [zpow_neg, zpow_natCast, one_div]⟩

theorem measurable_coarseNorm_cell {Ω : Type*} [MeasurableSpace Ω] {ψ : Ω → C(Plane, ℝ)}
    (hψ : Measurable ψ) {ν : ℝ} (hν : 0 < ν) (z : Plane) (n : ℕ) (m : Fin 2 → Fin (3 ^ n)) :
    Measurable fun ω => coarseNorm (cell z 1 n m) ν (ψ ω) := by
  have hl : (0 : ℝ) < 1 / 3 ^ n := by positivity
  have hg : Measurable fun ω => (subCentre z 1 (3 ^ n) m, ψ ω) := measurable_const.prodMk hψ
  have h : Measurable fun ω => (fun q : Plane × C(Plane, ℝ) =>
      coarseNorm (openSquare q.1 (1 / 3 ^ n)) ν q.2) (subCentre z 1 (3 ^ n) m, ψ ω) :=
    (continuous_coarseNorm hl hν).measurable.comp hg
  exact h

/-- The moment of one normalised number. -/
theorem lintegral_cellNumber {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : Ω → C(Plane, ℝ)} (hψ : Measurable ψ) {ν H σ ζ p : ℝ} {K : ℝ → ℝ} (hν : 0 < ν)
    (hH : 0 < H) (hp : 0 < p) (hmom : HasInverseMoments P ψ ν H σ K) (z : Plane) (n : ℕ)
    (m : Fin 2 → Fin (3 ^ n)) :
    ∫⁻ ω, ENNReal.ofReal (cellNumber (σ / 2 + ζ) ν H z (ψ ω) n m) ^ p ∂P ≤
      ENNReal.ofReal (max (K (p / 2)) 0 ^ (p / 2) * (3 : ℝ) ^ (-(ζ * p * n))) := by
  set α := σ / 2 + ζ with hα
  set l : ℝ := 1 / 3 ^ n with hl
  have hl0 : 0 < l := by positivity
  set F : Ω → ℝ := fun ω => coarseNorm (cell z 1 n m) ν (ψ ω) with hF
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => norm_nonneg _
  have hFm : Measurable F := measurable_coarseNorm_cell hψ hν z n m
  set M : ℝ := max (K (p / 2)) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have h1 : eLpNorm F (ENNReal.ofReal (p / 2)) P ≤ ENNReal.ofReal (M * H * l ^ (-σ)) := by
    refine (hmom (p / 2) (by positivity) (subCentre z 1 (3 ^ n) m) l (isTriadic_inv_pow n) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [hl, div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    · gcongr
      exact le_max_left _ _
  have h2 : ∫⁻ ω, ‖F ω‖ₑ ^ (p / 2) ∂P ≤ ENNReal.ofReal ((M * H * l ^ (-σ)) ^ (p / 2)) := by
    have hp2 : (0 : ℝ) < p / 2 := by positivity
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp2) ENNReal.ofReal_ne_top
      hFm.aestronglyMeasurable, ENNReal.toReal_ofReal hp2.le] at h1
    have h3 := ENNReal.rpow_le_rpow h1 hp2.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp2.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp2.le] at h3
  set c : ℝ := (((3 : ℝ) ^ (α * n) * √H) ^ p)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have e : ∀ ω, ENNReal.ofReal (cellNumber α ν H z (ψ ω) n m) ^ p =
      ‖F ω‖ₑ ^ (p / 2) * ENNReal.ofReal c := by
    intro ω
    rw [ENNReal.ofReal_rpow_of_nonneg (cellNumber_nonneg _ _ _ _ _ _ _) hp.le,
      Real.enorm_eq_ofReal (hF0 ω), ENNReal.ofReal_rpow_of_nonneg (hF0 ω) (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hF0 ω) _)]
    congr 1
    rw [cellNumber, Real.div_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (hF0 ω), one_div_mul_eq_div, div_eq_mul_inv]
  simp only [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left h2 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h3 : l ^ (-σ) = (3 : ℝ) ^ (σ * n) := by
    rw [hl, one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_natCast 3 n, ← Real.rpow_mul (by norm_num), mul_comm]
  have h4 : ((3 : ℝ) ^ (α * n) * √H) ^ p = (3 : ℝ) ^ (α * n * p) * H ^ (p / 2) := by
    rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), ← Real.rpow_mul (by norm_num),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hH.le, one_div_mul_eq_div]
  have h5 : (M * H * (3 : ℝ) ^ (σ * n)) ^ (p / 2) =
      M ^ (p / 2) * H ^ (p / 2) * (3 : ℝ) ^ (σ * n * (p / 2)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hM0 hH.le,
      ← Real.rpow_mul (by norm_num)]
  have h6 : (3 : ℝ) ^ (σ * n * (p / 2)) = (3 : ℝ) ^ (α * n * p) * (3 : ℝ) ^ (-(ζ * p * n)) := by
    rw [← Real.rpow_add three_pos]
    congr 1
    rw [hα]; ring
  have h7 : (0 : ℝ) < H ^ (p / 2) := Real.rpow_pos_of_pos hH _
  have h8 : (0 : ℝ) < (3 : ℝ) ^ (α * n * p) := by positivity
  rw [hc, h3, h4, h5, h6]
  field_simp

end Squares

open Squares

/-- **The moments of `A_P`**, Lemma 12.5 and its proof. -/
theorem LocalInverse.proof : LocalInverse.Stmt := by
  intro φ μ _ hφ hμ γ hγ σ hσ K q hq
  set ζ := localGap γ with hζ
  have hζ0 : 0 < ζ := by
    rw [hζ, localGap]
    have : 0 < min γ (1 - γ) := lt_min hγ.1 (by linarith [hγ.2])
    positivity
  have hα : σ / 2 + ζ < 1 := by
    have h1 : ζ ≤ γ / 8 := by
      rw [hζ, localGap]
      gcongr
      exact min_le_left _ _
    linarith [hσ.2, hγ.2]
  set p : ℝ := max q (3 / ζ) with hp
  have hp0 : 0 < p := lt_max_of_lt_left hq
  have hqp : q ≤ p := le_max_left _ _
  have hpζ : 3 ≤ ζ * p := by
    have h := mul_le_mul_of_nonneg_left (le_max_right q (3 / ζ)) hζ0.le
    rwa [mul_div_cancel₀ _ hζ0.ne', ← hp] at h
  set W : ℝ := weightSum (σ / 2 + ζ) ^ 2 with hW
  have hW0 : 0 ≤ W := sq_nonneg _
  set M : ℝ := max (K (p / 2)) 0 ^ (p / 2) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (le_max_right _ _) _
  refine ⟨1 + W ^ p * (M * (1 - 1 / 3)⁻¹), by
    have : 0 ≤ W ^ p * (M * (1 - 1 / 3)⁻¹) :=
      mul_nonneg (Real.rpow_nonneg hW0 _) (mul_nonneg hM0 (by norm_num))
    linarith, fun Ω _ P _ ψ hψ ν hν H hH hmom z => ?_⟩
  obtain ⟨Wn, -, hψ⟩ := hψ
  have hH0 : 0 < H := by linarith
  set x : (n : ℕ) → (Fin 2 → Fin (3 ^ n)) → Ω → ℝ≥0∞ := fun n m ω =>
    ENNReal.ofReal (cellNumber (σ / 2 + ζ) ν H z (ψ ω) n m) ^ p with hx
  have hxm : ∀ n m, Measurable (x n m) := by
    intro n m
    have h := measurable_coarseNorm_cell hψ.measurable hν.1 z n m
    exact ((h.sqrt.div_const _).ennreal_ofReal).pow_const p
  have hpt : ∀ ω, localBound ν H σ ζ z (ψ ω) ^ q ≤
      1 + ENNReal.ofReal W ^ p * ∑' n, ∑ m, x n m ω := by
    intro ω
    refine (ENNReal.rpow_le_rpow (localBound_le hα hν.1 hH0 z (ψ ω)) hq.le).trans
      ((max_one_rpow_le hqp).trans (add_le_add le_rfl ?_))
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine mul_le_mul_right ?_ _
    have h1 : ∀ n m, ENNReal.ofReal (cellNumber (σ / 2 + ζ) ν H z (ψ ω) n m) ≤
        (∑' n, ∑ m, x n m ω) ^ p⁻¹ := by
      intro n m
      have h2 : x n m ω ≤ ∑' n, ∑ m, x n m ω :=
        (Finset.single_le_sum (f := fun m => x n m ω) (fun _ _ => zero_le)
          (Finset.mem_univ m)).trans (ENNReal.le_tsum (f := fun n => ∑ m, x n m ω) n)
      have h3 := ENNReal.rpow_le_rpow h2 (inv_nonneg.2 hp0.le)
      rwa [hx, ENNReal.rpow_rpow_inv hp0.ne'] at h3
    have h4 := ENNReal.rpow_le_rpow (iSup_le fun n => iSup_le (h1 n)) hp0.le
    rwa [ENNReal.rpow_inv_rpow hp0.ne'] at h4
  have hlevel : ∀ n, ∫⁻ ω, ∑ m, x n m ω ∂P ≤
      ENNReal.ofReal (M * (1 / 3) ^ n) := by
    intro n
    rw [lintegral_finsetSum _ fun m _ => hxm n m]
    refine (Finset.sum_le_sum fun m _ =>
      lintegral_cellNumber hψ.measurable hν.1 hH0 hp0 hmom z n m).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : ((Finset.univ : Finset (Fin 2 → Fin (3 ^ n))).card : ℝ) = (3 : ℝ) ^ (2 * n) := by
      simp [pow_mul']
    have h1 : (3 : ℝ) ^ (-(ζ * p * n)) ≤ (3 : ℝ) ^ (-(3 * n : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
      exact mul_le_mul_of_nonneg_right hpζ (Nat.cast_nonneg _)
    have h2 : (3 : ℝ) ^ (-(3 * n : ℝ)) = ((3 : ℝ) ^ (3 * n))⁻¹ := by
      rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast]
      push_cast; rfl
    rw [hcard, ← hM]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans_eq h2) hM0)
      (by positivity)).trans_eq ?_
    rw [show 3 * n = 2 * n + n by ring, pow_add, one_div, inv_pow]
    field_simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
    lintegral_tsum (f := fun n ω => ∑ m, x n m ω) fun n =>
      (Finset.measurable_sum _ fun m _ => hxm n m).aemeasurable]
  have hgeo : Summable fun n : ℕ => M * (1 / 3 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  have htot : ∑' n, ∫⁻ ω, ∑ m, x n m ω ∂P ≤ ENNReal.ofReal (M * (1 - 1 / 3)⁻¹) := by
    refine (ENNReal.tsum_le_tsum hlevel).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hM0 (by positivity)) hgeo,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (Real.rpow_nonneg hW0 _)
    (mul_nonneg hM0 (by norm_num))), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (Real.rpow_nonneg hW0 _), ← ENNReal.ofReal_rpow_of_nonneg hW0 hp0.le]
  exact add_le_add le_rfl (mul_le_mul_right htot _)

end PlanarASD
