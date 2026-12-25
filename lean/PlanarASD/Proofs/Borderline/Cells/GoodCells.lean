module

public import PlanarASD.Statements.Borderline.Depth
import PlanarASD.Proofs.Borderline.AssemblyLoss
import PlanarASD.Proofs.Borderline.Cells.GoodEvent
import PlanarASD.Proofs.Borderline.Cells.OneCell
import PlanarASD.Proofs.Closing.Close3

/-! # Most of the cells around every point are good

Proof of `GoodCells` (Lemma 11.6). The cells that contain a fixed small
mesh square are not good at `k` given depths with a probability of at most `η^{k/q}`, by the product
inequality for annuli; then one sums over the sets of depths and over the small squares. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace PlanarASD

namespace BCells

variable {γ : ℝ} {χ : C(Plane, ℝ)} {N : ℕ} {b : Fin N → Plane} {C₁ K M ν : ℝ}

/-- "Good" does not change if a constant is added to the stream in the ring. -/
theorem isGoodCell_congr (hχ : IsRingShape χ b) (hν : 0 < ν) {j : ℕ} {k : Fin 2 → ℤ}
    {f g : C(Plane, ℝ)} {a : ℝ} (h1 : ∀ x ∈ goodRing j k, f x = g x + a)
    (hf : IsGoodCell γ χ b C₁ K M ν j k f) : IsGoodCell γ χ b C₁ K M ν j k g := by
  refine ⟨?_, fun m hm => ?_⟩
  · have h2 : f '' goodRing j k = (fun y => y + a) '' (g '' goodRing j k) := by
      rw [image_image]; exact image_congr h1
    have h3 := hf.1
    rwa [osc, h2, (isometry_add_right a).diam_image] at h3
  · refine hasCellBounds_congr hχ hν (a := a) (fun x hx => ?_) (hf.2 m hm)
    simp only [ContinuousMap.add_apply]
    rw [h1 x hx]; ring

/-- The increments in an annulus around a point near the centre determine the event, proof of Lemma
11.6. -/
theorem dependsOnInc_goodCell (hχ : IsRingShape χ b) (hν : 0 < ν) {j : ℕ} {k : Fin 2 → ℤ}
    {y : Plane} (hy : ‖y - ringCentre j k‖ ≤ depthLen j / 30) :
    DependsOnInc y {x | (3 : ℝ) ^ (-(j : ℤ) - 1) ≤ ‖x - y‖ ∧
      ‖x - y‖ ≤ (3 : ℝ) ^ (-(j : ℤ) - 1 + (3 : ℕ))} fun f => IsGoodCell γ χ b C₁ K M ν j k f := by
  have hl := depthLen_pos j
  have e0 : (3 : ℝ) ^ (-(j : ℤ)) = depthLen j := by
    rw [depthLen, inv_pow, zpow_neg, zpow_natCast]
  have e1 : (3 : ℝ) ^ (-(j : ℤ) - 1) = depthLen j / 3 := by
    rw [zpow_sub₀ three_ne_zero, e0, zpow_one]
  have e2 : (3 : ℝ) ^ (-(j : ℤ) - 1 + (3 : ℕ)) = 9 * depthLen j := by
    rw [zpow_add₀ three_ne_zero, e1, zpow_natCast]; ring
  have key : ∀ f g : C(Plane, ℝ), (∀ x ∈ {x | (3 : ℝ) ^ (-(j : ℤ) - 1) ≤ ‖x - y‖ ∧
      ‖x - y‖ ≤ (3 : ℝ) ^ (-(j : ℤ) - 1 + (3 : ℕ))}, f x - f y = g x - g y) →
      IsGoodCell γ χ b C₁ K M ν j k f → IsGoodCell γ χ b C₁ K M ν j k g := by
    intro f g hfg
    refine isGoodCell_congr hχ hν (a := f y - g y) fun x hx => ?_
    have h1 := norm_sub_le_norm_sub_add_norm_sub x (ringCentre j k) y
    have h2 := norm_sub_le_norm_sub_add_norm_sub x y (ringCentre j k)
    rw [norm_sub_rev (ringCentre j k) y] at h1
    have := hfg x ⟨by rw [e1]; linarith [hx.1], by rw [e2]; linarith [hx.2]⟩
    linarith
  exact fun f g hfg => propext ⟨key f g hfg, key g f fun x hx => (hfg x hx).symm⟩

/-- The mesh square of depth `j` that contains the mesh square `k'` of the depth `j + d`. -/
theorem ringCell_subset_parent (j d : ℕ) (k' : Fin 2 → ℤ) :
    ringCell (j + d) k' ⊆ ringCell j fun a => k' a / 3 ^ d := by
  intro x hx
  have h := mem_meshSquare.1 hx
  refine mem_meshSquare.2 fun a => ?_
  obtain ⟨h1, h2⟩ := h a
  have hr : depthLen (j + 3) = depthLen (j + d + 3) * 3 ^ d := by
    simp only [depthLen, pow_add, inv_pow]; field_simp
  have hp := depthLen_pos (j + d + 3)
  have h3 : (3 : ℤ) ^ d * (k' a / 3 ^ d) ≤ k' a := Int.mul_ediv_self_le (by positivity)
  have h4 : k' a + 1 ≤ (3 : ℤ) ^ d * (k' a / 3 ^ d + 1) := by
    have := Int.lt_mul_ediv_self_add (x := k' a) (k := 3 ^ d) (by positivity)
    rw [mul_add, mul_one]; omega
  have h3' : (3 : ℝ) ^ d * ((k' a / 3 ^ d : ℤ) : ℝ) ≤ k' a := by exact_mod_cast h3
  have h4' : (k' a : ℝ) + 1 ≤ (3 : ℝ) ^ d * (((k' a / 3 ^ d : ℤ) : ℝ) + 1) := by exact_mod_cast h4
  rw [hr, mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left h3' hp.le).trans h1,
    h2.trans (mul_le_mul_of_nonneg_left h4' hp.le)⟩

/-- Proof of Lemma 11.6: the cells of the depths in `J` around one point are all bad with a small
probability. -/
theorem prob_all_bad_le {φ : Plane → ℝ} {μ : Measure ℝ} {q : ℝ} (hq : 1 ≤ q) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {ψ : Ω → C(Plane, ℝ)} (hψ : IsStream φ μ γ P ψ)
    (hprod : ∀ (z : Plane) (J : Finset ℤ) (F : ℤ → C(Plane, ℝ) → ℝ≥0∞),
      (∀ j ∈ J, Measurable (F j)) →
      (∀ j ∈ J, DependsOnInc z {x | (3 : ℝ) ^ j ≤ ‖x - z‖ ∧
        ‖x - z‖ ≤ (3 : ℝ) ^ (j + (3 : ℕ))} (F j)) →
      ∫⁻ ω, ∏ j ∈ J, F j (ψ ω) ∂P ≤ ∏ j ∈ J, (∫⁻ ω, F j (ψ ω) ^ q ∂P) ^ (1 / q))
    (hχ : IsRingShape χ b) (hν : 0 < ν) {y : Plane} {κ : ℕ → Fin 2 → ℤ} (J : Finset ℕ)
    (hy : ∀ j ∈ J, ‖y - ringCentre j (κ j)‖ ≤ depthLen j / 30) {e : ℝ≥0∞}
    (he : ∀ j ∈ J, P {ω | ¬ IsGoodCell γ χ b C₁ K M ν j (κ j) (ψ ω)} ≤ e) :
    P {ω | ∀ j ∈ J, ¬ IsGoodCell γ χ b C₁ K M ν j (κ j) (ψ ω)} ≤ (e ^ (1 / q)) ^ J.card := by
  classical
  have ψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have q0 : 0 < q := by linarith
  let B : ℕ → Set C(Plane, ℝ) := fun j => {f | ¬ IsGoodCell γ χ b C₁ K M ν j (κ j) f}
  have hB : ∀ j, MeasurableSet (B j) := fun j =>
    (GoodCellEvent.proof γ χ N b hχ C₁ K M ν hν j (κ j)).1.compl
  let ι : ℕ ↪ ℤ := ⟨fun j => -(j : ℤ) - 1, fun i j h => by simp only at h; omega⟩
  let F : ℤ → C(Plane, ℝ) → ℝ≥0∞ := fun i => (B (-i - 1).toNat).indicator 1
  have hι : ∀ j : ℕ, F (ι j) = (B j).indicator 1 := fun j => by
    have : (-(ι j) - 1).toNat = j := by
      change (-(-(j : ℤ) - 1) - 1).toNat = j
      omega
    simp only [F, this]
  have h1 := hprod y (J.map ι) F
    (fun i hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      rw [hι]; exact measurable_one.indicator (hB j))
    (fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      rw [hι]
      intro f g hfg
      have h2 := dependsOnInc_goodCell (γ := γ) (C₁ := C₁) (K := K) (M := M) hχ hν (hy j hj) f g hfg
      have h3 : f ∈ B j ↔ g ∈ B j := not_congr (iff_of_eq h2)
      by_cases h : f ∈ B j
      · rw [indicator_of_mem h, indicator_of_mem (h3.1 h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (h3.2 h')])
  simp only [Finset.prod_map, hι] at h1
  have hEm : MeasurableSet {ω | ∀ j ∈ J, ¬ IsGoodCell γ χ b C₁ K M ν j (κ j) (ψ ω)} := by
    have : {ω | ∀ j ∈ J, ¬ IsGoodCell γ χ b C₁ K M ν j (κ j) (ψ ω)} = ⋂ j ∈ J, ψ ⁻¹' B j := by
      ext ω; simp [B]
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ => ψm (hB j)
  have h2 : P {ω | ∀ j ∈ J, ¬ IsGoodCell γ χ b C₁ K M ν j (κ j) (ψ ω)} ≤
      ∫⁻ ω, ∏ j ∈ J, (B j).indicator 1 (ψ ω) ∂P := by
    rw [← lintegral_indicator_one hEm]
    refine lintegral_mono fun ω => ?_
    by_cases h : ω ∈ {ω | ∀ j ∈ J, ¬ IsGoodCell γ χ b C₁ K M ν j (κ j) (ψ ω)}
    · rw [indicator_of_mem h, Finset.prod_eq_one fun j hj =>
        indicator_of_mem (show ψ ω ∈ B j from h j hj) _]
      simp
    · rw [indicator_of_notMem h]; exact bot_le
  refine h2.trans (h1.trans ?_)
  refine (Finset.prod_le_prod fun j hj => ?_).trans (le_of_eq (Finset.prod_const _))
  refine ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_) (he j hj)) (by positivity)
  have h3 : (fun ω => ((B j).indicator 1 (ψ ω) : ℝ≥0∞) ^ q) = (ψ ⁻¹' B j).indicator 1 := by
    funext ω
    by_cases h : ψ ω ∈ B j
    · rw [indicator_of_mem h, indicator_of_mem (show ω ∈ ψ ⁻¹' B j from h)]; simp
    · rw [indicator_of_notMem h, indicator_of_notMem (show ω ∉ ψ ⁻¹' B j from h),
        ENNReal.zero_rpow_of_pos q0]
  rw [h3, lintegral_indicator_one (ψm (hB j))]
  rfl

end BCells

open BCells

/-- **Lemma 11.6**. -/
theorem GoodCells.proof : GoodCells.Stmt := by
  classical
  intro φ μ _ hφ hμ γ hγ χ N b hχ C₁ M₀ hC₁
  set b₀ : ℝ := min γ (1 - γ) with hb₀
  have hb₀0 : 0 < b₀ := lt_min hγ.1 (sub_pos.2 hγ.2)
  have hγb : γ ∈ Icc b₀ (1 - b₀) :=
    ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨q, hq, hprod⟩ := ProductAnnuli.proof φ μ hφ hμ b₀ hb₀0 3
  have q0 : 0 < q := by linarith
  set ε : ℝ := 1 / 36 with hε
  obtain ⟨K, M, hK, hM, hone⟩ := OneCell.proof φ μ hφ hμ γ hγ χ N b hχ C₁ M₀ (ε ^ (2 * q)) hC₁
    (by positivity)
  refine ⟨K, M, 625 * 18 ^ 5, hK, hM, by norm_num, ?_⟩
  intro Ω _ P _ ψ hψ hmean ν hν n hn
  let G : ℕ → (Fin 2 → ℤ) → Ω → Prop := fun j k ω => IsGoodCell γ χ b C₁ K M ν j k (ψ ω)
  set I := Finset.Ico 5 n with hI
  have hIc : I.card = n - 5 := Nat.card_Ico 5 n
  -- the cells around a mesh square of depth `n - 1`
  let κ : (Fin 2 → ℤ) → ℕ → Fin 2 → ℤ := fun k' j a => k' a / 3 ^ (n - 1 - j)
  have hκ : ∀ k', ∀ j ∈ I, ringCell (n - 1) k' ⊆ ringCell j (κ k' j) := fun k' j hj => by
    have h1 := Finset.mem_Ico.1 hj
    have h2 := ringCell_subset_parent j (n - 1 - j) k'
    rwa [show j + (n - 1 - j) = n - 1 by omega] at h2
  let bad : (Fin 2 → ℤ) → Set Ω := fun k' =>
    {ω | n - 5 < 2 * (I.filter fun j => ¬ G j (κ k' j) ω).card}
  have hbad : ∀ k', P (bad k') ≤ ENNReal.ofReal ((1 / 18) ^ (n - 5)) := by
    intro k'
    have hy : ∀ j ∈ I, ‖ringCentre (n - 1) k' - ringCentre j (κ k' j)‖ ≤ depthLen j / 30 :=
      fun j hj => norm_sub_ringCentre_le (hκ k' j hj (mem_meshSquare.2 fun a => by
        have := depthLen_pos (n - 1 + 3)
        simp only [ringCentre, meshCentre]
        constructor <;> nlinarith))
    let S := I.powerset.filter fun J => n - 5 ≤ 2 * J.card
    have hsub : bad k' ⊆ ⋃ J ∈ S, {ω | ∀ j ∈ J, ¬ G j (κ k' j) ω} := fun ω hω => by
      have h1 : n - 5 < 2 * (I.filter fun j => ¬ G j (κ k' j) ω).card := hω
      refine mem_iUnion₂.2 ⟨I.filter fun j => ¬ G j (κ k' j) ω, ?_, fun j hj =>
        (Finset.mem_filter.1 hj).2⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), h1.le⟩
    have h2 : ∀ J ∈ S, P {ω | ∀ j ∈ J, ¬ G j (κ k' j) ω} ≤
        ENNReal.ofReal (ε ^ (n - 5)) := fun J hJ => by
      obtain ⟨hJ1, hJ2⟩ := Finset.mem_filter.1 hJ
      have hJI := Finset.mem_powerset.1 hJ1
      have h3 := prob_all_bad_le (C₁ := C₁) (K := K) (M := M) hq hψ
        (hprod γ hγb Ω P ψ hψ) hχ hν J (fun j hj => hy j (hJI hj))
        (fun j _ => hone Ω P ψ hψ hmean ν hν j (κ k' j))
      refine h3.trans ?_
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by positivity),
        show 2 * q * (1 / q) = (2 : ℕ) by push_cast; field_simp, Real.rpow_natCast,
        ← ENNReal.ofReal_pow (by positivity), ← pow_mul]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_of_le_one (by positivity) (by rw [hε]; norm_num) hJ2)
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum h2).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (S.card : ℝ) ≤ 2 ^ (n - 5) := by
      have : S.card ≤ 2 ^ (n - 5) := by
        rw [← hIc, ← Finset.card_powerset]; exact Finset.card_filter_le _ _
      exact_mod_cast this
    calc (S.card : ℝ) * ε ^ (n - 5) ≤ 2 ^ (n - 5) * ε ^ (n - 5) := by gcongr
      _ = _ := by rw [← mul_pow, hε]; norm_num
  -- the mesh squares of depth `n - 1` near the origin
  let R : ℤ := 12 * 3 ^ n
  let T : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-R) R
  have hTc : (T.card : ℝ) ≤ 625 * 9 ^ n := by
    have R0 : 0 ≤ R := by positivity
    have h1 : (T.card : ℤ) = (2 * R + 1) ^ 2 := by
      rw [Fintype.card_piFinset_const, Int.card_Icc, Nat.cast_pow,
        Int.toNat_of_nonneg (by omega)]
      ring
    have h2 : (T.card : ℝ) = (24 * 3 ^ n + 1) ^ 2 := by
      have : (T.card : ℝ) = (((2 * R + 1) ^ 2 : ℤ) : ℝ) := by rw [← h1]; simp
      rw [this]; simp only [R]; push_cast; ring
    have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    rw [h2]
    calc (24 * 3 ^ n + 1 : ℝ) ^ 2 ≤ (25 * 3 ^ n) ^ 2 := by gcongr; linarith
      _ = 625 * 9 ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have hcover : ∀ x ∈ ringCore, ∃ k' ∈ T, x ∈ ringCell (n - 1) k' := fun x hx => by
    set r := depthLen (n - 1 + 3) with hr
    have r0 : 0 < r := depthLen_pos _
    have hr' : r⁻¹ = 9 * 3 ^ n := by
      rw [hr, depthLen, inv_pow, inv_inv, show n - 1 + 3 = n + 2 by omega, pow_add]; ring
    refine ⟨fun a => ⌊x a / r⌋, Fintype.mem_piFinset.2 fun a => ?_, mem_meshSquare.2 fun a => ?_⟩
    · have h1 : |x a| ≤ 1.26 := by
        have := PiLp.norm_apply_le x a
        rw [Real.norm_eq_abs] at this
        exact this.trans hx.2
      have h2 := abs_le.1 h1
      have h3 : (0 : ℝ) < 3 ^ n := by positivity
      rw [Finset.mem_Icc, div_eq_mul_inv, hr']
      constructor
      · rw [Int.le_floor]
        simp only [R]; push_cast
        nlinarith [h2.1]
      · rw [← Int.lt_add_one_iff, Int.floor_lt]
        simp only [R]; push_cast
        nlinarith [h2.2]
    · constructor
      · have := Int.floor_le (x a / r)
        rwa [le_div_iff₀ r0, mul_comm] at this
      · have := (Int.lt_floor_add_one (x a / r)).le
        rwa [div_le_iff₀ r0, mul_comm] at this
  -- outside the bad events
  have hfin : {ω | ¬ ∀ x ∈ ringCore, ((n : ℝ) - 5) / 2 ≤ {j : ℕ | 5 ≤ j ∧ j < n ∧
      ∃ k, x ∈ ringCell j k ∧ IsGoodCell γ χ b C₁ K M ν j k (ψ ω)}.ncard} ⊆ ⋃ k' ∈ T, bad k' := by
    intro ω hω
    by_contra h
    refine hω fun x hx => ?_
    obtain ⟨k', hk', hxk⟩ := hcover x hx
    have h1 : ω ∉ bad k' := fun h' => h (mem_iUnion₂.2 ⟨k', hk', h'⟩)
    have h2 : 2 * (I.filter fun j => ¬ G j (κ k' j) ω).card ≤ n - 5 := not_lt.1 h1
    have h3 := Finset.card_filter_add_card_filter_not (s := I) fun j => G j (κ k' j) ω
    have h4 : (I.filter fun j => G j (κ k' j) ω).card ≤ {j : ℕ | 5 ≤ j ∧ j < n ∧
        ∃ k, x ∈ ringCell j k ∧ IsGoodCell γ χ b C₁ K M ν j k (ψ ω)}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun j hj => ?_)
        ((Set.finite_lt_nat n).subset fun j hj => hj.2.1)
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
      exact ⟨(Finset.mem_Ico.1 h5).1, (Finset.mem_Ico.1 h5).2, _, hκ k' j h5 hxk, h6⟩
    have h7 : n ≤ 5 + 2 * {j : ℕ | 5 ≤ j ∧ j < n ∧
        ∃ k, x ∈ ringCell j k ∧ IsGoodCell γ χ b C₁ K M ν j k (ψ ω)}.ncard := by omega
    have h8 : (n : ℝ) ≤ 5 + 2 * ({j : ℕ | 5 ≤ j ∧ j < n ∧
        ∃ k, x ∈ ringCell j k ∧ IsGoodCell γ χ b C₁ K M ν j k (ψ ω)}.ncard : ℝ) := by
      exact_mod_cast h7
    linarith
  refine (measure_mono hfin).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun k' _ => hbad k').trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [Nat.add_sub_cancel]
  calc (T.card : ℝ) * (1 / 18) ^ m ≤ 625 * 9 ^ (m + 5) * (1 / 18) ^ m := by gcongr
    _ = 625 * 9 ^ 5 * (9 * (1 / 18)) ^ m := by rw [mul_pow, pow_add]; ring
    _ = _ := by
      rw [pow_add, show (9 : ℝ) * (1 / 18) = 2⁻¹ by norm_num]
      norm_num; ring

end PlanarASD
