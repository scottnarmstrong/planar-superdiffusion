module

public import PlanarASD.Statements.Insertion.Squares
import PlanarASD.Proofs.Insertion.Stability.Net
import PlanarASD.Proofs.Insertion.Stability.Squares
import PlanarASD.Proofs.Insertion.Stability.Unstable
import PlanarASD.Proofs.Topology.MeshFamilies

/-!
# Most squares are stable

Proof of `StableSquares.Stmt` (Lemma 10.4).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

open Stability

/-- The set of families of at least `n₀` squares, one of them in `K`, of which more than half are
bad with probability at most `(1/128)^n` each: the union has probability at most `2 |K| 2^{-n₀}`,
proof of Lemma 10.4. -/
private theorem measure_families_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Finset (Fin 2 → ℤ)) (n₀ : ℕ) (A : Finset (Fin 2 → ℤ) → Set Ω)
    (hA : ∀ S : Finset (Fin 2 → ℤ), (touchGraph.induce (S : Set (Fin 2 → ℤ))).Connected →
      P (A S) ≤ (128 : ℝ≥0∞)⁻¹ ^ S.card) :
    P (⋃ S ∈ {S : Finset (Fin 2 → ℤ) | (touchGraph.induce (S : Set (Fin 2 → ℤ))).Connected ∧
        (∃ k ∈ S, k ∈ K) ∧ n₀ ≤ S.card}, A S) ≤ K.card * (2 * (2 : ℝ≥0∞)⁻¹ ^ n₀) := by
  set F : (Fin 2 → ℤ) → ℕ → Set (Finset (Fin 2 → ℤ)) := fun k n =>
    {S | k ∈ S ∧ S.card = n ∧ (touchGraph.induce (S : Set (Fin 2 → ℤ))).Connected} with hF
  have hFfin : ∀ k n, (F k n).Finite := fun k n =>
    finite_of_encard_le_coe (ConnectedFamilies.proof k n)
  have hsub : (⋃ S ∈ {S : Finset (Fin 2 → ℤ) | (touchGraph.induce (S : Set (Fin 2 → ℤ))).Connected ∧
      (∃ k ∈ S, k ∈ K) ∧ n₀ ≤ S.card}, A S) ⊆
      ⋃ k ∈ K, ⋃ j : ℕ, ⋃ S ∈ (hFfin k (n₀ + j)).toFinset, A S := by
    refine iUnion₂_subset fun S hS ω hω => ?_
    obtain ⟨hc, ⟨k, hkS, hkK⟩, hn⟩ := hS
    refine mem_biUnion hkK (mem_iUnion.2 ⟨S.card - n₀, mem_biUnion ?_ hω⟩)
    exact (hFfin _ _).mem_toFinset.2 ⟨hkS, by omega, hc⟩
  have h1 : ∀ k, ∀ j : ℕ, P (⋃ S ∈ (hFfin k (n₀ + j)).toFinset, A S) ≤
      (2 : ℝ≥0∞)⁻¹ ^ n₀ * (2 : ℝ≥0∞)⁻¹ ^ j := by
    intro k j
    set n := n₀ + j with hn
    refine (measure_biUnion_finset_le _ _).trans ?_
    have h2 : ∀ S ∈ (hFfin k n).toFinset, P (A S) ≤ (128 : ℝ≥0∞)⁻¹ ^ n := fun S hS => by
      obtain ⟨-, h3, h4⟩ := (hFfin k n).mem_toFinset.1 hS
      exact h3 ▸ hA S h4
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← pow_add, ← hn]
    have h5 : (hFfin k n).toFinset.card ≤ 64 ^ n := by
      have h6 := ConnectedFamilies.proof k n
      change (F k n).encard ≤ _ at h6
      rw [(hFfin k n).encard_eq_coe_toFinset_card] at h6
      exact (ENat.natCast_le_natCast.1 h6).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    refine (mul_le_mul_left (Nat.cast_le.2 h5) _).trans (le_of_eq ?_)
    have e : (64 : ℝ≥0∞) * 128⁻¹ = 2⁻¹ := by
      have h7 : (128 : ℝ≥0∞) = 2 * 64 := by norm_num
      rw [h7, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm,
        mul_assoc, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, e]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => (measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum fun j => h1 k j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ n₀)]

/-- `3^{mA} 2^{-c 3^{mb}}` is summable over `m`, proof of Lemma 10.4. -/
private theorem summable_doubly {A b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Summable fun m : ℕ => Real.exp (A * m - c * Real.exp (b * m)) := by
  refine Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat ?_
  have h := (tendsto_exp_mul_div_rpow_atTop 1 b hb).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop ((A + 1) / c), eventually_gt_atTop 0] with m hm hm0
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  simp only [Function.comp_apply, Real.rpow_one] at hm
  rw [div_le_div_iff₀ hc hm'] at hm
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  linarith

/-- **Lemma 10.4**. -/
theorem StableSquares.proof : StableSquares.Stmt := by
  intro φ μ _ hφ hμ γ hγ C Λ hΛ V hV d₀ hd₀ ω hω c₁ M hc₁ Ω _ P _ W ψ hW hψ
  classical
  have hγ0 := hγ.1
  have hω0 := hω.1
  have hd0 := hd₀.1
  obtain ⟨R, hR, hVR⟩ := exists_radius hV
  obtain ⟨Cu, hCu, hU⟩ := Unstable.proof φ μ hφ hμ γ hγ C
  -- the scales `a = 3^{-m}`
  set a : ℕ → ℝ := fun m => ((3 : ℝ)⁻¹) ^ m with ha
  set L : ℕ → ℝ := fun m => siteScale ω (a m) with hL
  have ha0 : ∀ m, 0 < a m := fun m => by positivity
  have ha1 : ∀ m, a m ≤ 1 := fun m => pow_le_one₀ (by norm_num) (by norm_num)
  have hsc : ∀ m, IsTriadic (L m) ∧ L m ≤ a m ^ (ω / 4) ∧ a m ^ (ω / 4) < 3 * L m :=
    fun m => triadicFloor_spec (Real.rpow_pos_of_pos (ha0 m) _)
  have hL0 : ∀ m, 0 < L m := fun m => by
    obtain ⟨n, hn⟩ := (hsc m).1
    rw [hn]; exact zpow_pos (by norm_num) n
  have hL1 : ∀ m, L m ≤ 1 := fun m =>
    (hsc m).2.1.trans (Real.rpow_le_one (ha0 m).le (ha1 m) (by linarith))
  have haexp : ∀ (m : ℕ) (s : ℝ), a m ^ s = Real.exp (-(Real.log 3 * s) * m) := by
    intro m s
    rw [Real.rpow_def_of_pos (ha0 m), ha, Real.log_pow, Real.log_inv]
    congr 1; ring
  have hLt : Tendsto L atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => a m ^ (ω / 4)) atTop (𝓝 0) := by
      have h2 : Tendsto a atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h3 := h2.rpow_const (p := ω / 4) (Or.inr (by linarith))
      rwa [Real.zero_rpow (by linarith : ω / 4 ≠ 0)] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun m => (hL0 m).le) fun m => (hsc m).2.1
  -- the bad squares at the height `b`
  set bad : ℕ → ℝ → (Fin 2 → ℤ) → Ω → Prop := fun m b k ω' =>
    ¬ ∀ x ∈ siteNet (Λ (L m)) (L m) k, ∀ y ∈ siteNet (Λ (L m)) (L m) k,
      saddleGap γ (L m) < |threshold (bigSite (L m) 20 k) {x} {y} (ψ ω') - b| ∧
      saddleGap γ (L m) < |thresholdBelow (bigSite (L m) 20 k) {x} {y} (ψ ω') - b| with hbad
  set A : ℕ → ℝ → Finset (Fin 2 → ℤ) → Set Ω := fun m b S =>
    {ω' | S.card < 2 * (S.filter fun k => bad m b k ω').card} with hA
  set N₁ : ℕ := 2 * 81 ^ 2 with hN₁
  set q : ℝ≥0∞ := (256 : ℝ≥0∞)⁻¹ with hq
  -- for small `L` the probability of one bad square is at most `q ^ N₁`
  have hxsmall : ∀ᶠ m in atTop, ENNReal.ofReal (Cu * L m ^ (3 * γ / 100)) ≤ q ^ N₁ := by
    have h1 : Tendsto (fun m => ENNReal.ofReal (Cu * L m ^ (3 * γ / 100))) atTop (𝓝 0) := by
      have h2 := (hLt.rpow_const (p := 3 * γ / 100) (Or.inr (by positivity))).const_mul Cu
      rw [Real.zero_rpow (by positivity : 3 * γ / 100 ≠ 0), mul_zero] at h2
      simpa using ENNReal.tendsto_ofReal h2
    have h3 : (0 : ℝ≥0∞) < q ^ N₁ :=
      ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
    exact h1.eventually (ge_mem_nhds h3)
  have hPA : ∀ m b (S : Finset (Fin 2 → ℤ)),
      ENNReal.ofReal (Cu * L m ^ (3 * γ / 100)) ≤ q ^ N₁ →
        P (A m b S) ≤ (128 : ℝ≥0∞)⁻¹ ^ S.card := by
    intro m b S hx
    set 𝒯 := S.powerset.filter fun (T : Finset (Fin 2 → ℤ)) =>
      IsSeparatedFamily (L m) (T : Set (Fin 2 → ℤ)) ∧ S.card ≤ N₁ * T.card with h𝒯
    have hsub : A m b S ⊆ ⋃ T ∈ 𝒯, {ω' | ∀ k ∈ T, bad m b k ω'} := by
      intro ω' hω'
      obtain ⟨T, hTs, hcard, hsep⟩ := SeparatedFamilies.proof (L m) (hL0 m)
        (S.filter fun k => bad m b k ω')
      refine mem_biUnion (x := T) ?_ fun k hk => (Finset.mem_filter.1 (hTs hk)).2
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hTs.trans (Finset.filter_subset _ _)),
        hsep, ?_⟩
      have h1 : S.card < 2 * (S.filter fun k => bad m b k ω').card := hω'
      rw [hN₁, mul_assoc]
      exact h1.le.trans (Nat.mul_le_mul_left 2 hcard)
    have hone : ∀ T ∈ 𝒯, P {ω' | ∀ k ∈ T, bad m b k ω'} ≤ q ^ S.card := by
      intro T hT
      obtain ⟨-, hsep, hcard⟩ := Finset.mem_filter.1 hT
      have h1 := hU Ω P W ψ hW hψ (L m) (hsc m).1 (hL1 m) (Λ (L m))
        (hΛ (L m) ⟨hL0 m, hL1 m⟩) b T hsep
      refine h1.trans ((pow_le_pow_left₀ zero_le hx _).trans ?_)
      rw [← pow_mul]
      exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 (by norm_num)) hcard
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum hone).trans ?_))
    have e : (2 : ℝ≥0∞) * q = (128 : ℝ≥0∞)⁻¹ := by
      have h7 : (256 : ℝ≥0∞) = 2 * 128 := by norm_num
      rw [hq, h7, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [Finset.sum_const, nsmul_eq_mul, ← e, mul_pow]
    refine mul_le_mul_left ?_ _
    have h2 : 𝒯.card ≤ 2 ^ S.card :=
      (Finset.card_filter_le _ _).trans (Finset.card_powerset S).le
    exact_mod_cast h2
  -- the squares meeting `V`, the heights, and the event of one scale
  choose K hKmem hKcard using fun m => exists_index_finset hR (hL0 m) (hL1 m)
  set w : ℕ → ℝ := fun m => c₁ * a m ^ γ with hw
  have hw0 : ∀ m, 0 < w m := fun m => mul_pos hc₁ (Real.rpow_pos_of_pos (ha0 m) _)
  set M' : ℝ := max M 0 with hM'
  set H : ℕ → Finset ℤ := fun m => Finset.Icc (-⌊M' / w m⌋) ⌊M' / w m⌋ with hH
  set n₀ : ℕ → ℕ := fun m => ⌈d₀ / (2 * L m)⌉₊ with hn₀
  set E : ℕ → Set Ω := fun m => ⋃ n ∈ H m,
    ⋃ S ∈ {S : Finset (Fin 2 → ℤ) | (touchGraph.induce (S : Set (Fin 2 → ℤ))).Connected ∧
      (∃ k ∈ S, k ∈ K m) ∧ n₀ m ≤ S.card}, A m (n * w m) S with hE
  set u : ℕ → ℝ := fun m => (2 * ⌊M' / w m⌋ + 1) * (K m).card * (2 * (2⁻¹ : ℝ) ^ n₀ m) with hu
  have hfl : ∀ m, 0 ≤ ⌊M' / w m⌋ := fun m =>
    Int.floor_nonneg.2 (div_nonneg (le_max_right _ _) (hw0 m).le)
  have hu0 : ∀ m, 0 ≤ u m := fun m => by
    have : (0 : ℝ) ≤ ⌊M' / w m⌋ := by exact_mod_cast hfl m
    positivity
  have hPE : ∀ m, ENNReal.ofReal (Cu * L m ^ (3 * γ / 100)) ≤ q ^ N₁ →
      P (E m) ≤ ENNReal.ofReal (u m) := by
    intro m hx
    have h1 : ∀ n ∈ H m, P (⋃ S ∈ {S : Finset (Fin 2 → ℤ) |
        (touchGraph.induce (S : Set (Fin 2 → ℤ))).Connected ∧ (∃ k ∈ S, k ∈ K m) ∧
          n₀ m ≤ S.card}, A m (n * w m) S) ≤ (K m).card * (2 * (2 : ℝ≥0∞)⁻¹ ^ n₀ m) :=
      fun n _ => measure_families_le P (K m) (n₀ m) _ fun S _ => hPA m _ S hx
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
    have hcard : (H m).card = (2 * ⌊M' / w m⌋ + 1).toNat := by
      rw [hH]
      simp only [Int.card_Icc]
      congr 1; ring
    have h2 : (((2 * ⌊M' / w m⌋ + 1).toNat : ℕ) : ℝ) = 2 * ⌊M' / w m⌋ + 1 := by
      have := hfl m
      have h3 : (((2 * ⌊M' / w m⌋ + 1).toNat : ℕ) : ℤ) = 2 * ⌊M' / w m⌋ + 1 :=
        Int.toNat_of_nonneg (by omega)
      exact_mod_cast h3
    have h4 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, hu]
    simp only
    rw [← h2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ← h4, ENNReal.ofReal_ofNat, mul_assoc]
  -- summability
  have hsum : Summable u := by
    set D : ℝ := (2 * M' / c₁ + 1) * (9 * (2 * R + 5) ^ 2) * 2 with hD
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hdom := (summable_doubly (A := Real.log 3 * γ + Real.log 3 * (ω / 2))
      (b := Real.log 3 * (ω / 4)) (c := d₀ / 2 * Real.log 2) (by positivity)
      (mul_pos (by positivity) (Real.log_pos one_lt_two))).mul_left D
    refine Summable.of_nonneg_of_le hu0 (fun m => ?_) hdom
    have hL' := hL0 m
    have hwm := hw0 m
    have h1 : (2 * ⌊M' / w m⌋ + 1 : ℝ) ≤
        (2 * M' / c₁ + 1) * Real.exp (Real.log 3 * γ * m) := by
      have h2 : (1 : ℝ) ≤ Real.exp (Real.log 3 * γ * m) := Real.one_le_exp (by positivity)
      have h3 : M' / w m = M' / c₁ * Real.exp (Real.log 3 * γ * m) := by
        rw [hw]
        simp only
        rw [haexp, neg_mul, Real.exp_neg]
        field_simp
      have h4 := Int.floor_le (M' / w m)
      rw [h3] at h4
      have h9 : (2 * M' / c₁ + 1) * Real.exp (Real.log 3 * γ * m) =
          2 * (M' / c₁ * Real.exp (Real.log 3 * γ * m)) + Real.exp (Real.log 3 * γ * m) := by
        ring
      rw [h3, h9]
      linarith
    have h5 : ((K m).card : ℝ) ≤ 9 * (2 * R + 5) ^ 2 * Real.exp (Real.log 3 * (ω / 2) * m) := by
      refine (hKcard m).trans ?_
      have h6 : Real.exp (-(Real.log 3 * (ω / 4)) * m) ≤ 3 * L m :=
        haexp m (ω / 4) ▸ (hsc m).2.2.le
      have h7 : 1 ≤ 3 * L m * Real.exp (Real.log 3 * (ω / 4) * m) := by
        have h8 := mul_le_mul_of_nonneg_right h6
          (Real.exp_nonneg (Real.log 3 * (ω / 4) * m))
        rwa [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero] at h8
      have h9 : Real.exp (Real.log 3 * (ω / 2) * m) =
          Real.exp (Real.log 3 * (ω / 4) * m) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [div_le_iff₀ (by positivity), h9]
      have h10 := one_le_pow₀ (n := 2) h7
      have h11 : 0 ≤ (2 * R + 5) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left h10 h11]
    have h12 : (2⁻¹ : ℝ) ^ n₀ m ≤
        Real.exp (-(d₀ / 2 * Real.log 2 * Real.exp (Real.log 3 * (ω / 4) * m))) := by
      have h13 : Real.exp (Real.log 3 * (ω / 4) * m) ≤ (L m)⁻¹ := by
        have h6 : L m ≤ Real.exp (-(Real.log 3 * (ω / 4)) * m) := haexp m (ω / 4) ▸ (hsc m).2.1
        rw [neg_mul, Real.exp_neg] at h6
        exact (le_inv_comm₀ hL' (Real.exp_pos _)).1 h6
      have h14 : d₀ / 2 * Real.exp (Real.log 3 * (ω / 4) * m) ≤ n₀ m := by
        refine le_trans ?_ (Nat.le_ceil _)
        calc d₀ / 2 * Real.exp (Real.log 3 * (ω / 4) * m) ≤ d₀ / 2 * (L m)⁻¹ :=
              mul_le_mul_of_nonneg_left h13 (by positivity)
          _ = d₀ / (2 * L m) := by field_simp
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.log_inv, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left h14 (Real.log_nonneg (one_le_two (α := ℝ)))]
    have hfl' : (0 : ℝ) ≤ ⌊M' / w m⌋ := by exact_mod_cast hfl m
    have hM'0 : 0 ≤ M' := le_max_right _ _
    calc u m ≤ ((2 * M' / c₁ + 1) * Real.exp (Real.log 3 * γ * m)) *
          (9 * (2 * R + 5) ^ 2 * Real.exp (Real.log 3 * (ω / 2) * m)) *
          (2 * Real.exp (-(d₀ / 2 * Real.log 2 * Real.exp (Real.log 3 * (ω / 4) * m)))) :=
          mul_le_mul (mul_le_mul h1 h5 (Nat.cast_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left h12 two_pos.le) (by positivity) (by positivity)
      _ = D * Real.exp ((Real.log 3 * γ + Real.log 3 * (ω / 2)) * m -
            d₀ / 2 * Real.log 2 * Real.exp (Real.log 3 * (ω / 4) * m)) := by
          rw [hD, sub_eq_add_neg, Real.exp_add, add_mul (Real.log 3 * γ), Real.exp_add]; ring
  -- Borel-Cantelli
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 hxsmall
  have hBC : ∀ᵐ ω' ∂P, ∀ᶠ m in atTop, ω' ∉ if m₂ ≤ m then E m else ∅ := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun m => ?_))
    split_ifs with h
    · exact hPE m (hm₂ m h)
    · simp
  filter_upwards [hBC, StableNet.proof φ μ hφ hμ γ hγ C Λ hΛ V hV Ω P W ψ hW hψ] with ω' h1 h2
  obtain ⟨L₀, hL₀, hnet⟩ := h2
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (h1.and (hLt.eventually (ge_mem_nhds hL₀)))
  refine ⟨a (max m₀ m₂), ha0 _, fun a' ha' hle n hn T hT hTV hTn => ?_⟩
  obtain ⟨m, hm, rfl⟩ := exists_eq_of_triadic ha' hle
  obtain ⟨hmE, hmL⟩ := hm₀ m ((le_max_left _ _).trans hm)
  rw [ite_eq_left ((le_max_right _ _).trans hm)] at hmE
  change (T.card : ℕ) ≤ 2 * {k ∈ (T : Set (Fin 2 → ℤ)) |
    IsStableSquare (Λ (L m)) γ (L m) (n * w m) (ψ ω') k}.ncard
  change |(n : ℝ) * w m| ≤ M at hn
  change ∀ k ∈ T, (meshSquare (L m) k ∩ V).Nonempty at hTV
  change d₀ / (2 * L m) ≤ (T.card : ℝ) at hTn
  have hsite := hΛ (L m) ⟨hL0 m, hL1 m⟩
  have hstable : ∀ k ∈ T, ¬ bad m (n * w m) k ω' →
      IsStableSquare (Λ (L m)) γ (L m) (n * w m) (ψ ω') k := by
    intro k hk hgood
    have h3 := not_not.1 hgood
    obtain ⟨h4, h5⟩ := hnet (L m) (hsc m).1 hmL k (hTV k hk)
    refine ⟨hL0 m, ?_, (ψ ω').continuous.continuousOn, h4, h5,
      fun x hx y hy => (h3 x hx y hy).1, fun x hx y hy => (h3 x hx y hy).2⟩
    rintro _ ⟨v, hv, rfl⟩
    have h6 := hsite.subset hv
    change 3 * L m ≤ dist (meshCentre (L m) k + v) (meshCentre (L m) k) ∧
      dist (meshCentre (L m) k + v) (meshCentre (L m) k) ≤ 5 * L m
    change 3 * L m ≤ dist v 0 ∧ dist v 0 ≤ 5 * L m at h6
    rwa [dist_self_add_left, ← dist_zero_right]
  by_contra hcon
  rw [not_le] at hcon
  refine hmE (mem_biUnion (x := n) ?_ (mem_biUnion (x := T) ?_ ?_))
  · have h3 : |(n : ℝ)| ≤ M' / w m := by
      rw [le_div_iff₀ (hw0 m), ← abs_of_pos (hw0 m), ← abs_mul]
      exact hn.trans (le_max_left _ _)
    have h4 := abs_le.1 h3
    refine Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 h4.2⟩
    have h5 : -n ≤ ⌊M' / w m⌋ := Int.le_floor.2 (by push_cast; linarith [h4.1])
    omega
  · have hne : Nonempty (T : Set (Fin 2 → ℤ)) := hT.nonempty
    obtain ⟨⟨k, hk⟩⟩ := hne
    refine ⟨hT, ⟨k, hk, hKmem m k ((hTV k hk).mono (inter_subset_inter_right _ hVR))⟩,
      Nat.ceil_le.2 hTn⟩
  · change T.card < 2 * (T.filter fun k => bad m (n * w m) k ω').card
    have h3 : {k ∈ (T : Set (Fin 2 → ℤ)) |
        IsStableSquare (Λ (L m)) γ (L m) (n * w m) (ψ ω') k}.ncard +
        (T.filter fun k => bad m (n * w m) k ω').card ≥ T.card := by
      have h4 : (T.filter fun k => ¬ bad m (n * w m) k ω').card ≤ {k ∈ (T : Set (Fin 2 → ℤ)) |
          IsStableSquare (Λ (L m)) γ (L m) (n * w m) (ψ ω') k}.ncard := by
        rw [← ncard_coe_finset]
        refine ncard_le_ncard (fun k hk => ?_) (T.finite_toSet.subset fun k hk => hk.1)
        rw [Finset.coe_filter] at hk
        exact ⟨hk.1, hstable k hk.1 hk.2⟩
      have h5 := Finset.card_filter_add_card_filter_not (s := T) fun k => bad m (n * w m) k ω'
      omega
    omega

end PlanarASD
