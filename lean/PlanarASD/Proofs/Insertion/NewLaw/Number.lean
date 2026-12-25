module

public import PlanarASD.Statements.Insertion.Sites
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The number of sites

Proof of `SiteNumber.Stmt`, (10.13), §10.6. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

/-- Integers `m` with `A ≤ s m ≤ B`. -/
private theorem exists_int_finset {s A B : ℝ} (hs : 0 < s) (hAB : A ≤ B) :
    ∃ F : Finset ℤ, (∀ m : ℤ, A ≤ s * m → s * m ≤ B → m ∈ F) ∧ (F.card : ℝ) ≤ (B - A) / s + 1 := by
  refine ⟨Finset.Icc ⌈A / s⌉ ⌊B / s⌋, fun m h1 h2 => Finset.mem_Icc.2
    ⟨Int.ceil_le.2 ((div_le_iff₀' hs).2 h1), Int.le_floor.2 ((le_div_iff₀' hs).2 h2)⟩, ?_⟩
  have h0 : A / s ≤ B / s := div_le_div_of_nonneg_right hAB hs.le
  have h3 := Int.floor_le (B / s)
  have h4 := Int.le_ceil (A / s)
  rw [Int.card_Icc, sub_div]
  rcases le_total 0 (⌊B / s⌋ + 1 - ⌈A / s⌉) with h | h
  · have : (((⌊B / s⌋ + 1 - ⌈A / s⌉).toNat : ℤ) : ℝ) = ((⌊B / s⌋ + 1 - ⌈A / s⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h]
    rw [Int.cast_natCast] at this
    rw [this]
    push_cast
    linarith
  · rw [Int.toNat_of_nonpos h]
    push_cast
    linarith

/-- `16 (N + 1) ≤ 3 ^ (N / 10)` for large `N`. -/
private theorem eventually_scale (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    K * (N + 1) * ((3 : ℝ) ^ (-(1 / 10) : ℝ)) ^ N ≤ 1 := by
  set q : ℝ := (3 : ℝ) ^ (-(1 / 10) : ℝ) with hq
  have h0 : 0 < q := by positivity
  have h1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h2 : |q| < 1 := by rwa [abs_of_pos h0]
  have h3 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 h2
  have h4 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 h2
  have h5 := (h3.add h4).const_mul K
  rw [add_zero, mul_zero] at h5
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h5.eventually (gt_mem_nhds one_pos))
  exact ⟨N₀, fun N hN => (le_of_eq (by ring)).trans (hN₀ N hN).le⟩

/-- Step `u.number.sites`, §10.6. -/
theorem SiteNumber.proof : SiteNumber.Stmt := by
  classical
  intro V hV
  obtain ⟨M, hM⟩ := hV.subset_closedBall 0
  set M' := max M 1 with hM'
  have hM1 : 1 ≤ M' := le_max_right _ _
  obtain ⟨N₁, hN₁⟩ := eventually_scale 32
  obtain ⟨N₂, hN₂⟩ := eventually_scale (16 * M' ^ 2)
  set N₀ := max (max N₁ N₂) 20 with hN₀
  refine ⟨(3 : ℝ) ^ (-(N₀ : ℤ)), ⟨by positivity, zpow_lt_one_of_neg₀ (by norm_num) (by lia)⟩, ?_⟩
  rintro L ⟨n, rfl⟩ hL
  have hn := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hL
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = -(N : ℤ) := ⟨n.natAbs, by lia⟩
  have hN : N₀ ≤ N := by lia
  have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN20 : 20 ≤ N := (le_max_right _ _).trans hN
  set L : ℝ := (3 : ℝ) ^ (-(N : ℤ)) with hLd
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by lia)
  have hLp : ∀ s : ℝ, L ^ s = (3 : ℝ) ^ (-(N * s) : ℝ) := fun s => by
    rw [hLd, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    ring_nf
  have hq : ((3 : ℝ) ^ (-(1 / 10) : ℝ)) ^ N = L ^ (1 / 10 : ℝ) := by
    rw [hLp, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hN20' : (20 : ℝ) ≤ N := by exact_mod_cast hN20
  -- the radii
  obtain ⟨FR, hFR, hFRc⟩ := exists_int_finset (s := 1) (A := -(6 / 5 * N)) (B := -(11 / 10 * N))
    one_pos (by linarith)
  have hrad : siteRadii L ⊆ (fun n : ℤ => (3 : ℝ) ^ n) '' (FR : Set ℤ) := by
    rintro R ⟨⟨n, rfl⟩, h1, h2⟩
    rw [hLp, ← Real.rpow_intCast, Real.rpow_le_rpow_left_iff (by norm_num)] at h1 h2
    exact ⟨n, hFR n (by linarith) (by linarith), rfl⟩
  have hFRc' : (FR.card : ℝ) ≤ N + 1 := hFRc.trans (by linarith)
  have hradne : (siteRadii L).Nonempty := by
    refine ⟨(3 : ℝ) ^ ⌊-(11 / 10 * N : ℝ)⌋, ⟨_, rfl⟩, ?_, ?_⟩ <;>
      rw [hLp, ← Real.rpow_intCast, Real.rpow_le_rpow_left_iff (by norm_num)]
    · linarith [Int.lt_floor_add_one (-(11 / 10 * N : ℝ))]
    · linarith [Int.floor_le (-(11 / 10 * N : ℝ))]
  -- the lattice points in one square
  obtain ⟨-, hs1, hs2⟩ := triadicFloor_spec (Real.rpow_pos_of_pos hL0 (13 / 10))
  set s := triadicFloor (L ^ (13 / 10 : ℝ)) with hs
  have hp : 0 < L ^ (13 / 10 : ℝ) := by positivity
  have hs0 : 0 < s := by linarith
  have hLs : L / s + 1 ≤ 4 * L ^ (-(3 / 10) : ℝ) := by
    have h1 : 1 ≤ L ^ (-(3 / 10) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hL0 hL1 (by norm_num)
    have h2 : L / s ≤ 3 * L ^ (-(3 / 10) : ℝ) := by
      rw [div_le_iff₀ hs0]
      have h3 : L = L ^ (-(3 / 10) : ℝ) * L ^ (13 / 10 : ℝ) := by
        rw [← Real.rpow_add hL0]; norm_num
      have h4 : 0 < L ^ (-(3 / 10) : ℝ) := by positivity
      nlinarith
    linarith
  have hlat : ∀ k : Fin 2 → ℤ, ∃ F : Finset Plane, meshSquare L k ∩ siteLattice L ⊆ F ∧
      (F.card : ℝ) ≤ 16 * L ^ (-(6 / 10) : ℝ) := by
    intro k
    choose G hG hGc using fun i : Fin 2 =>
      exists_int_finset (s := s) (A := L * k i) (B := L * (k i + 1)) hs0 (by linarith)
    refine ⟨(Fintype.piFinset G).image fun m => WithLp.toLp 2 fun i => s * m i, ?_, ?_⟩
    · rintro y ⟨hy, m, hm⟩
      rw [mem_meshSquare] at hy
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun i => ?_, ?_⟩)
      · exact hG i _ (by rw [← hm]; exact (hy i).1) (by rw [← hm]; exact (hy i).2)
      · ext i
        exact (hm i).symm
    · have h1 : ∀ i, ((G i).card : ℝ) ≤ 4 * L ^ (-(3 / 10) : ℝ) := fun i =>
        (hGc i).trans ((le_of_eq (by ring)).trans hLs)
      have h2 : ((Fintype.piFinset G).card : ℝ) ≤ (4 * L ^ (-(3 / 10) : ℝ)) ^ 2 := by
        rw [Fintype.card_piFinset, Fin.prod_univ_two, sq]
        push_cast
        exact mul_le_mul (h1 0) (h1 1) (by positivity) (by positivity)
      refine (Nat.cast_le.2 Finset.card_image_le).trans (h2.trans (le_of_eq ?_))
      rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL0.le]
      norm_num
  have hbase : 32 * ((N : ℝ) + 1) * L ^ (1 / 10 : ℝ) ≤ 1 := hq ▸ hN₁ N hNN₁
  have hbase₂ : 16 * M' ^ 2 * ((N : ℝ) + 1) * L ^ (1 / 10 : ℝ) ≤ 1 := hq ▸ hN₂ N hNN₂
  have hx : 0 < L ^ (1 / 10 : ℝ) := by positivity
  have hone : ∀ k : Fin 2 → ℤ, ∃ F : Finset Site, {i ∈ sites V L | i.1 = k} ⊆ F ∧
      (F.card : ℝ) ≤ L ^ (-(7 / 10) : ℝ) := by
    intro k
    obtain ⟨F, hF, hFc⟩ := hlat k
    refine ⟨{k} ×ˢ (F ×ˢ FR.image fun n : ℤ => (3 : ℝ) ^ n), ?_, ?_⟩
    · rintro ⟨k', y, R⟩ ⟨⟨-, h1, h2⟩, h3⟩
      have h3' : k' = k := h3
      subst h3'
      obtain ⟨n, hn, h4⟩ := hrad h2
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_singleton_self _,
        Finset.mem_product.2 ⟨hF h1, Finset.mem_image.2 ⟨n, hn, h4⟩⟩⟩)
    · rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul]
      push_cast
      have h1 : ((FR.image fun n : ℤ => (3 : ℝ) ^ n).card : ℝ) ≤ N + 1 :=
        (Nat.cast_le.2 Finset.card_image_le).trans hFRc'
      have h2 : L ^ (-(6 / 10) : ℝ) = L ^ (-(7 / 10) : ℝ) * L ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_add hL0]; norm_num
      have h3 : 0 < L ^ (-(7 / 10) : ℝ) := by positivity
      calc _ ≤ 16 * L ^ (-(6 / 10) : ℝ) * (N + 1) :=
            mul_le_mul hFc h1 (by positivity) (by positivity)
        _ = L ^ (-(7 / 10) : ℝ) * (16 * (N + 1) * L ^ (1 / 10 : ℝ)) := by rw [h2]; ring
        _ ≤ L ^ (-(7 / 10) : ℝ) * 1 := mul_le_mul_of_nonneg_left (by nlinarith) h3.le
        _ = _ := mul_one _
  -- the squares
  obtain ⟨GS, hGS, hGSc⟩ := exists_int_finset (s := L) (A := -(M' + 1)) (B := M') hL0 (by linarith)
  have hGSc' : (GS.card : ℝ) ≤ 4 * M' / L := by
    refine hGSc.trans ?_
    rw [div_add_one hL0.ne']
    exact div_le_div_of_nonneg_right (by linarith) hL0.le
  choose F hF hFc using hone
  have hall : sites V L ⊆ ((Fintype.piFinset fun _ : Fin 2 => GS).biUnion F : Finset Site) := by
    intro i hi
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i.1, Fintype.mem_piFinset.2 fun j => ?_,
      hF i.1 ⟨hi, rfl⟩⟩)
    obtain ⟨x, hx1, hx2⟩ := hi.1
    have h1 : ‖x‖ ≤ M' := (mem_closedBall_zero_iff.1 (hM hx2)).trans (le_max_left _ _)
    have h2 := abs_le.1 ((PiLp.norm_apply_le x j).trans h1)
    have h3 := mem_meshSquare.1 hx1 j
    exact hGS _ (by nlinarith [h3.2, h2.1]) (by linarith [h3.1, h2.2])
  refine ⟨(FR.finite_toSet.image _).subset hrad, hradne, fun k => ?_, ?_⟩
  · have h1 := encard_le_encard (hF k)
    rw [encard_coe_eq_coe_finsetCard] at h1
    refine le_trans (ENat.toENNReal_mono h1) ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hFc k)
  · have h1 := encard_le_encard hall
    rw [encard_coe_eq_coe_finsetCard] at h1
    refine le_trans (ENat.toENNReal_mono h1) ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (((Fintype.piFinset fun _ : Fin 2 => GS).biUnion F).card : ℝ) ≤
        ∑ k ∈ Fintype.piFinset fun _ : Fin 2 => GS, ((F k).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h2.trans ((Finset.sum_le_sum fun k _ => hFc k).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Fin.prod_univ_two]
    push_cast
    have h3 : 0 < L ^ (-(7 / 10) : ℝ) := by positivity
    have h4 : (GS.card : ℝ) * GS.card ≤ 4 * M' / L * (4 * M' / L) :=
      mul_le_mul hGSc' hGSc' (by positivity) (by positivity)
    have h5 : L ^ (1 / 10 : ℝ) * L ^ (-3 : ℝ) * L ^ (2 / 10 : ℝ) = L ^ (-(7 / 10) : ℝ) / L ^ 2 := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_natCast, ← Real.rpow_sub hL0]
      norm_num
    have h6 : L ^ (2 / 10 : ℝ) ≤ 1 := Real.rpow_le_one hL0.le hL1 (by norm_num)
    have h7 : 0 < L ^ (-3 : ℝ) := by positivity
    have h8 : 16 * M' ^ 2 * L ^ (1 / 10 : ℝ) ≤ 1 := by nlinarith [sq_nonneg M']
    calc _ ≤ 4 * M' / L * (4 * M' / L) * L ^ (-(7 / 10) : ℝ) :=
          mul_le_mul_of_nonneg_right h4 h3.le
      _ = 16 * M' ^ 2 * (L ^ (-(7 / 10) : ℝ) / L ^ 2) := by field_simp; ring
      _ = L ^ (-3 : ℝ) * ((16 * M' ^ 2 * L ^ (1 / 10 : ℝ)) * L ^ (2 / 10 : ℝ)) := by
          rw [← h5]; ring
      _ ≤ L ^ (-3 : ℝ) * 1 := mul_le_mul_of_nonneg_left
          ((mul_le_mul h8 h6 (by positivity) one_pos.le).trans_eq (one_mul 1)) h7.le
      _ = _ := mul_one _

end PlanarASD
