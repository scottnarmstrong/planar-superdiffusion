module

public import PlanarASD.Statements.Background.Topology.Contours
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Box dimension by mesh squares

Proof of `BoxDimension.Stmt` (used for Corollary 1.1). A disk of
radius `r` meets at most `16` mesh squares of side `r`, and the points of `K` in the squares of side
`r` that meet `K` form a net of radius `2r`. The dilations follow from the behaviour of the covering
numbers under similarities.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace PlanarASD

/-- The mesh squares of side `r` that meet `K`. -/
private def squaresMeeting (K : Set Plane) (r : ℝ) : Set (Fin 2 → ℤ) :=
  {k | (K ∩ meshSquare r k).Nonempty}

private theorem mem_meshSquare_of_floor {r : ℝ} (hr : 0 < r) (z : Plane) :
    z ∈ meshSquare r (fun i => ⌊z i / r⌋) := by
  refine mem_meshSquare.2 fun i => ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (Int.floor_le (z i / r)) hr.le
    rwa [mul_div_cancel₀ _ hr.ne'] at this
  · have := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (z i / r)).le hr.le
    rwa [mul_div_cancel₀ _ hr.ne'] at this

/-- Two points of a mesh square of side `r` are within `2r`. -/
private theorem dist_le_of_mem_meshSquare {r : ℝ} (hr : 0 ≤ r) {k : Fin 2 → ℤ} {x y : Plane}
    (hx : x ∈ meshSquare r k) (hy : y ∈ meshSquare r k) : dist x y ≤ 2 * r := by
  have hc : ∀ i, |(x - y) i| ≤ r := fun i => by
    have e : (x - y) i = x i - y i := by simp
    have h1 := mem_meshSquare.1 hx i
    have h2 := mem_meshSquare.1 hy i
    rw [e]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by linarith)]
  have s0 : ‖(x - y) 0‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc 0) 2
  have s1 : ‖(x - y) 1‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc 1) 2
  nlinarith

/-- A net of radius `2r` in `K` has at most as many points as there are squares that meet `K`. -/
private theorem coveringNumber_le_squares (K : Set Plane) {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber (2 * r) K ≤ (squaresMeeting K r).encard := by
  classical
  have hr' : (0 : ℝ) < r := hr
  have h : ∀ k ∈ squaresMeeting K r, ∃ x, x ∈ K ∧ x ∈ meshSquare (r : ℝ) k := fun k hk => hk
  choose! pt hptK hptS using h
  have hcov : Metric.IsCover (2 * r) K (pt '' squaresMeeting K r) := by
    intro x hx
    have hk : (fun i => ⌊x i / r⌋) ∈ squaresMeeting K r := ⟨x, hx, mem_meshSquare_of_floor hr' x⟩
    refine ⟨_, mem_image_of_mem pt hk, ?_⟩
    have := dist_le_of_mem_meshSquare hr'.le (mem_meshSquare_of_floor hr' x) (hptS _ hk)
    change edist x (pt _) ≤ ((2 * r : ℝ≥0) : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by push_cast; exact this)
  refine (hcov.coveringNumber_le_encard ?_).trans (encard_image_le _ _)
  rintro _ ⟨k, hk, rfl⟩
  exact hptK k hk

/-- A disk of radius `r` meets at most `16` mesh squares of side `r`. -/
private theorem squares_le_coveringNumber (K : Set Plane) {r : ℝ≥0} (hr : 0 < r) :
    (squaresMeeting K r).encard ≤ 16 * Metric.coveringNumber r K := by
  classical
  have hr' : (0 : ℝ) < r := hr
  by_cases htop : Metric.coveringNumber r K = ⊤
  · rw [htop, ENat.mul_top (by norm_num)]; exact le_top
  obtain ⟨C, -, hCf, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber htop
  let box : Plane → Finset (Fin 2 → ℤ) := fun c =>
    Fintype.piFinset fun i => Finset.Icc (⌊c i / r⌋ - 2) (⌊c i / r⌋ + 1)
  have hsub : squaresMeeting K r ⊆ ↑(hCf.toFinset.biUnion box) := by
    rintro k ⟨x, hx, hxk⟩
    obtain ⟨c, hc, hxc⟩ := hCcov hx
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨c, hCf.mem_toFinset.2 hc, ?_⟩)
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have hd : dist x c ≤ r := by
      have : edist x c ≤ (r : ℝ≥0∞) := hxc
      rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hr'.le] at this
    have hi : |x i - c i| ≤ r := by
      have := PiLp.norm_apply_le (x - c) i
      rw [dist_eq_norm] at hd
      simpa using this.trans hd
    have h1 := abs_le.1 hi
    have h2 := mem_meshSquare.1 hxk i
    have h3 : c i / r - 2 ≤ k i := by
      rw [sub_le_iff_le_add, div_le_iff₀ hr']
      nlinarith [h1.1, h2.2]
    have h4 : (k i : ℝ) ≤ c i / r + 1 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hr']
      nlinarith [h1.2, h2.1]
    constructor
    · have : (⌊c i / r⌋ : ℝ) - 2 ≤ k i := by linarith [Int.floor_le (c i / r)]
      exact_mod_cast this
    · have : (k i : ℝ) < ⌊c i / r⌋ + 2 := by linarith [Int.lt_floor_add_one (c i / r)]
      have : k i < ⌊c i / r⌋ + 2 := by exact_mod_cast this
      omega
  have hbox : ∀ c, (box c).card = 16 := by
    intro c
    have h : ∀ n : ℤ, (Finset.Icc (n - 2) (n + 1)).card = 4 := fun n => by
      rw [Int.card_Icc, show n + 1 + 1 - (n - 2) = 4 by ring]; rfl
    simp [box, Fintype.card_piFinset, h]
  have hcard : (hCf.toFinset.biUnion box).card ≤ 16 * hCf.toFinset.card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_const_nat fun c _ => hbox c, mul_comm]
  rw [← hCcard, hCf.encard_eq_coe_toFinset_card]
  refine (encard_le_encard hsub).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

/-- A power of `r` with a negative exponent absorbs a constant as `r → 0`. -/
private theorem eventually_const_le_rpow (A : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, A ≤ (r : ℝ) ^ (-d) := by
  have h1 : Tendsto (fun r : ℝ≥0 => (r : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun r hr => NNReal.coe_pos.2 hr
  exact ((tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hd)).comp h1).eventually_ge_atTop A

/-- A power of `3` with a positive exponent absorbs a constant. -/
private theorem eventually_const_le_three_rpow (A : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, A ≤ (3 : ℝ) ^ ((n : ℝ) * d) := by
  have h : Tendsto (fun n : ℕ => (3 : ℝ) ^ ((n : ℝ) * d)) atTop atTop := by
    have e : (fun n : ℕ => (3 : ℝ) ^ ((n : ℝ) * d)) = fun n => ((3 : ℝ) ^ d) ^ n := by
      funext n
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [e]
    exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hd)
  exact h.eventually_ge_atTop A

/-- The side `3^{-n}`. -/
private noncomputable def side (n : ℕ) : ℝ≥0 := (3 : ℝ≥0) ^ (-(n : ℤ))

private theorem side_pos (n : ℕ) : 0 < side n := zpow_pos (by norm_num) _

private theorem coe_side (n : ℕ) : (side n : ℝ) = (3 : ℝ) ^ (-(n : ℤ)) := by
  simp [side]

private theorem coe_side_rpow (n : ℕ) (s : ℝ) : (side n : ℝ) ^ (-s) = (3 : ℝ) ^ ((n : ℝ) * s) := by
  rw [coe_side, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
  push_cast; ring_nf

private theorem tendsto_two_mul_side : Tendsto (fun n => 2 * side n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
    mul_pos (by norm_num) (side_pos n)⟩
  have h : Tendsto (fun n : ℕ => ((3 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ (by norm_num))
  have e : (fun n => 2 * side n) = fun n : ℕ => 2 * ((3 : ℝ≥0)⁻¹) ^ n := by
    funext n; rw [side, zpow_neg, zpow_natCast, inv_pow]
  rw [e]
  simpa using h.const_mul 2

/-- For small `r` there is a large `n` with `3^{-n}` between `a r` and `3 a r`. -/
private theorem eventually_exists_side {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, ∃ n : ℕ, N ≤ n ∧ a * r ≤ (side n : ℝ) ∧ (side n : ℝ) < 3 * (a * r) := by
  have hsmall : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, (r : ℝ) < (side N : ℝ) / (3 * a) := by
    have h : Tendsto (fun r : ℝ≥0 => (r : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (div_pos (side_pos N) (by linarith))
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr hr0
  have hr' : (0 : ℝ) < r := hr0
  have hsN : (side N : ℝ) ≤ 1 := by
    rw [coe_side]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have har : 0 < a * r := mul_pos ha hr'
  have h3ar : 3 * (a * r) < side N := by
    have := (lt_div_iff₀ (show (0 : ℝ) < 3 * a by linarith)).1 hr
    linarith
  have hx : 1 ≤ (a * r)⁻¹ := (one_le_inv₀ har).2 (by linarith)
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (show (1 : ℝ) < 3 by norm_num)
  have e : (side n : ℝ) = ((3 : ℝ) ^ n)⁻¹ := by rw [coe_side, zpow_neg, zpow_natCast]
  have h1 : a * r ≤ (side n : ℝ) := by
    rw [e]; exact (le_inv_comm₀ (by positivity) har).1 hn1
  have h2 : (side n : ℝ) < 3 * (a * r) := by
    rw [e]
    rw [pow_succ] at hn2
    have := (inv_lt_comm₀ har (by positivity)).1 hn2
    rw [mul_inv] at this
    linarith
  refine ⟨n, ?_, h1, h2⟩
  by_contra h
  have h3 : (3 : ℝ) ^ (-(N : ℤ)) ≤ (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h4 : (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (side n : ℝ) / 3 := by
    rw [coe_side, Nat.cast_succ, neg_add, zpow_add₀ (by norm_num), zpow_neg_one, div_eq_mul_inv]
  rw [← coe_side, h4] at h3
  linarith

private theorem upper_of_squares {K : Set Plane} {D : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((squaresMeeting K (side n)).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((3 : ℝ) ^ (n * (D + ε)))) :
    UpperBoxDimLE K D := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
  set s := D + ε / 2 with hs
  set A : ℝ := max (6 ^ s) (2 ^ s) with hA
  filter_upwards [eventually_exists_side (a := 1 / 6) (by norm_num) N,
    eventually_const_le_rpow A (d := ε / 2) (by positivity), self_mem_nhdsWithin]
    with r ⟨n, hn, h1, h2⟩ hAr hr0
  have hr' : (0 : ℝ) < r := hr0
  have hr2 : 2 * side n ≤ r := by
    have : (2 * side n : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have h3 : (Metric.coveringNumber r K : ℝ≥0∞) ≤ ((squaresMeeting K (side n)).encard : ℝ≥0∞) := by
    exact_mod_cast (Metric.coveringNumber_anti hr2).trans
      (coveringNumber_le_squares K (side_pos n))
  refine h3.trans ((hN n hn).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [← coe_side_rpow]
  have hsn : (0 : ℝ) < side n := side_pos n
  have h4 : (side n : ℝ) ^ (-s) ≤ A * (r : ℝ) ^ (-s) := by
    rcases le_total 0 s with h | h
    · refine le_trans (Real.rpow_le_rpow_of_nonpos (x := (r : ℝ) / 6) (by positivity)
        (by linarith) (neg_nonpos.2 h)) ?_
      rw [Real.div_rpow hr'.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6),
        div_inv_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · refine le_trans (Real.rpow_le_rpow (z := -s) hsn.le
        (show (side n : ℝ) ≤ r / 2 by linarith) (neg_nonneg.2 h)) ?_
      rw [Real.div_rpow hr'.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine h4.trans ((mul_le_mul_of_nonneg_right hAr (by positivity)).trans (le_of_eq ?_))
  rw [← Real.rpow_add hr', hs]
  congr 1
  ring

private theorem squares_of_upper {K : Set Plane} {D : ℝ} (h : UpperBoxDimLE K D) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((squaresMeeting K (side n)).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((3 : ℝ) ^ (n * (D + ε))) := by
  intro ε hε
  have hside : Tendsto side atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall side_pos⟩
    have := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_two_mul_side).const_mul (2⁻¹ : ℝ≥0)
    simpa [← mul_assoc] using this
  filter_upwards [hside.eventually (h (ε / 2) (by positivity)),
    eventually_const_le_three_rpow 16 (d := ε / 2) (by positivity)] with n hn h16
  have h1 : ((squaresMeeting K (side n)).encard : ℝ≥0∞)
      ≤ 16 * (Metric.coveringNumber (side n) K : ℝ≥0∞) := by
    exact_mod_cast squares_le_coveringNumber K (side_pos n)
  refine h1.trans ((mul_le_mul_right hn 16).trans ?_)
  rw [coe_side_rpow, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h16 (by positivity)).trans
    (le_of_eq ?_))
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

private theorem lower_of_squares {K : Set Plane} {D : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal ((3 : ℝ) ^ (n * (D - ε))) ≤ ((squaresMeeting K (side n)).encard : ℝ≥0∞)) :
    LowerBoxDimGE K D := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
  set s := D - ε / 2 with hs
  set A : ℝ := max (3 ^ s) 1 with hA
  filter_upwards [eventually_exists_side (a := 1) one_pos N,
    eventually_const_le_rpow (16 * A) (d := ε / 2) (by positivity), self_mem_nhdsWithin]
    with r ⟨n, hn, h1, h2⟩ hAr hr0
  have hr' : (0 : ℝ) < r := hr0
  rw [one_mul] at h1 h2
  have hrn : r ≤ side n := by exact_mod_cast h1
  have h3 : ((squaresMeeting K (side n)).encard : ℝ≥0∞)
      ≤ 16 * (Metric.coveringNumber r K : ℝ≥0∞) := by
    exact_mod_cast (squares_le_coveringNumber K (side_pos n)).trans
      (mul_le_mul_right (Metric.coveringNumber_anti hrn) 16)
  have h4 := (hN n hn).trans h3
  rw [← coe_side_rpow] at h4
  have hsn : (0 : ℝ) < side n := side_pos n
  have h5 : (r : ℝ) ^ (-s) ≤ A * (side n : ℝ) ^ (-s) := by
    rcases le_total 0 s with h | h
    · have h6 : (side n : ℝ) / 3 ≤ r := by linarith
      refine le_trans (Real.rpow_le_rpow_of_nonpos (x := (side n : ℝ) / 3) (by positivity)
        h6 (neg_nonpos.2 h)) ?_
      rw [Real.div_rpow hsn.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        div_inv_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · refine le_trans (Real.rpow_le_rpow (z := -s) hr'.le h1 (neg_nonneg.2 h)) ?_
      exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  have hA0 : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h7 : (r : ℝ) ^ (-(D - ε)) * (16 * A) ≤ A * (side n : ℝ) ^ (-s) := by
    refine le_trans (mul_le_mul_of_nonneg_left hAr (by positivity)) (le_trans (le_of_eq ?_) h5)
    rw [← Real.rpow_add hr', hs]
    congr 1
    ring
  have h8 : 16 * (r : ℝ) ^ (-(D - ε)) ≤ (side n : ℝ) ^ (-s) := by
    refine le_of_mul_le_mul_left ?_ hA0
    linarith
  have h9 : 16 * ENNReal.ofReal ((r : ℝ) ^ (-(D - ε)))
      ≤ 16 * (Metric.coveringNumber r K : ℝ≥0∞) := by
    refine le_trans ?_ h4
    rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h8
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h9

private theorem squares_of_lower {K : Set Plane} {D : ℝ} (h : LowerBoxDimGE K D) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((3 : ℝ) ^ (n * (D - ε))) ≤
        ((squaresMeeting K (side n)).encard : ℝ≥0∞) := by
  intro ε hε
  set s := D - ε / 2 with hs
  filter_upwards [tendsto_two_mul_side.eventually (h (ε / 2) (by positivity)),
    eventually_const_le_three_rpow (2 ^ s) (d := ε / 2) (by positivity)] with n hn h2
  have h1 : (Metric.coveringNumber (2 * side n) K : ℝ≥0∞)
      ≤ ((squaresMeeting K (side n)).encard : ℝ≥0∞) := by
    exact_mod_cast coveringNumber_le_squares K (side_pos n)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hn.trans h1)
  have e : (((2 * side n : ℝ≥0)) : ℝ) ^ (-s) = (2 : ℝ) ^ (-s) * (3 : ℝ) ^ ((n : ℝ) * s) := by
    rw [NNReal.coe_mul, Real.mul_rpow (by positivity) (NNReal.coe_nonneg _), coe_side_rpow]
    norm_num
  rw [e, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_add (by norm_num), hs]
  congr 1
  ring

/-- A similarity of ratio `|c|` does not increase the covering numbers at the scaled radius. -/
private theorem coveringNumber_similarity_le (K : Set Plane) (z : Plane) (c : ℝ) (r : ℝ≥0) :
    Metric.coveringNumber (‖c‖₊ * r) ((fun x => z + c • x) '' K) ≤ Metric.coveringNumber r K := by
  by_cases htop : Metric.coveringNumber r K = ⊤
  · rw [htop]; exact le_top
  obtain ⟨C, hCK, -, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber htop
  have hcov : Metric.IsCover (‖c‖₊ * r) ((fun x => z + c • x) '' K)
      ((fun x => z + c • x) '' C) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hCcov hx
    refine ⟨_, mem_image_of_mem _ hy, ?_⟩
    have h : edist x y ≤ (r : ℝ≥0∞) := hxy
    change edist (z + c • x) (z + c • y) ≤ ((‖c‖₊ * r : ℝ≥0) : ℝ≥0∞)
    rw [edist_add_left, edist_smul₀, ENNReal.coe_mul, ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_right h _
  refine (hcov.coveringNumber_le_encard (image_mono hCK)).trans ?_
  exact (encard_image_le _ _).trans hCcard.le

private theorem tendsto_const_mul_nhdsGT {a : ℝ≥0} (ha : 0 < a) :
    Tendsto (fun r => a * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun r : ℝ≥0 => a * r) (𝓝 0) (𝓝 (a * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun r hr => mul_pos ha hr

private theorem upperBoxDimLE_similarity {K : Set Plane} {D : ℝ} (z : Plane) {c : ℝ} (hc : c ≠ 0)
    (h : UpperBoxDimLE K D) : UpperBoxDimLE ((fun x => z + c • x) '' K) D := by
  intro ε hε
  have ha : 0 < ‖c‖₊ := nnnorm_pos.2 hc
  have hinv : 0 < ‖c‖₊⁻¹ := inv_pos.2 ha
  filter_upwards [(tendsto_const_mul_nhdsGT hinv).eventually (h (ε / 2) (by positivity)),
    eventually_const_le_rpow (((‖c‖₊⁻¹ : ℝ≥0) : ℝ) ^ (-(D + ε / 2))) (d := ε / 2)
      (by positivity), self_mem_nhdsWithin] with r hr hA hr0
  have hr' : (0 : ℝ) < r := hr0
  have h1 := coveringNumber_similarity_le K z c (‖c‖₊⁻¹ * r)
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at h1
  have h2 : (Metric.coveringNumber r ((fun x => z + c • x) '' K) : ℝ≥0∞)
      ≤ (Metric.coveringNumber (‖c‖₊⁻¹ * r) K : ℝ≥0∞) := by exact_mod_cast h1
  refine h2.trans (hr.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) hr'.le]
  refine (mul_le_mul_of_nonneg_right hA (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_add hr']
  congr 1
  ring

private theorem lowerBoxDimGE_similarity {K : Set Plane} {D : ℝ} (z : Plane) {c : ℝ} (hc : c ≠ 0)
    (h : LowerBoxDimGE ((fun x => z + c • x) '' K) D) : LowerBoxDimGE K D := by
  intro ε hε
  have ha : 0 < ‖c‖₊ := nnnorm_pos.2 hc
  filter_upwards [(tendsto_const_mul_nhdsGT ha).eventually (h (ε / 2) (by positivity)),
    eventually_const_le_rpow (((‖c‖₊ : ℝ≥0) : ℝ) ^ (D - ε / 2)) (d := ε / 2)
      (by positivity), self_mem_nhdsWithin] with r hr hA hr0
  have hr' : (0 : ℝ) < r := hr0
  have ha' : (0 : ℝ) < ‖c‖₊ := ha
  have h2 : (Metric.coveringNumber (‖c‖₊ * r) ((fun x => z + c • x) '' K) : ℝ≥0∞)
      ≤ (Metric.coveringNumber r K : ℝ≥0∞) := by
    exact_mod_cast coveringNumber_similarity_le K z c r
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hr.trans h2)
  rw [NNReal.coe_mul, Real.mul_rpow ha'.le hr'.le, Real.rpow_neg ha'.le, inv_mul_eq_div,
    le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right hA (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_add hr']
  congr 1
  ring

/-- The box dimensions can be computed with the mesh squares of side `3^{-n}`, and they do not
change under translations and dilations; used for Corollary 1.1. -/
theorem BoxDimension.proof : BoxDimension.Stmt := by
  intro K D
  have e : ∀ n : ℕ, {k | (K ∩ meshSquare ((3 : ℝ) ^ (-(n : ℤ))) k).Nonempty}
      = squaresMeeting K (side n) := fun n => by
    rw [coe_side]; rfl
  simp only [e]
  refine ⟨⟨squares_of_upper, upper_of_squares⟩, ⟨squares_of_lower, lower_of_squares⟩,
    fun z c hc => ?_⟩
  have hinv : (fun x : Plane => -(c⁻¹ • z) + c⁻¹ • x) '' ((fun x => z + c • x) '' K) = K := by
    rw [image_image]
    have : ∀ x : Plane, -(c⁻¹ • z) + c⁻¹ • (z + c • x) = x := fun x => by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_add_cancel_left]
    simp only [this, image_id']
  refine ⟨⟨fun h => ?_, upperBoxDimLE_similarity z hc⟩, ⟨lowerBoxDimGE_similarity z hc,
    fun h => ?_⟩⟩
  · have := upperBoxDimLE_similarity (-(c⁻¹ • z)) (inv_ne_zero hc) h
    rwa [hinv] at this
  · refine lowerBoxDimGE_similarity (-(c⁻¹ • z)) (inv_ne_zero hc) ?_
    rwa [hinv]

end PlanarASD
