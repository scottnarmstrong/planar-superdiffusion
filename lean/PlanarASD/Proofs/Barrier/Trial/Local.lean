module

public import PlanarASD.Proofs.Barrier.Trial.Pointwise
public import PlanarASD.Proofs.Barrier.Trial.Stream
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! `TrialLocal.Stmt`, the deterministic part of Proposition 3.3(ii): the Hölder
bound of `V`, the bound of the cost density, and its integral over a mesh square in terms of
the counts `N_r(S,h)`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD.Trial

/-- The set `{1/2 ≤ |x| ≤ 3/2}`. -/
private def wide : Set Plane := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2}

private theorem ring_subset_wide : floodRing ⊆ wide := fun _ hx =>
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The Hölder bound of `P` on the whole plane, proof of Proposition 3.3. -/
private theorem abs_height_sub_le_holder {f : C(Plane, ℝ)} (hf : f ∈ ringEvent) {β M : ℝ}
    (hβ : 0 < β) (hM : 0 ≤ M)
    (hol : ∀ x ∈ wide, ∀ y ∈ wide, |f x - f y| ≤ M * ‖x - y‖ ^ β) (x y : Plane) :
    |height f x - height f y| ≤ M * 2 ^ β * ‖x - y‖ ^ β := by
  have h0 : 0 ≤ M * 2 ^ β * ‖x - y‖ ^ β := by positivity
  by_cases hne : height f x = height f y
  · rw [hne, sub_self, abs_zero]; exact h0
  have hxy : x ≠ y := fun h => hne (by rw [h])
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set G := Metric.ball (midpoint ℝ x y) ‖x - y‖ with hG
  have hx : x ∈ G := by
    rw [hG, Metric.mem_ball, dist_left_midpoint, dist_eq_norm, Real.norm_of_nonneg zero_le_two]
    linarith
  have hy : y ∈ G := by
    rw [hG, Metric.mem_ball, dist_right_midpoint, dist_eq_norm, Real.norm_of_nonneg zero_le_two]
    linarith
  refine (abs_height_sub_le_osc f hx hy).trans
    (((FloodHeightOsc.proof _ (BarrierAsm.isLowHigh_sub hf)).2 G
      (convex_ball _ _).isPreconnected ⟨x, hx, y, hy, hne⟩).trans ?_)
  refine Metric.diam_le_of_forall_dist_le h0 ?_
  rintro _ ⟨a, ⟨ha, har⟩, rfl⟩ _ ⟨b, ⟨hb, hbr⟩, rfl⟩
  rw [Real.dist_eq, sub_sub_sub_cancel_right]
  refine (hol a (ring_subset_wide har) b (ring_subset_wide hbr)).trans ?_
  rw [mul_assoc, ← Real.mul_rpow zero_le_two (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ hβ.le) hM
  rw [← dist_eq_norm]
  have h1 := Metric.mem_ball.mp ha
  have h2 := Metric.mem_ball.mp hb
  linarith [dist_triangle_right a b (midpoint ℝ x y)]

variable {η : Plane → ℝ} {r : ℝ}

private theorem abs_trialV_sub_le (hη : IsMollifier η) {f : C(Plane, ℝ)} (hf : f ∈ ringEvent)
    {β K : ℝ} (hP : ∀ x y, |height f x - height f y| ≤ K * ‖x - y‖ ^ β) (x y : Plane) :
    |trialV η r f x - trialV η r f y| ≤ K * ‖x - y‖ ^ β := by
  have hu := continuous_height hf
  have e : trialV η r f x - trialV η r f y =
      ∫ t, η t * (height f (y - r • t) - height f (x - r • t)) := by
    simp only [mul_sub]
    rw [integral_sub (integrable_eta_mul hη hu y) (integrable_eta_mul hη hu x)]
    simp only [trialV, trialHeight]
    show 1 / 2 - (∫ t, η t * height f (x - r • t)) - (1 / 2 - ∫ t, η t * height f (y - r • t)) = _
    ring
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_eta hη).mul_const (K * ‖x - y‖ ^ β))
    (Filter.Eventually.of_forall fun t => ?_)).trans
    (by rw [integral_mul_const, hη.integral_eq_one, one_mul])
  rw [norm_mul, Real.norm_of_nonneg (hη.nonneg t), Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((hP _ _).trans_eq ?_) (hη.nonneg t)
  rw [sub_sub_sub_cancel_right, norm_sub_rev]

/-- The mesh square that contains a point. -/
private theorem exists_mem_meshSquare (hr : 0 < r) (x : Plane) : ∃ k, x ∈ meshSquare r k := by
  refine ⟨fun i => ⌊x i / r⌋, mem_meshSquare.mpr fun i => ?_⟩
  have h1 := Int.floor_le (x i / r)
  have h2 := Int.lt_floor_add_one (x i / r)
  rw [le_div_iff₀ hr] at h1
  rw [div_lt_iff₀ hr] at h2
  constructor <;> linarith

/-- The bound of `|∇P_r|` and of `|P_r - (f - m)|` where the gradient does not vanish, proof of
Proposition 3.3. -/
private theorem pointwise_holder (hη : IsMollifier η) (hr : 0 < r) (hr27 : r ≤ 1 / 27)
    {f : C(Plane, ℝ)} (hf : f ∈ ringEvent) {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (hol : ∀ x ∈ wide, ∀ y ∈ wide, |f x - f y| ≤ M * ‖x - y‖ ^ β) {k : Fin 2 → ℤ}
    {x : Plane} (hx : x ∈ meshSquare r k) (hg : ∇ (trialHeight η r f) x ≠ 0) :
    osc (height f) (Metric.ball (meshCentre r k) (2 * r)) ≤ M * 2 ^ β * 4 ^ β * r ^ β ∧
      |trialHeight η r f x - (f x - ringLevel f)| ≤ 2 * (M * 4 ^ β) * r ^ β := by
  have hab : ∀ a ∈ Metric.ball (meshCentre r k) (2 * r),
      ∀ b ∈ Metric.ball (meshCentre r k) (2 * r), ‖a - b‖ ^ β ≤ 4 ^ β * r ^ β := by
    intro a ha b hb
    rw [← Real.mul_rpow (by norm_num) hr.le]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hβ.le
    rw [← dist_eq_norm]
    linarith [dist_triangle_right a b (meshCentre r k), Metric.mem_ball.mp ha,
      Metric.mem_ball.mp hb]
  constructor
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [Real.dist_eq, mul_assoc (M * 2 ^ β)]
    exact (abs_height_sub_le_holder hf hβ hM hol a b).trans
      (mul_le_mul_of_nonneg_left (hab a ha b hb) (by positivity))
  · -- the disk of radius `2r` lies in the wide ring
    have hw : Metric.ball (meshCentre r k) (2 * r) ⊆ wide := by
      intro a ha
      obtain ⟨w, hwb, hwr, -⟩ := exists_shore_point hη hr hf hg
      have h1 : ‖a - w‖ ≤ 4 * r := by
        rw [← dist_eq_norm]
        have h2 := dist_triangle4 a (meshCentre r k) x w
        rw [dist_comm (meshCentre r k), dist_comm x w, dist_eq_norm x] at h2
        linarith [Metric.mem_ball.mp ha, Metric.mem_ball.mp hwb,
          norm_sub_meshCentre_lt hr hx]
      have h3 := norm_sub_norm_le a w
      have h4 := norm_sub_norm_le w a
      rw [norm_sub_rev] at h4
      exact ⟨by linarith [hwr.1], by linarith [hwr.2]⟩
    refine (abs_trialHeight_sub_stream_le hη hr hf hx hg).trans ?_
    rw [mul_assoc 2]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [Real.dist_eq, mul_assoc M]
    exact (hol a (hw ha) b (hw hb)).trans (mul_le_mul_of_nonneg_left (hab a ha b hb) hM)

/-- The two bounds of the cost density, proof of Proposition 3.3: everywhere by `r ^ (4β - γ - 2)`,
and on a mesh square with one factor `osc P` kept. -/
private theorem exists_cost_bound (hη : IsMollifier η) {γ β M : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hβ : β ∈ Ioo 0 γ) (hM : 0 ≤ M) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ f ∈ ringEvent, (∀ x ∈ wide, ∀ y ∈ wide, |f x - f y| ≤ M * ‖x - y‖ ^ β) →
        ∀ r : ℝ, 0 < r → r ≤ 1 / 27 → ∀ ν ∈ Icc (r ^ γ) ((3 * r) ^ γ),
          ∀ (k : Fin 2 → ℤ), ∀ x ∈ meshSquare r k,
            costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x ≤ C₁ * r ^ (4 * β - γ - 2) ∧
            costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x ≤
              C₂ * r ^ (3 * β - γ - 2) *
                osc (height f) (Metric.ball (meshCentre r k) (2 * r)) := by
  set D := slope η with hD
  have hD0 : 0 ≤ D := slope_nonneg η
  set A := D * (M * 2 ^ β * 4 ^ β) with hA
  set B := 2 * (M * 4 ^ β) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(3 + B ^ 2) * A ^ 2, (3 + B ^ 2) * A * D, by positivity, by positivity,
    fun f hf hol r hr hr27 ν hν k x hx => ?_⟩
  have hr1 : r ≤ 1 := hr27.trans (by norm_num)
  have hrγ : 0 < r ^ γ := Real.rpow_pos_of_pos hr γ
  have hν0 : 0 < ν := hrγ.trans_le hν.1
  set o := osc (height f) (Metric.ball (meshCentre r k) (2 * r)) with ho
  have ho0 : 0 ≤ o := Metric.diam_nonneg
  rw [TrialCost.proof η hη r hr ν hν0 f hf x]
  by_cases hg : ∇ (trialHeight η r f) x = 0
  · rw [hg, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨h1, h2⟩ := pointwise_holder hη hr hr27 hf hβ.1 hM hol hx hg
  set g := ‖∇ (trialHeight η r f) x‖ with hgdef
  set d := trialHeight η r f x - (f x - ringLevel f) with hd
  have hg0 : 0 ≤ g := norm_nonneg _
  have hgo : g ≤ r⁻¹ * D * o := norm_gradient_le_osc hη hr hf hx
  have hgA : g ≤ A * r ^ (β - 1) := by
    refine hgo.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_)
    rw [Real.rpow_sub_one hr.ne', hA]
    field_simp
  have h3 : ν ≤ 3 * r ^ γ := by
    refine hν.2.trans ?_
    rw [Real.mul_rpow (by norm_num) hr.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hγ.2.le)
      hrγ.le
  have h4 : r ^ γ ≤ r ^ (2 * β - γ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [hβ.2])
  have hcoef : ν + ν⁻¹ * d ^ 2 ≤ (3 + B ^ 2) * r ^ (2 * β - γ) := by
    have h5 : d ^ 2 ≤ (B * r ^ β) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h6 : ν⁻¹ ≤ (r ^ γ)⁻¹ := inv_anti₀ hrγ hν.1
    have h7 : (r ^ γ)⁻¹ * (B * r ^ β) ^ 2 = B ^ 2 * r ^ (2 * β - γ) := by
      rw [mul_pow, sq (r ^ β), ← Real.rpow_add hr, ← two_mul, Real.rpow_sub hr (2 * β)]
      ring
    have h8 := mul_le_mul h6 h5 (sq_nonneg _) (inv_nonneg.mpr hrγ.le)
    rw [h7] at h8
    linarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 3 by norm_num)]
  have hcoef0 : 0 ≤ ν + ν⁻¹ * d ^ 2 := by positivity
  constructor
  · refine (mul_le_mul hcoef (pow_le_pow_left₀ hg0 hgA 2) (sq_nonneg _) (by positivity)).trans_eq ?_
    have e : r ^ (4 * β - γ - 2) = r ^ (2 * β - γ) * (r ^ (β - 1)) ^ 2 := by
      rw [sq, ← Real.rpow_add hr, ← Real.rpow_add hr]
      ring_nf
    rw [e]
    ring
  · have h5 : g ^ 2 ≤ (A * r ^ (β - 1)) * (r⁻¹ * D * o) := by
      rw [sq]
      exact mul_le_mul hgA hgo hg0 (by positivity)
    refine (mul_le_mul hcoef h5 (sq_nonneg _) (by positivity)).trans_eq ?_
    have e : r ^ (3 * β - γ - 2) = r ^ (2 * β - γ) * r ^ (β - 1) * r⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr, ← Real.rpow_add hr]
      ring_nf
    rw [e]
    ring

/-- A mesh square of side `N r` is the union of `N²` mesh squares of side `r`. -/
private theorem exists_subsquares (hr : 0 < r) {N : ℕ} (hN : 0 < N) (j : Fin 2 → ℤ) :
    ∃ T : Finset (Fin 2 → ℤ), (∀ k ∈ T, meshSquare r k ⊆ meshSquare (N * r) j) ∧
      meshSquare (N * r) j ⊆ ⋃ k ∈ T, meshSquare r k := by
  refine ⟨Fintype.piFinset fun i => Finset.Ico (N * j i) (N * j i + N), fun k hk x hx => ?_,
    fun x hx => ?_⟩
  · rw [mem_meshSquare] at hx ⊢
    intro i
    have hki := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk i)
    have h1 : ((N : ℝ) * j i) ≤ k i := by exact_mod_cast hki.1
    have h2 : (k i : ℝ) + 1 ≤ N * j i + N := by exact_mod_cast Int.add_one_le_of_lt hki.2
    have h3 := mul_le_mul_of_nonneg_left h1 hr.le
    have h4 := mul_le_mul_of_nonneg_left h2 hr.le
    constructor <;> nlinarith [(hx i).1, (hx i).2]
  · rw [mem_meshSquare] at hx
    have key : ∀ i, ∃ m ∈ Finset.Ico (N * j i) (N * j i + N),
        r * m ≤ x i ∧ x i ≤ r * (m + 1) := by
      intro i
      have h1 : (N : ℝ) * j i ≤ x i / r := by
        rw [le_div_iff₀ hr]; nlinarith [(hx i).1]
      have h2 : x i / r ≤ N * j i + N := by
        rw [div_le_iff₀ hr]; nlinarith [(hx i).2]
      have h3 : (N : ℤ) * j i ≤ ⌊x i / r⌋ := by
        rw [Int.le_floor]; exact_mod_cast h1
      set m := min ⌊x i / r⌋ (N * j i + N - 1) with hm
      have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
      refine ⟨m, Finset.mem_Ico.mpr ⟨le_min h3 (by omega), by omega⟩, ?_, ?_⟩
      · rw [← le_div_iff₀' hr]
        exact (Int.cast_le.mpr (min_le_left _ _)).trans (Int.floor_le _)
      · rw [← div_le_iff₀' hr]
        rcases le_total ⌊x i / r⌋ (N * j i + N - 1) with h | h
        · rw [hm, min_eq_left h]
          exact (Int.lt_floor_add_one _).le
        · rw [hm, min_eq_right h]
          push_cast
          linarith
    choose k hk hkx using key
    exact mem_iUnion₂.mpr ⟨k, Fintype.mem_piFinset.mpr hk, mem_meshSquare.mpr hkx⟩

/-- The heights strictly between two values of `P` on the disk of radius `2r`. -/
private def between (f : C(Plane, ℝ)) (r : ℝ) (k : Fin 2 → ℤ) : Set ℝ :=
  {h | (∃ x ∈ Metric.ball (meshCentre r k) (2 * r), height f x < h) ∧
    ∃ y ∈ Metric.ball (meshCentre r k) (2 * r), h < height f y}

private theorem isOpen_between (f : C(Plane, ℝ)) (r : ℝ) (k : Fin 2 → ℤ) :
    IsOpen (between f r k) := by
  show IsOpen ({h | ∃ x ∈ Metric.ball (meshCentre r k) (2 * r), height f x < h} ∩
    {h | ∃ y ∈ Metric.ball (meshCentre r k) (2 * r), h < height f y})
  refine IsOpen.inter ?_ ?_
  · have : {h | ∃ x ∈ Metric.ball (meshCentre r k) (2 * r), height f x < h} =
        ⋃ x ∈ Metric.ball (meshCentre r k) (2 * r), Ioi (height f x) := by
      ext h; simp
    rw [this]
    exact isOpen_biUnion fun _ _ => isOpen_Ioi
  · have : {h | ∃ y ∈ Metric.ball (meshCentre r k) (2 * r), h < height f y} =
        ⋃ y ∈ Metric.ball (meshCentre r k) (2 * r), Iio (height f y) := by
      ext h; simp
    rw [this]
    exact isOpen_biUnion fun _ _ => isOpen_Iio

private theorem osc_le_volume_between (f : C(Plane, ℝ)) (hr : 0 < r) (k : Fin 2 → ℤ) :
    ENNReal.ofReal (osc (height f) (Metric.ball (meshCentre r k) (2 * r))) ≤
      volume (between f r k) := by
  set S := height f '' Metric.ball (meshCentre r k) (2 * r) with hS
  have hne : S.Nonempty := (Metric.nonempty_ball.mpr (by positivity)).image _
  have hSb : Bornology.IsBounded S := isBounded_image_height f _
  have hsub : Ioo (sInf S) (sSup S) ⊆ between f r k := by
    intro h hh
    obtain ⟨_, ⟨x, hx, rfl⟩, hxh⟩ := exists_lt_of_csInf_lt hne hh.1
    obtain ⟨_, ⟨y, hy, rfl⟩, hyh⟩ := exists_lt_of_lt_csSup hne hh.2
    exact ⟨⟨x, hx, hxh⟩, y, hy, hyh⟩
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Real.volume_Ioo, ← Real.diam_eq hSb]
  rfl

/-- A height between two values of `P` on the disk is a value of `f - m` at a point of the ring
in the disk. -/
private theorem exists_of_between {f : C(Plane, ℝ)} (hf : f ∈ ringEvent) {k : Fin 2 → ℤ}
    {h : ℝ} (hh : h ∈ between f r k) : ∃ w ∈ Metric.ball (meshCentre r k) (2 * r),
      w ∈ floodRing ∧ f w - ringLevel f = h := by
  obtain ⟨⟨a, ha, h1⟩, b, hb, h2⟩ := hh
  have hL := BarrierAsm.isLowHigh_sub hf
  have hh' : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    ⟨(height_mem f a).1.trans_lt h1, h2.trans_le (height_mem f b).2⟩
  obtain ⟨w, hwb, hw⟩ := FloodHeightCross.proof _ hL _ h (convex_ball _ _).isPreconnected
    ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
  have hh1 : h ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
  obtain ⟨-, -, hring, hval, -⟩ := (FloodShores.proof _ hL).2 h hh1
  exact ⟨w, hwb, hring hw, hval w hw⟩

/-- The sum of the oscillations over the mesh squares of side `r` in a square of side `l`, in terms
of the counts, proof of Proposition 3.3. -/
private theorem sum_osc_le {f : C(Plane, ℝ)} (hf : f ∈ ringEvent) (hr : 0 < r)
    (hr27 : r ≤ 1 / 27) {β M l : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (hol : ∀ x ∈ wide, ∀ y ∈ wide, |f x - f y| ≤ M * ‖x - y‖ ^ β) (hrl : r ≤ l)
    {j : Fin 2 → ℤ} {T : Finset (Fin 2 → ℤ)} (hT : ∀ k ∈ T, meshSquare r k ⊆ meshSquare l j) :
    ∑ k ∈ T, ENNReal.ofReal (osc (height f) (Metric.ball (meshCentre r k) (2 * r))) ≤
      ENNReal.ofReal (M * 6 ^ β * l ^ β) ^ (1 / 2 : ℝ) *
        (∫⁻ h : ℝ, (armCount f r (3 / 4) (meshSquare l j) h h : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  have hl : 0 < l := hr.trans_le hrl
  set m := ringLevel f with hm
  have hL := BarrierAsm.isLowHigh_sub hf
  set J : Set ℝ := ⋃ k ∈ T, between f r k with hJ
  have hJm : MeasurableSet J :=
    Finset.measurableSet_biUnion T fun k _ => (isOpen_between f r k).measurableSet
  set H : (Fin 2 → ℤ) → Set ℝ := fun k => {t | HasArms f r (3 / 4) k t t} with hH
  have hf' : Continuous fun y => f y - ringLevel f := by fun_prop
  have hHm : ∀ k, MeasurableSet (H k) := by
    intro k
    have h := ((FloodArms.proof _ hf' hL r k hr hr27).2.1).measurableSet
    have e : H k = (fun t => t - m) ⁻¹' {h | HasArms (fun y => f y - ringLevel f) r (3 / 4)
        k h h} := by
      ext t
      simp only [hH, mem_preimage, mem_ofPred_eq, BarrierAsm.hasArms_sub, hm, sub_add_cancel]
    rw [e]
    exact h.preimage (measurable_sub_const m)
  set count : ℝ → ℝ≥0∞ := fun t => ∑ k ∈ T, (H k).indicator (fun _ => 1) t with hcount
  have hcm : Measurable count :=
    Finset.measurable_sum T fun k _ => measurable_const.indicator (hHm k)
  have hcN : ∀ t, count t ≤ (armCount f r (3 / 4) (meshSquare l j) t t : ℝ≥0∞) := by
    intro t
    have e : count t = ((T.filter fun k => t ∈ H k).card : ℝ≥0∞) := by
      simp only [hcount, indicator_apply, Finset.sum_boole]
    rw [e, armCount]
    have h : ((T.filter fun k => t ∈ H k).card : ℕ∞) ≤
        {k : Fin 2 → ℤ | meshSquare r k ⊆ meshSquare l j ∧ HasArms f r (3 / 4) k t t}.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      refine Set.encard_le_encard fun k hk => ?_
      rw [Finset.coe_filter] at hk
      exact ⟨hT k hk.1, hk.2⟩
    exact_mod_cast ENat.toENNReal_le.mpr h
  have hpt : ∀ h, ∑ k ∈ T, (between f r k).indicator (fun _ => (1 : ℝ≥0∞)) h ≤
      J.indicator (fun _ => 1) h * count (h + m) := by
    intro h
    by_cases hh : h ∈ J
    · rw [indicator_of_mem hh, one_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      by_cases hkh : h ∈ between f r k
      · have harm : h + m ∈ H k := by
          have := (FloodArms.proof _ hf' hL r k hr hr27).1 h hkh.1 hkh.2
          rwa [BarrierAsm.hasArms_sub] at this
        rw [indicator_of_mem hkh, indicator_of_mem harm]
      · rw [indicator_of_notMem hkh]
        exact zero_le
    · rw [indicator_of_notMem hh, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun k hk => ?_)
      exact indicator_of_notMem (fun hc => hh (mem_iUnion₂.mpr ⟨k, hk, hc⟩)) _
  -- the heights in `J` lie in a short interval
  have hJv : volume J ≤ ENNReal.ofReal (M * 6 ^ β * l ^ β) := by
    refine (Real.volume_le_diam J).trans (Metric.ediam_le fun a ha b hb => ?_)
    obtain ⟨k, hk, ha⟩ := mem_iUnion₂.mp ha
    obtain ⟨k', hk', hb⟩ := mem_iUnion₂.mp hb
    obtain ⟨u, hu, hur, rfl⟩ := exists_of_between hf ha
    obtain ⟨v, hv, hvr, rfl⟩ := exists_of_between hf hb
    set c := meshCentre l j with hc
    have hcentre : ∀ k ∈ T, ‖meshCentre r k - c‖ < l := by
      intro k hk
      refine norm_sub_meshCentre_lt hl (hT k hk ?_)
      intro i
      rw [sub_self, abs_zero]
      positivity
    have hdist : ∀ w, ∀ k ∈ T, w ∈ Metric.ball (meshCentre r k) (2 * r) → ‖w - c‖ ≤ 3 * l := by
      intro w k hk hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have := norm_sub_le_norm_sub_add_norm_sub w (meshCentre r k) c
      linarith [hcentre k hk]
    have huv : ‖u - v‖ ≤ 6 * l := by
      have := norm_sub_le_norm_sub_add_norm_sub u c v
      rw [norm_sub_rev c v] at this
      linarith [hdist u k hk hu, hdist v k' hk' hv]
    rw [edist_dist, Real.dist_eq, sub_sub_sub_cancel_right]
    refine ENNReal.ofReal_le_ofReal ((hol u (ring_subset_wide hur) v
      (ring_subset_wide hvr)).trans ?_)
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hl.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) huv hβ.le) hM
  have hpq : Real.HolderConjugate 2 2 := by
    constructor <;> norm_num
  have hJi : Measurable (J.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hJm
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hJi.aemeasurable
    (hcm.comp (measurable_add_const m)).aemeasurable
  have e1 : ∫⁻ h, J.indicator (fun _ => (1 : ℝ≥0∞)) h ^ (2 : ℝ) = volume J := by
    have : ∀ h, J.indicator (fun _ => (1 : ℝ≥0∞)) h ^ (2 : ℝ) =
        J.indicator (fun _ => 1) h := fun h => by
      by_cases hh : h ∈ J <;> simp [hh]
    simp only [this]
    exact lintegral_indicator_one hJm
  have e2 : ∫⁻ h, (count ∘ fun t => t + m) h ^ (2 : ℝ) = ∫⁻ t, count t ^ 2 := by
    simp only [Function.comp_apply, ENNReal.rpow_two]
    exact lintegral_add_right_eq_self (fun t => count t ^ 2) m
  rw [e1, e2] at hCS
  calc ∑ k ∈ T, ENNReal.ofReal (osc (height f) (Metric.ball (meshCentre r k) (2 * r)))
      ≤ ∑ k ∈ T, ∫⁻ h, (between f r k).indicator (fun _ => (1 : ℝ≥0∞)) h := by
        refine Finset.sum_le_sum fun k _ => (osc_le_volume_between f hr k).trans_eq ?_
        exact (lintegral_indicator_one (isOpen_between f r k).measurableSet).symm
    _ = ∫⁻ h, ∑ k ∈ T, (between f r k).indicator (fun _ => (1 : ℝ≥0∞)) h :=
        (lintegral_finsetSum T fun k _ =>
          measurable_const.indicator (isOpen_between f r k).measurableSet).symm
    _ ≤ ∫⁻ h, J.indicator (fun _ => 1) h * count (h + m) := lintegral_mono hpt
    _ ≤ volume J ^ (1 / 2 : ℝ) * (∫⁻ t, count t ^ 2) ^ (1 / 2 : ℝ) := hCS
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.rpow_le_rpow hJv (by norm_num))
          (ENNReal.rpow_le_rpow (lintegral_mono fun t => ?_) (by norm_num))
        exact pow_le_pow_left₀ zero_le (hcN t) 2

end PlanarASD.Trial

namespace PlanarASD

open PlanarASD.Trial

/-- The local bounds of the explicit pair for one stream which is Hölder continuous near the ring,
proof of Proposition 3.3. -/
theorem TrialLocal.proof : TrialLocal.Stmt := by
  intro η hη γ hγ β hβ M hM
  obtain ⟨C₁, C₂, hC₁, hC₂, hcost⟩ := exists_cost_bound hη hγ hβ hM
  set C₃ := Real.sqrt (M * 6 ^ β) with hC₃
  have hC₃0 : 0 ≤ C₃ := Real.sqrt_nonneg _
  set C := M * 2 ^ β + C₁ + C₂ * C₃ + 1 with hC
  have hC0 : 0 < C := by positivity
  have hK : M * 2 ^ β ≤ C := by
    have : 0 ≤ C₁ + C₂ * C₃ := by positivity
    linarith
  have h1C : C₁ ≤ C := by
    have : 0 ≤ M * 2 ^ β + C₂ * C₃ := by positivity
    linarith
  have h2C : C₂ * C₃ ≤ C := by
    have : 0 ≤ M * 2 ^ β + C₁ := by positivity
    linarith
  refine ⟨C, hC0, fun f hf hol r hr hr27 => ?_⟩
  have hr0 : 0 < r := by
    obtain ⟨n, rfl⟩ := hr
    positivity
  have hP : ∀ x y, |height f x - height f y| ≤ C * ‖x - y‖ ^ β := fun x y =>
    (abs_height_sub_le_holder hf hβ.1 hM hol x y).trans
      (mul_le_mul_of_nonneg_right hK (by positivity))
  refine ⟨abs_trialV_sub_le hη hf hP, fun ν hν => ⟨fun x => ?_, fun l hl hrl hl1 j => ?_⟩⟩
  · obtain ⟨k, hk⟩ := exists_mem_meshSquare hr0 x
    exact (hcost f hf hol r hr0 hr27 ν hν k x hk).1.trans
      (mul_le_mul_of_nonneg_right h1C (Real.rpow_nonneg hr0.le _))
  -- the square of side `l` is divided into squares of side `r`
  obtain ⟨N, hN, hlN⟩ : ∃ N : ℕ, 0 < N ∧ l = N * r := by
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    have hab : b ≤ a := by
      rw [ha, hb] at hrl
      exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp hrl
    refine ⟨3 ^ (a - b).toNat, by positivity, ?_⟩
    rw [ha, hb, Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), Nat.cast_ofNat,
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
  have hl0 : 0 < l := hr0.trans_le hrl
  obtain ⟨T, hT1, hT2⟩ := exists_subsquares hr0 hN j
  rw [← hlN] at hT1 hT2
  set c := C₂ * r ^ (3 * β - γ) with hc
  have hc0 : 0 ≤ c := mul_nonneg hC₂ (Real.rpow_nonneg hr0.le _)
  -- one square of side `r`
  have hone : ∀ k ∈ T, ∫⁻ x in meshSquare r k, ENNReal.ofReal
      (costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x) ≤
      ENNReal.ofReal c *
        ENNReal.ofReal (osc (height f) (Metric.ball (meshCentre r k) (2 * r))) := by
    intro k _
    set o := osc (height f) (Metric.ball (meshCentre r k) (2 * r)) with ho
    have ho0 : 0 ≤ o := Metric.diam_nonneg
    have hm : MeasurableSet (meshSquare r k) := by
      have : meshSquare r k = ⋂ i, {x : Plane | |x i - meshCentre r k i| ≤ r / 2} := by
        ext x; simp [meshSquare, closedSquare]
      rw [this]
      exact (isClosed_iInter fun i => isClosed_le
        (((PiLp.continuous_apply 2 _ i).sub continuous_const).abs) continuous_const).measurableSet
    refine (setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal
      (hcost f hf hol r hr0 hr27 ν hν k x hx).2).trans_eq ?_
    rw [setLIntegral_const, BarrierAsm.volume_closedSquare _ hr0.le |>.trans rfl |> fun h =>
      (show volume (meshSquare r k) = ENNReal.ofReal (r ^ 2) from h),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0]
    congr 1
    have e : r ^ (3 * β - γ - 2) * r ^ 2 = r ^ (3 * β - γ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
      norm_num
    rw [hc, ← e]
    ring
  have hsum := sum_osc_le hf hr0 hr27 hβ.1 hM hol hrl hT1
  set I := (∫⁻ h : ℝ, (armCount f r (3 / 4) (meshSquare l j) h h : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ)
  calc ∫⁻ x in meshSquare l j, ENNReal.ofReal
        (costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x)
      ≤ ∑ k ∈ T, ∫⁻ x in meshSquare r k, ENNReal.ofReal
          (costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x) := by
        refine (lintegral_mono_set hT2).trans ?_
        rw [← Finset.set_biUnion_coe, biUnion_eq_iUnion]
        refine (lintegral_iUnion_le _ _).trans_eq ?_
        rw [tsum_fintype]
        exact Finset.sum_coe_sort T fun k => ∫⁻ x in meshSquare r k,
          ENNReal.ofReal (costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x)
    _ ≤ ∑ k ∈ T, ENNReal.ofReal c *
          ENNReal.ofReal (osc (height f) (Metric.ball (meshCentre r k) (2 * r))) :=
        Finset.sum_le_sum hone
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (M * 6 ^ β * l ^ β) ^ (1 / 2 : ℝ) * I) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right hsum _
    _ ≤ ENNReal.ofReal (C * r ^ (3 * β - γ) * l ^ (β / 2)) * I := by
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        have e : ENNReal.ofReal (M * 6 ^ β * l ^ β) ^ (1 / 2 : ℝ) =
            ENNReal.ofReal (C₃ * l ^ (β / 2)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow, ← hC₃,
            ← Real.rpow_mul hl0.le, show β * (1 / 2) = β / 2 by ring]
        rw [e, ← ENNReal.ofReal_mul hc0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := mul_le_mul_of_nonneg_right h2C
          (mul_nonneg (Real.rpow_nonneg hr0.le (3 * β - γ)) (Real.rpow_nonneg hl0.le (β / 2)))
        rw [hc]
        linarith

end PlanarASD
