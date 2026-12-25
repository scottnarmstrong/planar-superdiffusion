module

public import PlanarASD.Proofs.Barrier.AssemblyTrial
public import PlanarASD.Statements.Section3.Barrier
public import PlanarASD.Statements.Section3.Counts
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! The cost of a mesh square, (8.6), and the expected cost (3.8), proof of Proposition 3.3, from
the bounds of `Statements/Barrier` and Proposition 3.2(i). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD

namespace BarrierAsm

/-- On the ring event `f - m` satisfies (8.1), §8.2. -/
theorem isLowHigh_sub {f : C(Plane, ℝ)} (hf : f ∈ ringEvent) :
    IsLowHigh fun y => f y - ringLevel f := by
  have hne : ∀ ρ : ℝ, 0 ≤ ρ → (f '' Metric.sphere (0 : Plane) ρ).Nonempty := fun ρ hρ =>
    (NormedSpace.sphere_nonempty.2 hρ).image _
  have hc : ∀ ρ : ℝ, IsCompact (f '' Metric.sphere (0 : Plane) ρ) := fun ρ =>
    (isCompact_sphere _ _).image f.continuous
  have key : sSup (f '' Metric.sphere 0 (3 / 4)) + 2 ≤ sInf (f '' Metric.sphere 0 (5 / 4)) := by
    refine le_csInf (hne _ (by norm_num)) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← le_sub_iff_add_le]
    refine csSup_le (hne _ (by norm_num)) ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [hf x y (by simpa using hx) (by simpa using hy)]
  refine ⟨by fun_prop, fun x hx => ?_, fun x hx => ?_⟩
  · have := le_csSup (hc _).bddAbove (mem_image_of_mem f (show x ∈ Metric.sphere 0 (3 / 4) by
      simpa using hx))
    simp only [ringLevel]; linarith
  · have := csInf_le (hc _).bddBelow (mem_image_of_mem f (show x ∈ Metric.sphere 0 (5 / 4) by
      simpa using hx))
    simp only [ringLevel]; linarith

theorem hasArms_sub (f : Plane → ℝ) (r ρ m a b : ℝ) (k : Fin 2 → ℤ) :
    HasArms (fun y => f y - m) r ρ k a b ↔ HasArms f r ρ k (a + m) (b + m) := by
  simp only [HasArms, lt_sub_iff_add_lt, sub_lt_iff_lt_add]

theorem norm_sub_le_side {z x : Plane} {l : ℝ} (hl : 0 ≤ l) (hx : x ∈ closedSquare z l) :
    ‖x - z‖ ≤ l := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_two]
  have h0 := hx 0
  have h1 := hx 1
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  exact ⟨hl, by nlinarith [abs_nonneg (x 0 - z 0), abs_nonneg (x 1 - z 1)]⟩

theorem volume_closedSquare (z : Plane) {l : ℝ} (hl : 0 ≤ l) :
    volume (closedSquare z l) = ENNReal.ofReal (l ^ 2) := by
  have h : closedSquare z l = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
      (univ.pi fun i => Icc (z i - l / 2) (z i + l / 2)) := by
    ext x
    simp only [closedSquare, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [h, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    Set.pi_univ_Icc, Real.volume_Icc_pi]
  simp only [Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

theorem lintegral_biUnion_finset_le' {ι : Type*} (T : Finset ι) (S : ι → Set Plane)
    (g : Plane → ℝ≥0∞) : ∫⁻ x in ⋃ k ∈ T, S k, g x ≤ ∑ k ∈ T, ∫⁻ x in S k, g x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert k T hk ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
    exact (lintegral_union_le g _ _).trans (by gcongr)

/-- Every point lies in a mesh square, and the index is the integer part. -/
theorem mem_meshSquare_floor {r : ℝ} (hr : 0 < r) (x : Plane) :
    x ∈ meshSquare r fun i => ⌊x i / r⌋ := by
  rw [mem_meshSquare]
  intro i
  have h1 := Int.floor_le (x i / r)
  have h2 := (Int.lt_floor_add_one (x i / r)).le
  rw [le_div_iff₀ hr] at h1
  rw [div_le_iff₀ hr] at h2
  exact ⟨by linarith, by linarith⟩

/-- The oscillation of a function that is constant on the set. -/
theorem osc_eq_zero {f : Plane → ℝ} {E : Set Plane} (h : ∀ x ∈ E, ∀ y ∈ E, f x = f y) :
    osc f E = 0 := by
  refine Metric.diam_subsingleton ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact h x hx y hy

/-- The oscillation of `P` on a disk is at most that of the stream. -/
theorem osc_height_le (hO : FloodHeightOsc.Stmt) {f : C(Plane, ℝ)} (hf : f ∈ ringEvent)
    (z : Plane) (s : ℝ) : osc (floodHeight fun y => f y - ringLevel f) (Metric.ball z s) ≤
      osc f (Metric.ball z s) := by
  by_cases h : ∃ x ∈ Metric.ball z s, ∃ y ∈ Metric.ball z s,
      floodHeight (fun y => f y - ringLevel f) x ≠ floodHeight (fun y => f y - ringLevel f) y
  · refine ((hO _ (isLowHigh_sub hf)).2 _ (convex_ball z s).isPreconnected h).trans ?_
    refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq]
    exact Metric.dist_le_diam_of_mem (((isCompact_closedBall z s).image
      f.continuous).isBounded.subset (image_mono Metric.ball_subset_closedBall))
      (mem_image_of_mem f hx.1) (mem_image_of_mem f hy.1)
  · push Not at h
    rw [osc_eq_zero h]
    exact Metric.diam_nonneg

/-- The cost density vanishes far from the ring, proof of Proposition 3.3. -/
theorem cost_eq_zero (hP : TrialPointwise.Stmt) (hV : FloodHeightValues.Stmt) {η : Plane → ℝ}
    (hη : IsMollifier η) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 27) {f : C(Plane, ℝ)}
    (hf : f ∈ ringEvent) {ν : ℝ} (hν : 0 < ν) {x : Plane} (hx : 2 ≤ ‖x‖) :
    costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x = 0 := by
  obtain ⟨C, hC, h⟩ := hP η hη
  let k : Fin 2 → ℤ := fun i => ⌊x i / r⌋
  have hk : x ∈ meshSquare r k := mem_meshSquare_floor hr x
  have hd := norm_sub_le_side hr.le hk
  have h1 := (h r hr hr1 f hf k x hk).1
  have hval : ∀ y ∈ Metric.ball (meshCentre r k) (2 * r),
      floodHeight (fun y => f y - ringLevel f) y = 1 / 2 := fun y hy => by
    refine (hV _ (isLowHigh_sub hf)).2.2.1 y ?_
    rw [mem_ball_iff_norm] at hy
    have : ‖x‖ ≤ ‖x - meshCentre r k‖ + ‖y - meshCentre r k‖ + ‖y‖ := by
      calc ‖x‖ = ‖(x - meshCentre r k) - (y - meshCentre r k) + y‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    linarith
  rw [osc_eq_zero fun y hy y' hy' => (hval y hy).trans (hval y' hy').symm, mul_zero] at h1
  rw [TrialCost.proof η hη r hr ν hν f hf, le_antisymm h1 (norm_nonneg _)]
  simp

theorem band_bounds {γ r ν : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hν : ν ∈ Icc (r ^ γ) ((3 * r) ^ γ)) : 0 < ν ∧ ν ≤ 3 * r ^ γ ∧ ν⁻¹ ≤ r ^ (-γ) := by
  have h0 : 0 < r ^ γ := by positivity
  refine ⟨h0.trans_le hν.1, hν.2.trans ?_, ?_⟩
  · rw [Real.mul_rpow (by norm_num) hr.le]
    gcongr
    calc (3 : ℝ) ^ γ ≤ 3 ^ (1 : ℝ) := by gcongr; exacts [by norm_num, hγ.2.le]
      _ = 3 := Real.rpow_one 3
  · rw [Real.rpow_neg hr.le]
    exact inv_anti₀ h0 hν.1

end BarrierAsm

open BarrierAsm

/-- Step `u.costQ`, (8.6): the cost of the explicit pair on one mesh square. -/
theorem TrialMeshCost.proof_of (hP : TrialPointwise.Stmt) (hO : FloodHeightOsc.Stmt)
    (hA : FloodArms.Stmt) : TrialMeshCost.Stmt := by
  intro η hη
  obtain ⟨C, hC, h⟩ := hP η hη
  refine ⟨7 * C ^ 2, by positivity, fun γ hγ r hr hr1 ν hν f hf k => ?_⟩
  obtain ⟨hν0, hν1, hν2⟩ := band_bounds hγ hr hν
  set B := Metric.ball (meshCentre r k) (2 * r)
  set oP := osc (floodHeight fun y => f y - ringLevel f) B
  set W := roughness γ f r k
  have hoP : 0 ≤ oP := Metric.diam_nonneg
  have hof : osc f B ≤ r ^ γ * W := by
    have h1 : osc f B ≤ osc f (Metric.closedBall (meshCentre r k) (2 * r)) :=
      Metric.diam_mono (image_mono Metric.ball_subset_closedBall)
        ((isCompact_closedBall _ _).image f.continuous).isBounded
    have e : r ^ γ * r ^ (-γ) = 1 := by rw [← Real.rpow_add hr]; simp
    calc _ ≤ _ := h1
      _ = r ^ γ * r ^ (-γ) * osc f (Metric.closedBall (meshCentre r k) (2 * r)) := by
        rw [e, one_mul]
      _ ≤ r ^ γ + r ^ γ * r ^ (-γ) * osc f (Metric.closedBall (meshCentre r k) (2 * r)) :=
        le_add_of_nonneg_left (by positivity)
      _ = _ := by simp only [W, roughness]; ring
  have hW : 1 ≤ W := le_add_of_nonneg_right (mul_nonneg (by positivity) Metric.diam_nonneg)
  have hoo : oP ≤ r ^ γ * W := (osc_height_le hO hf _ _).trans hof
  have hpt : ∀ x ∈ meshSquare r k, costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x ≤
      7 * C ^ 2 * r ^ (2 * γ) * W ^ 3 * (r ^ 2)⁻¹ * oP := by
    intro x hx
    obtain ⟨h1, h2⟩ := h r hr hr1 f hf k x hx
    rw [TrialCost.proof η hη r hr ν hν0 f hf]
    by_cases h0 : ∇ (trialHeight η r f) x = 0
    · rw [h0, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    have h3 : (trialHeight η r f x - (f x - ringLevel f)) ^ 2 ≤ (2 * (r ^ γ * W)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((h2 h0).trans (by linarith)) 2
    have h4 : ‖∇ (trialHeight η r f) x‖ ^ 2 ≤ C ^ 2 * (r ^ 2)⁻¹ * (r ^ γ * W * oP) := by
      calc _ ≤ (C * r⁻¹ * oP) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C ^ 2 * (r ^ 2)⁻¹ * (oP * oP) := by ring
        _ ≤ _ := by gcongr
    have e : r ^ (-γ) * (r ^ γ) ^ 2 = r ^ γ := by
      rw [sq, ← mul_assoc, ← Real.rpow_add hr]; simp
    have h5 : ν + ν⁻¹ * (trialHeight η r f x - (f x - ringLevel f)) ^ 2 ≤ 7 * r ^ γ * W ^ 2 := by
      calc _ ≤ 3 * r ^ γ + r ^ (-γ) * (2 * (r ^ γ * W)) ^ 2 := by gcongr
        _ = 3 * r ^ γ + 4 * (r ^ (-γ) * (r ^ γ) ^ 2) * W ^ 2 := by ring
        _ = 3 * r ^ γ * 1 + 4 * r ^ γ * W ^ 2 := by rw [e, mul_one]
        _ ≤ 3 * r ^ γ * W ^ 2 + 4 * r ^ γ * W ^ 2 := by gcongr; exact one_le_pow₀ hW
        _ = _ := by ring
    have e2 : r ^ (2 * γ) = r ^ γ * r ^ γ := by rw [← Real.rpow_add hr]; congr 1; ring
    calc _ ≤ 7 * r ^ γ * W ^ 2 * (C ^ 2 * (r ^ 2)⁻¹ * (r ^ γ * W * oP)) := by gcongr
      _ = _ := by rw [e2]; ring
  obtain ⟨-, -, h3⟩ := hA _ (by fun_prop) (isLowHigh_sub hf) r k hr hr1
  have hshift : volume {t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) |
      HasArms (fun y => f y - ringLevel f) r (3 / 4) k t t} ≤
      volume {t : ℝ | HasArms f r (3 / 4) k t t} := by
    calc _ ≤ volume ((fun t => t + ringLevel f) ⁻¹' {t : ℝ | HasArms f r (3 / 4) k t t}) :=
          measure_mono fun t ht => (hasArms_sub _ _ _ _ _ _ _).1 ht.2
      _ = _ := measure_preimage_add_right _ _ _
  calc _ ≤ ∫⁻ _ in meshSquare r k,
        ENNReal.ofReal (7 * C ^ 2 * r ^ (2 * γ) * W ^ 3 * (r ^ 2)⁻¹ * oP) := by
        refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (hpt x hx)
    _ = ENNReal.ofReal (7 * C ^ 2 * r ^ (2 * γ) * W ^ 3) * ENNReal.ofReal oP := by
        rw [setLIntegral_const, meshSquare, volume_closedSquare _ hr.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
    _ ≤ _ := mul_le_mul_right (h3.trans hshift) _

namespace BarrierAsm

/-- The indices of the mesh squares in `[-2,2]²`, for `r = 3^{-n}`. -/
def innerIndices (n : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (-(2 * 3 ^ n)) (2 * 3 ^ n)

theorem card_innerIndices (n : ℕ) : (innerIndices n).card = 16 * 9 ^ n := by
  rw [innerIndices, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Ico]
  have : ((2 * 3 ^ n : ℤ) - -(2 * 3 ^ n)).toNat = 4 * 3 ^ n := by
    rw [show (2 * 3 ^ n : ℤ) - -(2 * 3 ^ n) = ((4 * 3 ^ n : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  rw [this, show 9 = 3 ^ 2 by norm_num, ← pow_mul]; ring

theorem exists_innerIndex {n : ℕ} {r : ℝ} (hr : r = ((3 : ℝ) ^ n)⁻¹) {x : Plane}
    (hx : ‖x‖ < 2) : ∃ k ∈ innerIndices n, x ∈ meshSquare r k := by
  have hr0 : 0 < r := by rw [hr]; positivity
  refine ⟨fun i => ⌊x i / r⌋, ?_, mem_meshSquare_floor hr0 x⟩
  rw [innerIndices, Fintype.mem_piFinset]
  intro i
  have h := abs_lt.1 ((PiLp.norm_apply_le x i).trans_lt hx)
  have e : x i / r = x i * 3 ^ n := by rw [hr, div_inv_eq_mul]
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  rw [Finset.mem_Ico, Int.le_floor, Int.floor_lt, e]
  push_cast
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

theorem exists_nat_of_triadic {r : ℝ} (hr : IsTriadic r) (h : r ≤ 1) :
    ∃ n : ℕ, r = ((3 : ℝ) ^ n)⁻¹ := by
  obtain ⟨m, rfl⟩ := hr
  have hm : m ≤ 0 := by
    by_contra hc
    exact absurd (one_lt_zpow₀ (by norm_num : (1 : ℝ) < 3) (not_le.1 hc)) (not_lt.2 h)
  refine ⟨m.natAbs, ?_⟩
  rw [← zpow_natCast, ← zpow_neg]
  congr 1; omega

/-- The set of heights with arms is open. -/
theorem isOpen_heights (r ρ : ℝ) (k : Fin 2 → ℤ) :
    IsOpen {p : C(Plane, ℝ) × ℝ | HasArms p.1 r ρ k p.2 p.2} :=
  (isOpen_hasArms r ρ k).preimage
    (show Continuous fun p : C(Plane, ℝ) × ℝ => (p.1, p.2, p.2) by fun_prop)

end BarrierAsm

/-- **Proposition 3.3(i), the expected cost**. -/
theorem BarrierCost.proof_of (hP : TrialPointwise.Stmt) (hO : FloodHeightOsc.Stmt)
    (hV : FloodHeightValues.Stmt) (hA : FloodArms.Stmt) (hN : CountOne.Stmt) :
    BarrierCost.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα η hη
  obtain ⟨C, hC, hQ⟩ := TrialMeshCost.proof_of hP hO hA η hη
  obtain ⟨C₃, hC₃, h3⟩ := hN φ μ hφ hμ γ hγ α hα (3 / 4) ⟨by norm_num, by norm_num⟩ 3
  refine ⟨16 * C * C₃, by positivity, fun Ω _ P _ ψ hψ r hr hr1 ν hν => ?_⟩
  have hψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  obtain ⟨n, hn⟩ := exists_nat_of_triadic hr (hr1.trans (by norm_num))
  have hr0 : 0 < r := by rw [hn]; positivity
  let H : (Fin 2 → ℤ) → C(Plane, ℝ) → ℝ≥0∞ := fun k f =>
    ∫⁻ h : ℝ, {h : ℝ | HasArms f r (3 / 4) k h h}.indicator
      (fun _ => ENNReal.ofReal (roughness γ f r k ^ 3)) h
  have hmeas : ∀ (k : Fin 2 → ℤ) (f : C(Plane, ℝ)),
      MeasurableSet {h : ℝ | HasArms f r (3 / 4) k h h} := fun k f =>
    ((isOpen_heights r (3 / 4) k).preimage (Continuous.prodMk_right f)).measurableSet
  have hH : ∀ k f, H k f = ENNReal.ofReal (roughness γ f r k ^ 3) *
      volume {h : ℝ | HasArms f r (3 / 4) k h h} := fun k f =>
    lintegral_indicator_const (hmeas k f) _
  have hHm : ∀ k, Measurable (H k) := fun k => by
    rw [funext (hH k)]
    refine Measurable.mul ?_ (measurable_measure_prodMk_left (isOpen_heights r _ k).measurableSet)
    refine Measurable.ennreal_ofReal (Measurable.pow_const ?_ 3)
    exact ((continuous_osc (isCompact_closedBall _ _)).measurable.const_mul _).const_add _
  have hW : ∀ k (f : C(Plane, ℝ)), 0 ≤ roughness γ f r k := fun k f =>
    add_nonneg zero_le_one (mul_nonneg (by positivity) Metric.diam_nonneg)
  refine ⟨fun f => ∑ k ∈ innerIndices n, ENNReal.ofReal (C * r ^ (2 * γ)) * H k f,
    Finset.measurable_sum _ fun k _ => (hHm k).const_mul _, fun f hf => ?_, ?_⟩
  · have hz : ∀ x ∉ ⋃ k ∈ innerIndices n, meshSquare r k,
        ENNReal.ofReal (costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x) = 0 := fun x hx => by
      rw [cost_eq_zero hP hV hη hr0 hr1 hf ((by positivity : 0 < r ^ γ).trans_le hν.1),
        ENNReal.ofReal_zero]
      by_contra hlt
      obtain ⟨k, hk, hxk⟩ := exists_innerIndex hn (not_le.1 hlt)
      exact hx (mem_iUnion₂.2 ⟨k, hk, hxk⟩)
    rw [← setLIntegral_eq_of_support_subset (s := ⋃ k ∈ innerIndices n, meshSquare r k)
      (Function.support_subset_iff'.2 hz)]
    refine (lintegral_biUnion_finset_le' _ _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (hQ γ hγ r hr0 hr1 ν ⟨hν.1, hν.2.le⟩ f hf k).trans (le_of_eq ?_)
    rw [hH, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  · have hHψ : ∀ k, Measurable fun ω => H k (ψ ω) := fun k => (hHm k).comp hψm
    calc _ ≤ ∫⁻ ω, ∑ k ∈ innerIndices n, ENNReal.ofReal (C * r ^ (2 * γ)) * H k (ψ ω) ∂P :=
          setLIntegral_le_lintegral _ _
      _ = ∑ k ∈ innerIndices n, ENNReal.ofReal (C * r ^ (2 * γ)) * ∫⁻ ω, H k (ψ ω) ∂P := by
          rw [lintegral_finsetSum _ fun k _ => (hHψ k).const_mul _]
          exact Finset.sum_congr rfl fun k _ => lintegral_const_mul _ (hHψ k)
      _ ≤ ∑ _k ∈ innerIndices n, ENNReal.ofReal (C * r ^ (2 * γ)) *
            ENNReal.ofReal (C₃ * r ^ (γ + α)) := by
          gcongr with k
          exact h3 Ω P ψ hψ r hr (hr1.trans (by norm_num)) k
      _ = ENNReal.ofReal (16 * C * C₃ * r ^ excess γ α) := by
          rw [Finset.sum_const, card_innerIndices, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e1 : (9 : ℝ) ^ n = r ^ (-2 : ℝ) := by
            rw [hn, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, inv_pow, inv_inv, ← pow_mul, mul_comm, pow_mul]
            norm_num
          have e2 : r ^ excess γ α = r ^ (-2 : ℝ) * (r ^ (2 * γ) * r ^ (γ + α)) := by
            rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; unfold excess; ring
          push_cast
          rw [e1, e2]; ring

end PlanarASD
