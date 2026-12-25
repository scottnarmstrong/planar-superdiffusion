module

public import PlanarASD.Statements.Background.Gauss.Shift
public import PlanarASD.Statements.Crossings.Depth
public import PlanarASD.Statements.Field.Stream
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PlanarASD.Proofs.Crossings.Depth.Bumps
import PlanarASD.Proofs.Crossings.Depth.Count
import PlanarASD.Proofs.Crossings.Depth.Lattice
import PlanarASD.Proofs.Crossings.Depth.Measurable
import PlanarASD.Proofs.Topology.ShortPaths

/-! # The probability of being shallow between two points

Proof of `ShallowProbability.Stmt`, proof of Proposition 6.2, from the independent coordinates of
Lemma 4.4(iii) and the norms. With `η = θ^(1/16)` the coordinates have the variance `(c η²)²`, the
cube is `{|t_i| ≤ η⁻¹}` in units of the standard deviation, and the bound is a power of `η`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

namespace Depth

/-- The centre lines of the `2n` strips of width `w` that begin at `c₀`. -/
private noncomputable def line (c₀ w : ℝ) (i : ℕ) : ℝ := c₀ + (i + 1 / 2) * w

private theorem isShallow_add {X : Type*} [TopologicalSpace X] {V : Set X} {u v : X} {θ : ℝ}
    {f : X → ℝ} (c : ℝ) (h : IsShallow V u v θ fun x => f x + c) : IsShallow V u v θ f := by
  obtain ⟨b, h1, h2⟩ := h
  have hs : {y | b < f y + c} = {y | b - c < f y} := by
    ext y
    exact sub_lt_iff_lt_add.symm
  rw [hs] at h1 h2
  exact ⟨b - c, h1, fun x hx => by linarith [h2 x hx]⟩

/-- The number of shallow points of a translate of the lattice in the cube, proof of
Proposition 6.2. -/
private theorem lattice_count {B : Set Plane} (hB : IsRegion B) {χ : ℝ → ℝ} (hχc : Continuous χ)
    (hχ01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχ0 : χ 0 = 1) (hχs : ∀ t, χ t ≠ 0 → |t| < 1 / 2)
    (k : Fin 2) (u v : B) {n : ℕ} {η w c₀ θ s h Λ : ℝ} (hw : 0 < w) (hwη : 2 * n * w = η)
    (hc₀ : c₀ = (u.1 k + v.1 k) / 2 - η / 2) (hη : 0 < η) (huv : 3 * η ≤ v.1 k - u.1 k)
    (hθ : 0 < θ) (hh : 0 < h) (hsh : s * h = 2 * θ) {g : B → ℝ} (hg : Continuous g)
    (a : Fin (2 * n) → ℝ) :
    {j : Fin (2 * n) → ℤ | IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1 η) u v θ
        (fun x => g x + ∑ i, s * (a i + h * j i) * χ (w⁻¹ * (x.1 k - line c₀ w i))) ∧
      ∀ i, |a i + h * j i| ≤ Λ}.encard ≤ (2 * (⌊2 * Λ / h⌋₊ + 1) ^ n : ℕ) := by
  classical
  have hs : 0 < s := by
    by_contra! h0
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hh.le]
  let I : Fin (2 * n) → Finset ℤ := fun i => Finset.Icc ⌈(-Λ - a i) / h⌉ ⌊(Λ - a i) / h⌋
  let L : Fin (2 * n) → Finset ℝ := fun i => (I i).image fun j : ℤ => s * (a i + h * j)
  have hle : ∀ i : Fin (2 * n), ((i : ℕ) + 1 : ℝ) * w ≤ η := fun i => by
    rw [← hwη]
    refine mul_le_mul_of_nonneg_right ?_ hw.le
    exact_mod_cast i.2
  have hi0 : ∀ i : Fin (2 * n), 0 ≤ (i : ℕ) * w := fun i => by positivity
  have hcount := ShallowCount.proof B hB k n (⌊2 * Λ / h⌋₊ + 1)
    (fun i => c₀ + (i : ℕ) * w) (fun i => line c₀ w i) (fun i => c₀ + ((i : ℕ) + 1) * w) u v
    (fun i x => χ (w⁻¹ * (x.1 k - line c₀ w i))) g θ L
    (fun i => by simp only [line]; constructor <;> linarith)
    (fun i j hij => by
      have : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hij
      linarith [mul_le_mul_of_nonneg_right this hw.le])
    (fun i => ⟨by linarith [hi0 i], by linarith [hle i]⟩)
    (fun i => ⟨by fun_prop, fun x => hχ01 _, fun x hx => ?_, fun x hx => by
      rw [hx, sub_self, mul_zero, hχ0]⟩) hθ hg (fun i => ⟨?_, ?_⟩)
  · refine le_trans ?_ hcount
    have hinj : InjOn (fun (j : Fin (2 * n) → ℤ) i => s * (a i + h * j i)) univ := by
      intro j _ j' _ hjj
      funext i
      have h1 := congrFun hjj i
      have h2 := mul_left_cancel₀ hh.ne' (add_left_cancel (mul_left_cancel₀ hs.ne' h1))
      exact_mod_cast h2
    rw [← (hinj.mono (subset_univ _)).encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨j, ⟨⟨b, hb1, hb2⟩, hjΛ⟩, rfl⟩
    refine ⟨fun i => Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨?_, ?_⟩), b, hb1, ?_⟩
    · rw [Int.ceil_le, div_le_iff₀ hh]
      linarith [(abs_le.1 (hjΛ i)).1]
    · rw [Int.le_floor, le_div_iff₀ hh]
      linarith [(abs_le.1 (hjΛ i)).2]
    · rintro x ⟨hx, i, hxi⟩
      refine hb2 x ⟨hx, ?_⟩
      change |x.1 k - (u.1 k + v.1 k) / 2| < η / 2
      have h1 := hxi.1
      have h2 := hxi.2
      simp only at h1 h2
      exact abs_lt.2 ⟨by linarith [hi0 i], by linarith [hle i]⟩
  · have h1 := hχs _ hx
    rw [abs_mul, abs_of_pos (inv_pos.2 hw), inv_mul_lt_iff₀ hw] at h1
    have h2 := abs_lt.1 h1
    simp only [line] at h2
    constructor <;> linarith [h2.1, h2.2]
  · refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc, Int.toNat_le]
    have h1 := Int.floor_le ((Λ - a i) / h)
    have h2 := Int.le_ceil ((-Λ - a i) / h)
    have h3 := Nat.lt_floor_add_one (2 * Λ / h)
    have h4 : (Λ - a i) / h - (-Λ - a i) / h = 2 * Λ / h := by ring
    have h5 : (⌊(Λ - a i) / h⌋ - ⌈(-Λ - a i) / h⌉ : ℝ) < ⌊2 * Λ / h⌋₊ + 1 := by linarith
    have h6 : ⌊(Λ - a i) / h⌋ - ⌈(-Λ - a i) / h⌉ < (⌊2 * Λ / h⌋₊ : ℤ) + 1 := by exact_mod_cast h5
    push_cast
    linarith
  · intro x hx y hy hxy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have hjj : j ≠ j' := fun e => hxy (by rw [e])
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hjj)
    have h2 : s * (a i + h * j) - s * (a i + h * j') = 2 * θ * (j - j') := by
      rw [← hsh]
      ring
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * θ)]
    exact le_mul_of_one_le_right (by positivity) h1

/-- The numbers of the proof of Proposition 6.2, as powers of `η = θ^(1/16)`. -/
private theorem numbers {n : ℕ} {K η : ℝ} (hK : 0 < K) (hη : 0 < η) (hη1 : η ≤ 1) :
    (K * η ^ 14) ^ (2 * n) * (2 * (⌊2 * η⁻¹ / (K * η ^ 14)⌋₊ + 1) ^ n : ℕ) +
      2 * (2 * n : ℕ) * Real.exp (-η⁻¹ ^ 2 / 2) ≤
    (2 * (2 * K + K ^ 2) ^ n + 4 * n * ((4 * n).factorial * 2 ^ (4 * n))) * η ^ (8 * n) := by
  have hfl : (⌊2 * η⁻¹ / (K * η ^ 14)⌋₊ : ℝ) ≤ 2 * η⁻¹ / (K * η ^ 14) :=
    Nat.floor_le (by positivity)
  have h1 : (K * η ^ 14) ^ 2 * (⌊2 * η⁻¹ / (K * η ^ 14)⌋₊ + 1) ≤ (2 * K + K ^ 2) * η ^ 8 := by
    calc (K * η ^ 14) ^ 2 * (⌊2 * η⁻¹ / (K * η ^ 14)⌋₊ + 1)
        ≤ (K * η ^ 14) ^ 2 * (2 * η⁻¹ / (K * η ^ 14) + 1) := by gcongr
      _ = 2 * K * η ^ 13 + K ^ 2 * η ^ 28 := by field_simp
      _ ≤ 2 * K * η ^ 8 + K ^ 2 * η ^ 8 := by
        have e1 : η ^ 13 ≤ η ^ 8 := pow_le_pow_of_le_one hη.le hη1 (by norm_num)
        have e2 : η ^ 28 ≤ η ^ 8 := pow_le_pow_of_le_one hη.le hη1 (by norm_num)
        gcongr
      _ = _ := by ring
  have h2 : Real.exp (-η⁻¹ ^ 2 / 2) ≤ (4 * n).factorial * 2 ^ (4 * n) * η ^ (8 * n) := by
    have hy : 0 < η⁻¹ ^ 2 / 2 := by positivity
    have h3 := inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp _ hy.le (4 * n))
    rw [← Real.exp_neg, ← neg_div] at h3
    refine h3.trans_eq ?_
    rw [inv_div, div_pow, ← pow_mul, inv_pow, show 2 * (4 * n) = 8 * n by ring]
    field_simp
  calc _ = 2 * ((K * η ^ 14) ^ 2 * (⌊2 * η⁻¹ / (K * η ^ 14)⌋₊ + 1)) ^ n +
        4 * n * Real.exp (-η⁻¹ ^ 2 / 2) := by
        push_cast
        rw [mul_pow _ _ n, ← pow_mul]
        ring
    _ ≤ 2 * ((2 * K + K ^ 2) * η ^ 8) ^ n +
        4 * n * ((4 * n).factorial * 2 ^ (4 * n) * η ^ (8 * n)) := by gcongr
    _ = _ := by
        rw [mul_pow _ _ n, ← pow_mul]
        ring

private theorem exists_closedBall {B : Set Plane} (hB : IsRegion B) :
    ∃ R : ℝ, 0 < R ∧ B ⊆ Metric.closedBall 0 R := by
  obtain ⟨_, -, h⟩ := PathNets.proof B hB
  obtain ⟨N, -, -, hN⟩ := h 1 ⟨one_pos, le_rfl⟩
  have hb : Bornology.IsBounded (⋃ y ∈ N, Metric.closedBall y 1) :=
    (Bornology.isBounded_biUnion_finset N).2 fun y _ => Metric.isBounded_closedBall
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  obtain ⟨y, hy, hj⟩ := hN x hx
  refine Metric.closedBall_subset_closedBall (le_max_left _ _) (hR (mem_iUnion₂.2 ⟨y, hy, ?_⟩))
  rw [Metric.mem_closedBall, dist_comm]
  exact hj.target_mem.2

end Depth

open Depth

/-- **Step `u.shallowprob`**, proof of Proposition 6.2. -/
theorem ShallowProbability.proof_of (hI : IndependentCoordinates.Stmt) (hS : SobolevTools.Stmt) :
    ShallowProbability.Stmt := by
  intro φ μ _ hφ hμ a b ha hb B hB n hn
  obtain ⟨R, hR, hBR⟩ := exists_closedBall hB
  obtain ⟨κ, χ, hκ, hχc, hχ01, hχ0, hχs, hbump⟩ := exists_bumps hS R hR
  obtain ⟨c, hc, hsplit⟩ := hI φ μ hφ hμ (min a (1 - b)) (lt_min ha (by linarith))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set K : ℝ := 2 * (2 * n) ^ 2 / (c * κ) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2 * (2 * K + K ^ 2) ^ n + 4 * n * ((4 * n).factorial * 2 ^ (4 * n)), by positivity, ?_⟩
  intro γ hγ Ω _ P _ ψ hψ θ hθ k u v huv
  have hθ0 : 0 < θ := hθ.1
  set η := θ ^ (1 / 16 : ℝ) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hθ0 _
  have hη1 : η ≤ 1 := Real.rpow_le_one hθ0.le hθ.2 (by norm_num)
  have hθη : θ = η ^ 16 := by
    rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
    norm_num
  have hpow : θ ^ (n / 2 : ℝ) = η ^ (8 * n) := by
    rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
    congr 1
    push_cast
    ring
  set w := η / (2 * n) with hw
  have hw0 : 0 < w := by positivity
  have hwη : 2 * n * w = η := by
    rw [hw]
    field_simp
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    linarith
  set c₀ := (u.1 k + v.1 k) / 2 - η / 2 with hc₀
  choose F hFs hFc hFt hFn hFB using fun i : Fin (2 * n) => hbump k w (line c₀ w i) hw0 hw1
  have hγ1 : γ ≤ 1 := hγ.2.trans hb.le
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  obtain ⟨C, hC⟩ := hS
  have hnorm : ∀ i, homSobolevSq (1 + γ) (F i) ≤ 1 := fun i => by
    have h1 := (hC (F i) (hFs i) (hFc i)).2.1 (1 + γ) 2 (by linarith) (by linarith)
    exact h1.1.trans (h1.2.trans (hFn i))
  have hover : ∀ z, {i | z ∈ tsupport (F i)}.ncard ≤ 1 := by
    intro z
    refine (ncard_le_one (toFinite _)).2 fun i hi j hj => ?_
    have h1 := abs_le.1 (hFt i z hi)
    have h2 := abs_le.1 (hFt j z hj)
    simp only [line] at h1 h2
    have key : ∀ i j : Fin (2 * n), i < j → ((i : ℕ) : ℝ) * w + w ≤ (j : ℕ) * w := by
      intro i j hij
      have : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hij
      linarith [mul_le_mul_of_nonneg_right this hw0.le]
    rcases lt_trichotomy i j with h | h | h
    · linarith [key i j h, h1.1, h1.2, h2.1, h2.2]
    · exact h
    · linarith [key j i h, h1.1, h1.2, h2.1, h2.2]
  obtain ⟨ν, hν, -, hlaw⟩ := hsplit γ ⟨(min_le_left _ _).trans hγ.1, by
    linarith [min_le_right a (1 - b), hγ.2]⟩ (2 * n) 1 F le_rfl hFs hFc hnorm hover
  have hψm : Measurable ψ := by
    obtain ⟨W, -, h⟩ := hψ
    exact h.measurable
  set S : Set C(Plane, ℝ) := {f | IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1 η) u v θ
    fun x => f x.1} with hSdef
  have hSm : MeasurableSet S := ShallowMeasurable.proof B hB _ u v θ
    ((isOpen_lt (by fun_prop) continuous_const).preimage continuous_subtype_val)
  let T : C(Plane, ℝ) × (Fin (2 * n) → ℝ) → C(Plane, ℝ) := fun q =>
    q.1 + (c / √((1 : ℕ) : ℝ)) • ∑ j, q.2 j • (F j - .const _ (F j 0))
  have hT : Measurable T := by
    refine Continuous.measurable ?_
    fun_prop
  have h1 : P {ω | ψ ω ∈ S} = (ν.prod (Measure.pi fun _ : Fin (2 * n) => gaussianReal 0 1))
      (T ⁻¹' S) := by
    rw [← Measure.map_apply hT hSm, ← hlaw Ω P ψ hψ, Measure.map_apply hψm hSm]
    rfl
  change P {ω | ψ ω ∈ S} ≤ _
  rw [h1, Measure.prod_apply (hT hSm), hpow]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((2 * (2 * K + K ^ 2) ^ n +
    4 * n * ((4 * n).factorial * 2 ^ (4 * n))) * η ^ (8 * n))) fun g => ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
  -- the stream on `B` for a fixed `ψ' = g`
  set s := c * (κ * w ^ 2) with hs
  have hs0 : 0 < s := by positivity
  have hsh : s * (K * η ^ 14) = 2 * θ := by
    rw [hs, hK, hw, hθη]
    field_simp
  have hval : ∀ (t : Fin (2 * n) → ℝ) (x : B), T (g, t) x.1 =
      g x.1 + ∑ i, s * t i * χ (w⁻¹ * (x.1 k - line c₀ w i)) + -(c * ∑ i, t i * F i 0) := by
    intro t x
    have h2 : T (g, t) x.1 = g x.1 + c * ∑ i, t i * (F i x.1 - F i 0) := by
      simp [T]
    have h3 : ∑ i, s * t i * χ (w⁻¹ * (x.1 k - line c₀ w i)) = c * ∑ i, t i * F i x.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hFB i x.1 (hBR x.2), hs]
      ring
    rw [h2, h3]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hlat := LatticeGauss.proof (2 * n) (2 * (⌊2 * η⁻¹ / (K * η ^ 14)⌋₊ + 1) ^ n) 1
    (K * η ^ 14) η⁻¹ (Prod.mk g ⁻¹' (T ⁻¹' S)) one_pos (by positivity) (by positivity)
    (measurable_prodMk_left (hT hSm)) fun a => by
      refine (encard_le_encard ?_).trans (lattice_count hB hχc hχ01 hχ0 hχs k u v hw0 hwη hc₀ hη0
        huv hθ0 (by positivity) hsh (g := fun x => g x.1) (by fun_prop) a)
      rintro j ⟨hj, hjΛ⟩
      refine ⟨isShallow_add (-(c * ∑ i, (a i + K * η ^ 14 * j i) * F i 0)) ?_, hjΛ⟩
      have hj' : IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1 η) u v θ
        fun x : B => T (g, fun i => a i + K * η ^ 14 * j i) x.1 := hj
      simpa only [hval] using hj'
  rw [one_pow, NNReal.coe_one, div_one, div_one] at hlat
  exact hlat.trans (ENNReal.ofReal_le_ofReal (numbers hK0 hη0 hη1))

end PlanarASD
