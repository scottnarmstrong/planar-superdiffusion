module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PlanarASD.Proofs.Gauss.Chaining.Cube

/-! # Kolmogorov–Chentsov on the plane

Tool for `FieldExists`. If the moments of the increments of a
process indexed by the plane are bounded on every disk by `M ‖x - y‖^(2+q)`, it has a modification
that is a random element of `C(ℝ², ℝ)`. The modifications on the squares `[-n-1, n+1]²`, which come
from the theorem on the unit cube, agree almost surely where they overlap. -/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PlanarASD.Chaining

/-- The affine map from the unit cube onto the square `[-r, r]²`. -/
private noncomputable def toSquare (r : ℝ) (u : Fin 2 → ℝ) : Plane :=
  WithLp.toLp 2 fun i => 2 * r * u i - r

/-- The inverse of `toSquare`. -/
private noncomputable def toCube (r : ℝ) (x : Plane) : Fin 2 → ℝ := fun i => (x i + r) / (2 * r)

private theorem toSquare_toCube {r : ℝ} (hr : 0 < r) (x : Plane) :
    toSquare r (toCube r x) = x := by
  ext i
  simp only [toSquare, toCube]
  field_simp
  ring

private theorem continuous_toCube (r : ℝ) : Continuous (toCube r) := by
  unfold toCube
  fun_prop

private theorem toCube_mem {r : ℝ} (hr : 0 < r) {x : Plane} (hx : ∀ i, |x i| ≤ r) :
    toCube r x ∈ Icc (0 : Fin 2 → ℝ) 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h := (abs_le.1 (hx i)).1
    exact div_nonneg (by linarith) (by linarith)
  · have h := (abs_le.1 (hx i)).2
    exact (div_le_one (by linarith)).2 (by linarith)

private theorem norm_le_two_mul {z : Plane} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |z i| ≤ a) :
    ‖z‖ ≤ 2 * a := by
  have h2 : ‖z‖ ^ 2 ≤ (2 * a) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 := sq_le_sq' (abs_le.1 (h 0)).1 (abs_le.1 (h 0)).2
    have h1 := sq_le_sq' (abs_le.1 (h 1)).1 (abs_le.1 (h 1)).2
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 h2

/-- The modification on the square `[-r, r]²`. -/
private theorem exists_on_square {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Plane → Ω → ℝ} (hX : ∀ x, Measurable (X x)) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (h : ∀ R : ℝ, ∃ M : ℝ, ∀ x ∈ closedBall (0 : Plane) R, ∀ y ∈ closedBall (0 : Plane) R,
      ∫⁻ ω, edist (X x ω) (X y ω) ^ p ∂P ≤ ENNReal.ofReal (M * ‖x - y‖ ^ (2 + q)))
    {r : ℝ} (hr : 0 < r) :
    ∃ V : Plane → Ω → ℝ, (∀ x, Measurable (V x)) ∧ (∀ x, (∀ i, |x i| ≤ r) → V x =ᵐ[P] X x) ∧
      ∀ ω, ContinuousOn (fun x => V x ω) {x | ∀ i, |x i| ≤ r} := by
  obtain ⟨M, hM⟩ := h (2 * r)
  have hball : ∀ u ∈ Icc (0 : Fin 2 → ℝ) 1, toSquare r u ∈ closedBall (0 : Plane) (2 * r) := by
    intro u hu
    rw [mem_closedBall_zero_iff]
    refine norm_le_two_mul hr.le fun i => abs_le.2 ?_
    have h0 : (0 : ℝ) ≤ u i := hu.1 i
    have h1 : u i ≤ (1 : ℝ) := hu.2 i
    change -r ≤ 2 * r * u i - r ∧ 2 * r * u i - r ≤ r
    constructor <;> nlinarith
  have hdist : ∀ u v : Fin 2 → ℝ, ‖toSquare r u - toSquare r v‖ ≤ 4 * r * dist u v := by
    intro u v
    refine (norm_le_two_mul (a := 2 * r * dist u v) (by positivity) fun i => ?_).trans_eq (by ring)
    have hi := dist_le_pi_dist u v i
    rw [Real.dist_eq] at hi
    change |(2 * r * u i - r) - (2 * r * v i - r)| ≤ _
    rw [show (2 * r * u i - r) - (2 * r * v i - r) = 2 * r * (u i - v i) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  obtain ⟨Y, hYm, hYae, hYc⟩ := kolmogorovChentsov_cube 2 ℝ Ω P
    (fun u => X (toSquare r u)) (fun _ => hX _) p q (max M 0 * (4 * r) ^ (2 + q)) hp hq
    (by positivity) (fun u hu v hv => by
      refine (hM _ (hball u hu) _ (hball v hv)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Nat.cast_ofNat, mul_assoc, ← Real.mul_rpow (by positivity) dist_nonneg]
      exact mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow (norm_nonneg _) (hdist u v) (by positivity))
        (by positivity) (le_max_right _ _))
  refine ⟨fun x => Y (toCube r x), fun x => hYm _, fun x hx => ?_, fun ω => ?_⟩
  · have := hYae _ (toCube_mem hr hx)
    rwa [toSquare_toCube hr] at this
  · exact (hYc ω).comp (continuous_toCube r).continuousOn fun x hx => toCube_mem hr hx

/-- **Kolmogorov–Chentsov on the plane.** -/
theorem exists_continuousMap_modification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Plane → Ω → ℝ} (hX : ∀ x, Measurable (X x)) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (h : ∀ R : ℝ, ∃ M : ℝ, ∀ x ∈ closedBall (0 : Plane) R, ∀ y ∈ closedBall (0 : Plane) R,
      ∫⁻ ω, edist (X x ω) (X y ω) ^ p ∂P ≤ ENNReal.ofReal (M * ‖x - y‖ ^ (2 + q))) :
    ∃ ψ : Ω → C(Plane, ℝ), Measurable ψ ∧ ∀ x, (fun ω => ψ ω x) =ᵐ[P] X x := by
  classical
  choose V hVm hVae hVc using fun n : ℕ =>
    exists_on_square hX hp hq h (r := (n : ℝ) + 1) (by positivity)
  set S : ℕ → Set Plane := fun n => {x | ∀ i, |x i| ≤ (n : ℝ) + 1} with hS
  set O : ℕ → Set Plane := fun n => {x | ∀ i, |x i| < (n : ℝ) + 1} with hO
  have hOS : ∀ n, O n ⊆ S n := fun n x hx i => (hx i).le
  have hOmono : ∀ {n m}, n ≤ m → O n ⊆ O m := fun {n m} hnm x hx i =>
    (hx i).trans_le (by gcongr)
  have hOopen : ∀ n, IsOpen (O n) := fun n => by
    simp only [hO, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (by fun_prop) continuous_const
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Plane
  have hgood : ∀ᵐ ω ∂P, ∀ n m, n ≤ m → ∀ x ∈ D, x ∈ O n → V n x ω = V m x ω := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases hnm : n ≤ m
    swap
    · exact Eventually.of_forall fun _ h' => absurd h' hnm
    refine Eventually.mono ((ae_ball_iff hDc).2 fun x _ => ?_) fun ω hω _ => hω
    by_cases hx : x ∈ O n
    swap
    · exact Eventually.of_forall fun _ h' => absurd h' hx
    filter_upwards [hVae n x (hOS n hx), hVae m x (hOS m (hOmono hnm hx))] with ω h1 h2 _
    rw [h1, h2]
  set Bad := toMeasurable P {ω | ¬∀ n m, n ≤ m → ∀ x ∈ D, x ∈ O n → V n x ω = V m x ω} with hBad
  have hBad0 : P Bad = 0 := by rw [hBad, measure_toMeasurable]; exact ae_iff.1 hgood
  have hagree : ∀ ω ∉ Bad, ∀ n m, n ≤ m → EqOn (fun x => V n x ω) (fun x => V m x ω) (O n) := by
    intro ω hω n m hnm
    have h' : ∀ n m, n ≤ m → ∀ x ∈ D, x ∈ O n → V n x ω = V m x ω := by
      by_contra hc
      exact hω (subset_toMeasurable _ _ hc)
    refine EqOn.of_subset_closure (s := O n ∩ D) (fun x hx => h' n m hnm x hx.2 hx.1)
      ((hVc n ω).mono (hOS n)) ((hVc m ω).mono ((hOmono hnm).trans (hOS m)))
      inter_subset_left (hDd.open_subset_closure_inter (hOopen n))
  set idx : Plane → ℕ := fun x => ⌊‖x‖⌋₊ with hidx
  have hmem : ∀ x : Plane, x ∈ O (idx x) := fun x i =>
    lt_of_le_of_lt (PiLp.norm_apply_le x i) (Nat.lt_floor_add_one _)
  set f : Ω → Plane → ℝ := fun ω x => if ω ∈ Bad then 0 else V (idx x) x ω with hf
  have hfc : ∀ ω, Continuous (f ω) := by
    intro ω
    by_cases hω : ω ∈ Bad
    · simp only [hf, ite_eq_left hω]
      exact continuous_const
    refine continuous_iff_continuousAt.2 fun x => ?_
    set N := idx x + 1 with hN
    have hxN : x ∈ O N := hOmono (Nat.le_succ _) (hmem x)
    have hnhds : O N ∩ ball x 1 ∈ 𝓝 x :=
      inter_mem ((hOopen N).mem_nhds hxN) (ball_mem_nhds _ one_pos)
    refine ContinuousAt.congr (f := fun y => V N y ω)
      ((hVc N ω).continuousAt (mem_of_superset ((hOopen N).mem_nhds hxN) (hOS N))) ?_
    filter_upwards [hnhds] with y hy
    have hle : idx y ≤ N := by
      have h1 : ‖y‖ < ‖x‖ + 1 := by
        have h2 := norm_le_norm_add_norm_sub' y x
        rw [mem_inter_iff, mem_ball, dist_eq_norm] at hy
        linarith [hy.2]
      refine (Nat.floor_le_floor h1.le).trans_eq ?_
      rw [Nat.floor_add_one (norm_nonneg _)]
    simp only [hf, ite_eq_right hω]
    exact (hagree ω hω (idx y) N hle (hmem y)).symm
  refine ⟨fun ω => ⟨f ω, hfc ω⟩, ContinuousMap.measurable_iff_eval.2 fun x => ?_, fun x => ?_⟩
  · exact Measurable.ite (measurableSet_toMeasurable _ _) measurable_const (hVm _ _)
  · have hnot : ∀ᵐ ω ∂P, ω ∉ Bad := by
      rw [ae_iff]
      simpa using hBad0
    filter_upwards [hnot, hVae (idx x) x (hOS _ (hmem x))] with ω h1 h2
    change f ω x = X x ω
    simp only [hf, ite_eq_right h1, h2]

end PlanarASD.Chaining
