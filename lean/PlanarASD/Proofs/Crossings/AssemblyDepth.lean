module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Crossings.Depth
public import PlanarASD.Statements.Field.Stream
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Assembly of Proposition 6.2 (`LongExcursions.Stmt`), the "Conclusion" of its proof, from the
Hölder bound of Section 4, the symmetry of the law, the finite list of pairs and the probability
that the stream is shallow between two points. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

private theorem IsRegion.exists_ball {B : Set Plane} (hB : IsRegion B) :
    ∃ R : ℝ, 1 ≤ R ∧ B ⊆ Metric.closedBall 0 R := by
  have hb : Bornology.IsBounded B := by
    rcases hB with ⟨a, b, -, rfl⟩ | ⟨z, r, -, rfl⟩ | ⟨z, r, R, -, -, rfl⟩
    · have hc : IsCompact ((WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) '' Icc a.ofLp b.ofLp) :=
        isCompact_Icc.image (PiLp.continuous_toLp 2 _)
      refine hc.isBounded.subset fun x hx => ⟨x.ofLp, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, rfl⟩
    · exact Metric.isBounded_closedBall
    · exact Metric.isBounded_closedBall.subset fun x hx => Metric.mem_closedBall.2 hx.2
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  exact ⟨max R 1, le_max_right _ _,
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

private theorem isShallow_add {X : Type*} [TopologicalSpace X] {V : Set X} {u v : X} {θ : ℝ}
    {f : X → ℝ} (c : ℝ) (h : IsShallow V u v θ f) : IsShallow V u v θ fun x => f x + c := by
  obtain ⟨b, h1, h2⟩ := h
  have hs : {y | b + c < f y + c} = {y | b < f y} := by
    ext y
    simp
  refine ⟨b + c, by rwa [hs], fun x hx => ?_⟩
  rw [hs] at hx
  linarith [h2 x hx]

/-- The exceptional property of a function on `B`, with the depths `δ ^ 2 ^ j`. -/
private def Bad (B : Set Plane) (N : ℝ → Finset B) (β δ : ℝ) (f : B → ℝ) : Prop :=
  (¬ ∀ x y, |f x - f y| ≤ δ⁻¹ * dist x y ^ β) ∨
  ∃ (j : ℕ) (k : Fin 2), ∃ u ∈ N (δ ^ 2 ^ j), ∃ v ∈ N (δ ^ 2 ^ j),
    3 * (δ ^ 2 ^ j) ^ (1 / 16 : ℝ) ≤ v.1 k - u.1 k ∧
    (IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1 ((δ ^ 2 ^ j) ^ (1 / 16 : ℝ)))
      u v (δ ^ 2 ^ j) f ∨
    IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1 ((δ ^ 2 ^ j) ^ (1 / 16 : ℝ)))
      u v (δ ^ 2 ^ j) fun x => -f x)

private theorem bad_add {B : Set Plane} {N : ℝ → Finset B} {β δ : ℝ} {f : B → ℝ} (c : ℝ)
    (h : Bad B N β δ f) : Bad B N β δ fun x => f x + c := by
  rcases h with h | ⟨j, k, u, hu, v, hv, hg, h⟩
  · left
    simpa only [add_sub_add_right_eq_sub] using h
  · refine Or.inr ⟨j, k, u, hu, v, hv, hg, h.imp (isShallow_add c) fun h => ?_⟩
    have := isShallow_add (-c) h
    simpa only [neg_add] using this

/-- One long shallow component is not possible for a function that is not exceptional. -/
private theorem deep_of_not_bad {B : Set Plane} {N : ℝ → Finset B} {β δ d : ℝ} {f : B → ℝ}
    (hN : ∀ f : B → ℝ, (∀ x y, |f x - f y| ≤ δ⁻¹ * dist x y ^ β) → ∀ (b : ℝ) (x : B),
        d ≤ Metric.diam (connectedComponentIn {y | b < f y} x) →
        (∀ y ∈ connectedComponentIn {y | b < f y} x, f y ≤ b + δ) →
        ∃ (j : ℕ) (k : Fin 2), ∃ u ∈ N (δ ^ 2 ^ j), ∃ v ∈ N (δ ^ 2 ^ j),
          3 * (δ ^ 2 ^ j) ^ (1 / 16 : ℝ) ≤ v.1 k - u.1 k ∧
          IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1 ((δ ^ 2 ^ j) ^ (1 / 16 : ℝ)))
            u v (δ ^ 2 ^ j) f)
    (h : ¬ Bad B N β δ f) : HasDeepComponents f d δ := by
  have hH : ∀ x y, |f x - f y| ≤ δ⁻¹ * dist x y ^ β := by
    by_contra h'
    exact h (Or.inl h')
  refine fun b x => ⟨fun hd => ?_, fun hd => ?_⟩ <;> by_contra! hcon
  · obtain ⟨j, k, u, hu, v, hv, hg, hs⟩ := hN f hH b x hd fun y hy => by
      linarith [(abs_le.1 (hcon y hy)).2]
    exact h (Or.inr ⟨j, k, u, hu, v, hv, hg, Or.inl hs⟩)
  · have hset : {y | f y < b} = {y | -b < -f y} := by
      ext y
      simp
    rw [hset] at hd hcon
    obtain ⟨j, k, u, hu, v, hv, hg, hs⟩ := hN (fun x => -f x) (fun x y => by
      rw [show -f x - -f y = f y - f x by ring, abs_sub_comm]
      exact hH x y) (-b) x hd fun y hy => by linarith [(abs_le.1 (hcon y hy)).1]
    exact h (Or.inr ⟨j, k, u, hu, v, hv, hg, Or.inr hs⟩)

private theorem isOpen_strip (B : Set Plane) (k : Fin 2) (u v : Plane) (w : ℝ) :
    IsOpen (Subtype.val ⁻¹' middleStrip k u v w : Set B) := by
  refine IsOpen.preimage continuous_subtype_val ?_
  exact isOpen_lt (by fun_prop) continuous_const

private theorem measurableSet_bad (hM : ShallowMeasurable.Stmt) {B : Set Plane} (hB : IsRegion B)
    (N : ℝ → Finset B) (β δ : ℝ) :
    MeasurableSet {f : C(Plane, ℝ) | ¬ ∀ x y : B, |f x.1 - f y.1| ≤ δ⁻¹ * dist x y ^ β} ∧
    MeasurableSet {f : C(Plane, ℝ) | Bad B N β δ fun x => f x.1} := by
  have h0 : MeasurableSet
      {f : C(Plane, ℝ) | ¬ ∀ x y : B, |f x.1 - f y.1| ≤ δ⁻¹ * dist x y ^ β} := by
    suffices hcl : IsClosed {f : C(Plane, ℝ) | ∀ x y : B, |f x.1 - f y.1| ≤ δ⁻¹ * dist x y ^ β} from
      hcl.measurableSet.compl
    simp only [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le ?_ continuous_const
    exact ((continuous_eval_const _).sub
      (continuous_eval_const _)).abs
  refine ⟨h0, ?_⟩
  have hneg : ∀ {S : Set C(Plane, ℝ)}, MeasurableSet S → MeasurableSet {f | -f ∈ S} := fun hS =>
    (continuous_neg.measurable : Measurable fun f : C(Plane, ℝ) => -f) hS
  have key : {f : C(Plane, ℝ) | Bad B N β δ fun x => f x.1} =
      {f : C(Plane, ℝ) | ¬ ∀ x y : B, |f x.1 - f y.1| ≤ δ⁻¹ * dist x y ^ β} ∪
      ⋃ (j : ℕ) (k : Fin 2), ⋃ u ∈ N (δ ^ 2 ^ j), ⋃ v ∈ N (δ ^ 2 ^ j),
        ⋃ (_ : 3 * (δ ^ 2 ^ j) ^ (1 / 16 : ℝ) ≤ v.1 k - u.1 k),
        ({f : C(Plane, ℝ) | IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1
          ((δ ^ 2 ^ j) ^ (1 / 16 : ℝ))) u v (δ ^ 2 ^ j) fun x => f x.1} ∪
        {f : C(Plane, ℝ) | IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1
          ((δ ^ 2 ^ j) ^ (1 / 16 : ℝ))) u v (δ ^ 2 ^ j) fun x => -f x.1}) := by
    ext f
    simp only [Bad, mem_ofPred_eq, mem_union, mem_iUnion, exists_prop]
  rw [key]
  refine h0.union (.iUnion fun j => .iUnion fun k => Finset.measurableSet_biUnion _ fun u _ =>
    Finset.measurableSet_biUnion _ fun v _ => .iUnion fun _ => ?_)
  have hS := hM B hB _ u v (δ ^ 2 ^ j) (isOpen_strip B k u.1 v.1 ((δ ^ 2 ^ j) ^ (1 / 16 : ℝ)))
  exact hS.union (hneg hS)

/-- The probability that the Hölder constant exceeds `δ⁻¹`, from the Gaussian tail. -/
private theorem holder_fails {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) {c C R δ : ℝ} (hc : 0 < c) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hE : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω ^ 2)) ∂P ≤ ENNReal.ofReal C) (N : ℕ) :
    P {ω | δ⁻¹ < X ω * R} ≤
      ENNReal.ofReal (|C| * (N.factorial * (R ^ 2 / c) ^ N) * δ ^ N) := by
  set y := c * (δ⁻¹ / R) ^ 2 with hy
  have hy0 : 0 < y := by positivity
  have hsub : {ω | δ⁻¹ < X ω * R} ⊆
      {ω | ENNReal.ofReal (Real.exp y) ≤ ENNReal.ofReal (Real.exp (c * X ω ^ 2))} := by
    intro ω hω
    have h1 : δ⁻¹ / R ≤ X ω := (div_le_iff₀ hR).2 (le_of_lt hω)
    have h2 : (δ⁻¹ / R) ^ 2 ≤ X ω ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hc.le))
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (c * X ω ^ 2)) := by fun_prop
  have hmark := (mul_meas_ge_le_lintegral hm (ENNReal.ofReal (Real.exp y))).trans hE
  have hpos : ENNReal.ofReal (Real.exp y) ≠ 0 := by
    simpa using Real.exp_pos y
  have h3 : P {ω | δ⁻¹ < X ω * R} ≤ ENNReal.ofReal C / ENNReal.ofReal (Real.exp y) := by
    refine (measure_mono hsub).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmark
  refine h3.trans ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos y)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : y ^ N / N.factorial ≤ Real.exp y := Real.pow_div_factorial_le_exp y hy0.le N
  have hf : (0 : ℝ) < N.factorial := by positivity
  have h5 : (Real.exp y)⁻¹ ≤ N.factorial * (R ^ 2 / c) ^ N * δ ^ N := by
    have h6 : (Real.exp y)⁻¹ ≤ (y ^ N / N.factorial)⁻¹ := inv_anti₀ (by positivity) h4
    have h7 : (y ^ N / N.factorial)⁻¹ = N.factorial * (R ^ 2 / c) ^ N * (δ ^ N * δ ^ N) := by
      have h8 : y⁻¹ = R ^ 2 / c * (δ * δ) := by
        rw [hy]
        field_simp
      rw [inv_div, div_eq_mul_inv, ← inv_pow, h8, mul_pow, mul_pow, mul_assoc]
    rw [h7] at h6
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hδ.le hδ1)
  calc C / Real.exp y ≤ |C| * (Real.exp y)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (N.factorial * (R ^ 2 / c) ^ N * δ ^ N) :=
        mul_le_mul_of_nonneg_left h5 (abs_nonneg C)
    _ = _ := by ring

/-- One term of the sum in the proof of Proposition 6.2. -/
private theorem term_le {δ δ₀ C₁ C₂ : ℝ} (q N j : ℕ) (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) (h1 : δ₀ < 1)
    (hC₂ : 0 < C₂) :
    2 * ((C₁ * (δ ^ 2 ^ j)⁻¹ ^ q) * ((C₁ * (δ ^ 2 ^ j)⁻¹ ^ q) *
      (2 * (C₂ * (δ ^ 2 ^ j) ^ ((2 * (2 * q + N + 1) : ℕ) / 2 : ℝ))))) ≤
      4 * C₁ ^ 2 * C₂ * δ ^ N * δ₀ ^ j := by
  set t := δ ^ 2 ^ j with ht
  have ht0 : 0 < t := by positivity
  have hpow : t ^ ((2 * (2 * q + N + 1) : ℕ) / 2 : ℝ) = t ^ (2 * q) * t ^ N * t := by
    rw [show ((2 * (2 * q + N + 1) : ℕ) / 2 : ℝ) = ((2 * q + N + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    ring
  have hδ1 : δ ≤ 1 := hδ₀.trans h1.le
  have htδ : t ≤ δ := by
    calc t ≤ δ ^ 1 := pow_le_pow_of_le_one hδ.le hδ1 Nat.one_le_two_pow
      _ = δ := pow_one δ
  have htj : t ≤ δ₀ ^ j :=
    (pow_le_pow_of_le_one hδ.le hδ1 Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ hδ.le hδ₀ j)
  have heq : 2 * ((C₁ * t⁻¹ ^ q) * ((C₁ * t⁻¹ ^ q) * (2 * (C₂ * (t ^ (2 * q) * t ^ N * t))))) =
      4 * C₁ ^ 2 * C₂ * (t ^ N * t) := by
    have : t⁻¹ ^ q * t⁻¹ ^ q * t ^ (2 * q) = 1 := by
      rw [two_mul, pow_add, inv_pow]
      field_simp
    calc _ = 4 * C₁ ^ 2 * C₂ * (t ^ N * t) * (t⁻¹ ^ q * t⁻¹ ^ q * t ^ (2 * q)) := by ring
      _ = _ := by rw [this, mul_one]
  rw [hpow, heq, mul_assoc (4 * C₁ ^ 2 * C₂)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul (pow_le_pow_left₀ ht0.le htδ N) htj ht0.le (by positivity)

/-- **Assembly of Proposition 6.2**. -/
theorem LongExcursions.proof_of (hH : StreamHolder.Stmt) (hI : StreamInvariance.Stmt)
    (hL : ShallowList.Stmt) (hM : ShallowMeasurable.Stmt) (hP : ShallowProbability.Stmt) :
    LongExcursions.Stmt := by
  intro φ μ _ hφ hμ a b ha hb B hB d N hd
  obtain ⟨R, hR1, hBR⟩ := IsRegion.exists_ball hB
  obtain ⟨δ₀, ⟨hδ₀, hδ₀1⟩, C₁, q, net, hC₁, hcard, hlist⟩ := hL B hB d (a / 2) hd (by linarith)
  obtain ⟨C₂, hC₂, hprob⟩ := hP φ μ hφ hμ a b ha hb B hB (2 * (2 * q + N + 1)) (by lia)
  obtain ⟨c, C₃, hc, hhol⟩ := hH φ μ hφ hμ (min (a / 2) (1 - b)) (lt_min (by linarith)
    (by linarith))
  set K₁ := |C₃| * (N.factorial * (R ^ 2 / c) ^ N) with hK₁
  set K₂ := 4 * C₁ ^ 2 * C₂ * (1 - δ₀)⁻¹ with hK₂
  have h1δ : 0 < 1 - δ₀ := by linarith
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨K₁ + K₂ + δ₀⁻¹ ^ N, by positivity, fun γ hγ δ hδ => ?_⟩
  have hγ0 : 0 < γ := ha.trans_le hγ.1
  have hγ1 : γ < 1 := hγ.2.trans_lt hb
  rcases lt_or_ge δ₀ δ with hlarge | hsmall
  · refine ⟨univ, .univ, fun z f g _ => rfl, fun f hf => (hf (mem_univ f)).elim, ?_⟩
    intro Ω _ P _ ψ _
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ δ₀⁻¹ ^ N * δ ^ N := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [inv_mul_eq_div, one_le_div hδ₀]
      exact hlarge.le
    have h2 : 0 ≤ (K₁ + K₂) * δ ^ N := mul_nonneg (by positivity) (pow_nonneg hδ.1.le N)
    linarith [add_mul (K₁ + K₂) (δ₀⁻¹ ^ N) (δ ^ N)]
  have hmeas := measurableSet_bad hM hB net (γ / 2) δ
  refine ⟨{f | Bad B net (γ / 2) δ fun x => f x.1}, hmeas.2, ?_, fun f hf => ?_, ?_⟩
  · intro z f g hfg
    have h : ∀ f g : C(Plane, ℝ), (∀ x ∈ B, f x - f z = g x - g z) →
        Bad B net (γ / 2) δ (fun x => f x.1) → Bad B net (γ / 2) δ fun x => g x.1 := by
      intro f g hfg hf
      convert bad_add (g z - f z) hf using 2 with x
      linarith [hfg x.1 x.2]
    exact propext ⟨h f g hfg, h g f fun x hx => (hfg x hx).symm⟩
  · exact deep_of_not_bad (hlist δ ⟨hδ.1, hsmall⟩ (γ / 2) ⟨by linarith [hγ.1], by linarith⟩) hf
  intro Ω _ P _ ψ hψ
  have hψm : Measurable ψ := by
    obtain ⟨W, -, h⟩ := hψ
    exact h.measurable
  -- the first part: the Hölder constant
  have part1 : P {ω | ¬ ∀ x y : B, |ψ ω x.1 - ψ ω y.1| ≤ δ⁻¹ * dist x y ^ (γ / 2)} ≤
      ENNReal.ofReal (K₁ * δ ^ N) := by
    obtain ⟨X, hX, hXψ, hXE⟩ := hhol (γ / 2) γ ((min_le_left _ _).trans (by linarith [hγ.1]))
      (by linarith [min_le_left (a / 2) (1 - b), hγ.1])
      (by linarith [min_le_right (a / 2) (1 - b), hγ.2]) Ω P ψ hψ 0 R (by linarith)
    refine le_trans (measure_mono_ae ?_) (holder_fails hX hc (by linarith) hδ.1 hδ.2.le hXE N)
    filter_upwards [hXψ] with ω hω hbad
    by_contra! hle
    refine hbad fun x y => ?_
    have h1 := hω x.1 (hBR x.2) y.1 (hBR y.2)
    have hd0 : 0 ≤ ‖x.1 - y.1‖ ^ (γ / 2) := by positivity
    have hR0 : 0 ≤ R ^ (γ - γ / 2) := by positivity
    have hRR : R ^ (γ - γ / 2) ≤ R := by
      calc R ^ (γ - γ / 2) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
        _ = R := Real.rpow_one R
    have h2 : X ω * R ^ (γ - γ / 2) ≤ δ⁻¹ := by
      rcases le_or_gt 0 (X ω) with h | h
      · exact (mul_le_mul_of_nonneg_left hRR h).trans hle
      · exact (mul_nonpos_of_nonpos_of_nonneg h.le hR0).trans (inv_nonneg.2 hδ.1.le)
    rw [Subtype.dist_eq, dist_eq_norm]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hd0)
  -- the second part: one pair of points
  have hθ : ∀ j : ℕ, δ ^ 2 ^ j ∈ Ioc (0 : ℝ) 1 := fun j =>
    ⟨pow_pos hδ.1 _, pow_le_one₀ hδ.1.le hδ.2.le⟩
  have hsym := (hI φ μ hφ hμ γ ⟨hγ0, hγ1⟩ Ω P ψ hψ).2.1
  let Sh : (j : ℕ) → Fin 2 → B → B → Set C(Plane, ℝ) := fun j k u v =>
    {f | IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1 ((δ ^ 2 ^ j) ^ (1 / 16 : ℝ)))
      u v (δ ^ 2 ^ j) fun x => f x.1}
  have pair : ∀ (j : ℕ) (k : Fin 2) (u v : B),
      P (⋃ (_ : 3 * (δ ^ 2 ^ j) ^ (1 / 16 : ℝ) ≤ v.1 k - u.1 k),
        ({ω | ψ ω ∈ Sh j k u v} ∪ {ω | -ψ ω ∈ Sh j k u v})) ≤
      ENNReal.ofReal (2 * (C₂ * (δ ^ 2 ^ j) ^ ((2 * (2 * q + N + 1) : ℕ) / 2 : ℝ))) := by
    intro j k u v
    by_cases hg : 3 * (δ ^ 2 ^ j) ^ (1 / 16 : ℝ) ≤ v.1 k - u.1 k
    swap
    · rw [iUnion_eq_empty.2 fun h => absurd h hg, measure_empty]
      exact zero_le
    have hS : MeasurableSet (Sh j k u v) := hM B hB _ u v _ (isOpen_strip B k u.1 v.1 _)
    have h1 := hprob γ hγ Ω P ψ hψ _ (hθ j) k u v hg
    have h2 : P {ω | -ψ ω ∈ Sh j k u v} = P {ω | ψ ω ∈ Sh j k u v} := by
      have h := congrArg (fun m => m (Sh j k u v)) hsym
      have hneg : Measurable fun ω => -ψ ω := hψm.neg
      rwa [Measure.map_apply hneg hS, Measure.map_apply hψm hS] at h
    refine (measure_mono (iUnion_subset fun _ => Subset.rfl)).trans
      ((measure_union_le _ _).trans ?_)
    rw [h2, two_mul, ENNReal.ofReal_add (mul_nonneg hC₂.le (Real.rpow_nonneg (hθ j).1.le _))
      (mul_nonneg hC₂.le (Real.rpow_nonneg (hθ j).1.le _))]
    exact add_le_add h1 h1
  -- all pairs at one depth
  have depth : ∀ j : ℕ, P (⋃ k : Fin 2, ⋃ u ∈ net (δ ^ 2 ^ j), ⋃ v ∈ net (δ ^ 2 ^ j),
      ⋃ (_ : 3 * (δ ^ 2 ^ j) ^ (1 / 16 : ℝ) ≤ v.1 k - u.1 k),
        ({ω | ψ ω ∈ Sh j k u v} ∪ {ω | -ψ ω ∈ Sh j k u v})) ≤
      ENNReal.ofReal (4 * C₁ ^ 2 * C₂ * δ ^ N * δ₀ ^ j) := by
    intro j
    have hn0 : 0 ≤ C₁ * (δ ^ 2 ^ j)⁻¹ ^ q := (Nat.cast_nonneg _).trans (hcard _ (hθ j))
    have hn : ((net (δ ^ 2 ^ j)).card : ℝ≥0∞) ≤ ENNReal.ofReal (C₁ * (δ ^ 2 ^ j)⁻¹ ^ q) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hcard _ (hθ j))
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (term_le q N j hδ.1 hsmall hδ₀1 hC₂))
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_mul hn0, ENNReal.ofReal_mul hn0]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (C₁ * (δ ^ 2 ^ j)⁻¹ ^ q) *
      (ENNReal.ofReal (C₁ * (δ ^ 2 ^ j)⁻¹ ^ q) * ENNReal.ofReal
        (2 * (C₂ * (δ ^ 2 ^ j) ^ ((2 * (2 * q + N + 1) : ℕ) / 2 : ℝ))))) fun k _ => ?_).trans ?_
    · refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (C₁ * (δ ^ 2 ^ j)⁻¹ ^ q) *
        ENNReal.ofReal (2 * (C₂ * (δ ^ 2 ^ j) ^ ((2 * (2 * q + N + 1) : ℕ) / 2 : ℝ))))
        fun u _ => ?_).trans ?_
      · refine (measure_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => pair j k u v).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_left hn _
      · rw [nsmul_eq_mul]
        exact mul_le_mul_left hn _
    · simp
  -- the sum over all depths
  have part2 : P (⋃ j : ℕ, ⋃ k : Fin 2, ⋃ u ∈ net (δ ^ 2 ^ j), ⋃ v ∈ net (δ ^ 2 ^ j),
      ⋃ (_ : 3 * (δ ^ 2 ^ j) ^ (1 / 16 : ℝ) ≤ v.1 k - u.1 k),
        ({ω | ψ ω ∈ Sh j k u v} ∪ {ω | -ψ ω ∈ Sh j k u v})) ≤
      ENNReal.ofReal (K₂ * δ ^ N) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum depth).trans ?_)
    have hs : HasSum (fun j : ℕ => 4 * C₁ ^ 2 * C₂ * δ ^ N * δ₀ ^ j)
        (4 * C₁ ^ 2 * C₂ * δ ^ N * (1 - δ₀)⁻¹) :=
      (hasSum_geometric_of_lt_one hδ₀.le hδ₀1).mul_left _
    have hδN : 0 < δ ^ N := pow_pos hδ.1 N
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs.summable, hs.tsum_eq]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hK₂]
    ring
  have hδN : 0 < δ ^ N := pow_pos hδ.1 N
  calc P {ω | ψ ω ∈ {f : C(Plane, ℝ) | Bad B net (γ / 2) δ fun x => f x.1}}
      ≤ ENNReal.ofReal (K₁ * δ ^ N) + ENNReal.ofReal (K₂ * δ ^ N) := by
        refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add part1 part2))
        intro ω hω
        rcases hω with h | ⟨j, k, u, hu, v, hv, hg, h⟩
        · exact Or.inl h
        · refine Or.inr ?_
          simp only [mem_iUnion]
          exact ⟨j, k, u, hu, v, hv, hg, h⟩
    _ = ENNReal.ofReal ((K₁ + K₂) * δ ^ N) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hδN.le)
        have : 0 < δ₀⁻¹ ^ N := by positivity
        linarith

end PlanarASD
