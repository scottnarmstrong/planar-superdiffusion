module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Averages over small Gaussian steps

Used for Lemma 4.7 and Lemma 4.8. `avg μ s f x` is the average of `f`
over `x + s v`, where `v` has the law `μ`. If `μ` is a centred Gaussian law, then two averages with
the parameters `t` and `s` give the average with the parameter `√(t² + s²)`. So an inequality for
one small step with an error of the order `s³` can be iterated `s⁻²` times. This replaces the
Ornstein-Uhlenbeck semigroup of the proof of Lemma 4.7. -/

public section

open MeasureTheory

namespace PlanarASD.GaussProduct

variable {κ : Type*}

/-- The average of `f` over `x + s v`. -/
@[expose] noncomputable def avg (μ : Measure (κ → ℝ)) (s : ℝ) (f : (κ → ℝ) → ℝ) (x : κ → ℝ) : ℝ :=
  ∫ v, f (x + s • v) ∂μ

/-- What is used about the law of a centred Gaussian path. -/
structure StepLaw (μ : Measure (κ → ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  mean : ∀ k, ∫ v, v k ∂μ = 0
  mem : ∀ k, MemLp (fun v : κ → ℝ => v k) 3 μ
  stable : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
    (μ.prod μ).map (fun p => t • p.1 + s • p.2) = μ.map fun v => √(t ^ 2 + s ^ 2) • v

theorem measurable_step (x : κ → ℝ) (s : ℝ) : Measurable fun v : κ → ℝ => x + s • v :=
  measurable_pi_iff.2 fun k => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop

theorem measurable_step₂ (s : ℝ) : Measurable fun p : (κ → ℝ) × (κ → ℝ) => p.1 + s • p.2 :=
  measurable_pi_iff.2 fun k => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop

variable {μ : Measure (κ → ℝ)}

theorem integrable_step [IsProbabilityMeasure μ] {f : (κ → ℝ) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (x : κ → ℝ) (s : ℝ) : Integrable (fun v => f (x + s • v)) μ :=
  Integrable.of_bound (hf.comp (measurable_step x s)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun _ => hB _)

theorem measurable_avg [IsProbabilityMeasure μ] {f : (κ → ℝ) → ℝ} (hf : Measurable f) (s : ℝ) :
    Measurable (avg μ s f) :=
  ((hf.comp (measurable_step₂ s)).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem abs_avg_le [IsProbabilityMeasure μ] {f : (κ → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (s : ℝ) (x : κ → ℝ) : |avg μ s f x| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun v => f (x + s • v)) (C := B)
    (Filter.Eventually.of_forall fun _ => hB _)
  simpa [avg] using this

theorem avg_mono [IsProbabilityMeasure μ] {f g : (κ → ℝ) → ℝ} (hf : Measurable f)
    (hg : Measurable g) {B B' : ℝ} (hB : ∀ x, |f x| ≤ B) (hB' : ∀ x, |g x| ≤ B')
    (h : ∀ x, f x ≤ g x) (s : ℝ) (x : κ → ℝ) : avg μ s f x ≤ avg μ s g x :=
  integral_mono (integrable_step hf hB x s) (integrable_step hg hB' x s) fun _ => h _

theorem le_avg [IsProbabilityMeasure μ] {f : (κ → ℝ) → ℝ} (hf : Measurable f) {B c : ℝ}
    (hB : ∀ x, |f x| ≤ B) (h : ∀ x, c ≤ f x) (s : ℝ) (x : κ → ℝ) : c ≤ avg μ s f x := by
  have := integral_mono (μ := μ) (integrable_const c) (integrable_step hf hB x s) fun _ => h _
  simpa [avg] using this

theorem avg_zero_step [IsProbabilityMeasure μ] (f : (κ → ℝ) → ℝ) : avg μ 0 f = f := by
  funext x; simp [avg]

/-- Two steps give one step. -/
theorem avg_avg (hμ : StepLaw μ) {f : (κ → ℝ) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    avg μ t (avg μ s f) = avg μ (√(t ^ 2 + s ^ 2)) f := by
  have := hμ.prob
  funext x
  have m : Measurable fun p : (κ → ℝ) × (κ → ℝ) => t • p.1 + s • p.2 :=
    measurable_pi_iff.2 fun k => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have m' : Measurable fun v : κ → ℝ => √(t ^ 2 + s ^ 2) • v := by
    simpa using measurable_step (0 : κ → ℝ) (√(t ^ 2 + s ^ 2))
  have mf : Measurable fun v : κ → ℝ => f (x + v) := by
    simpa [Function.comp_def] using hf.comp (measurable_step x 1)
  have h1 : ∫ p, f (x + (t • p.1 + s • p.2)) ∂(μ.prod μ) =
      ∫ v, f (x + √(t ^ 2 + s ^ 2) • v) ∂μ := by
    rw [← integral_map (f := fun v => f (x + v)) m.aemeasurable mf.aestronglyMeasurable,
      hμ.stable t s ht hs, integral_map m'.aemeasurable mf.aestronglyMeasurable]
  have h2 : Integrable (fun p : (κ → ℝ) × (κ → ℝ) => f (x + (t • p.1 + s • p.2))) (μ.prod μ) :=
    Integrable.of_bound (mf.comp m).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun _ => hB _)
  rw [integral_prod _ h2] at h1
  simpa only [avg, add_assoc] using h1

/-- Iteration of a one-step inequality. -/
theorem iterate_step (hμ : StepLaw μ) {J : Type*} {𝒞 : (J → (κ → ℝ) → ℝ) → Prop}
    {N : (J → ℝ) → ℝ} {ε s : ℝ} (hs : 0 ≤ s)
    (hm : ∀ f, 𝒞 f → ∀ j, Measurable (f j) ∧ ∃ B, ∀ x, |f j x| ≤ B)
    (hN : ∀ f, 𝒞 f → Measurable (fun x => N fun j => f j x) ∧ ∃ B, ∀ x, |N fun j => f j x| ≤ B)
    (havg : ∀ f, 𝒞 f → 𝒞 fun j => avg μ s (f j))
    (hstep : ∀ f, 𝒞 f → ∀ x,
      avg μ s (fun x => N fun j => f j x) x ≤ Real.exp ε * N fun j => avg μ s (f j) x) (m : ℕ) :
    ∀ f, 𝒞 f → ∀ x, avg μ (√m * s) (fun x => N fun j => f j x) x ≤
      Real.exp (m * ε) * N fun j => avg μ (√m * s) (f j) x := by
  have := hμ.prob
  induction m with
  | zero => intro f _ x; simp [avg_zero_step]
  | succ m ih =>
    intro f hf x
    have hr : √((√m * s) ^ 2 + s ^ 2) = √((m + 1 : ℕ) : ℝ) * s := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
        show (m : ℝ) * s ^ 2 + s ^ 2 = ((m + 1 : ℕ) : ℝ) * s ^ 2 by push_cast; ring,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hs]
    have h0 : 0 ≤ √(m : ℝ) * s := by positivity
    obtain ⟨n1, B, n2⟩ := hN f hf
    obtain ⟨n3, B', n4⟩ := hN _ (havg f hf)
    have e : ∀ j, avg μ (√((m + 1 : ℕ) : ℝ) * s) (f j) = avg μ (√m * s) (avg μ s (f j)) := by
      intro j
      obtain ⟨a, B, b⟩ := hm f hf j
      rw [avg_avg hμ a b h0 hs, hr]
    simp only [e]
    rw [← hr, ← avg_avg hμ n1 n2 h0 hs]
    calc avg μ (√m * s) (avg μ s fun x => N fun j => f j x) x
        ≤ avg μ (√m * s) (fun x => Real.exp ε * N fun j => avg μ s (f j) x) x :=
          avg_mono (measurable_avg n1 s) (n3.const_mul _) (abs_avg_le n2 s)
            (B' := Real.exp ε * B') (fun x => by
              rw [abs_mul, abs_of_pos (Real.exp_pos ε)]
              exact mul_le_mul_of_nonneg_left (n4 x) (Real.exp_pos ε).le) (hstep f hf) _ _
      _ = Real.exp ε * avg μ (√m * s) (fun x => N fun j => avg μ s (f j) x) x :=
          integral_const_mul _ _
      _ ≤ Real.exp ε * (Real.exp (m * ε) * N fun j => avg μ (√m * s) (avg μ s (f j)) x) :=
          mul_le_mul_of_nonneg_left (ih _ (havg f hf) x) (Real.exp_pos ε).le
      _ = _ := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- `f` has a bounded gradient `a` in the coordinates of `S`, with a quadratic error. -/
structure Smooth (S : Finset κ) (K : ℝ) (f : (κ → ℝ) → ℝ) (a : κ → (κ → ℝ) → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, |f x| ≤ K
  ameas : ∀ k, Measurable (a k)
  abound : ∀ k x, |a k x| ≤ K
  taylor : ∀ x v, |f (x + v) - f x - ∑ k ∈ S, a k x * v k| ≤ K * (∑ k ∈ S, |v k|) ^ 2

variable {S : Finset κ} {K : ℝ} {f : (κ → ℝ) → ℝ} {a : κ → (κ → ℝ) → ℝ}

theorem Smooth.nonneg (h : Smooth S K f a) : 0 ≤ K := (abs_nonneg _).trans (h.bound 0)

theorem Smooth.avg [IsProbabilityMeasure μ] (h : Smooth S K f a) (s : ℝ) :
    Smooth S K (avg μ s f) fun k => avg μ s (a k) where
  meas := measurable_avg h.meas s
  bound := abs_avg_le h.bound s
  ameas k := measurable_avg (h.ameas k) s
  abound k := abs_avg_le (h.abound k) s
  taylor x v := by
    have i1 := integrable_step (μ := μ) h.meas h.bound (x + v) s
    have i2 := integrable_step (μ := μ) h.meas h.bound x s
    have i3 : ∀ k ∈ S, Integrable (fun w => a k (x + s • w) * v k) μ := fun k _ =>
      (integrable_step (h.ameas k) (h.abound k) x s).mul_const _
    have e : GaussProduct.avg μ s f (x + v) - GaussProduct.avg μ s f x -
        ∑ k ∈ S, GaussProduct.avg μ s (a k) x * v k =
        ∫ w, (f (x + v + s • w) - f (x + s • w) - ∑ k ∈ S, a k (x + s • w) * v k) ∂μ := by
      have i4 : Integrable (fun w => f (x + v + s • w) - f (x + s • w)) μ := i1.sub i2
      rw [integral_sub i4 (integrable_finsetSum _ i3), integral_sub i1 i2,
        integral_finsetSum _ i3]
      simp only [integral_mul_const, GaussProduct.avg]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K * (∑ k ∈ S, |v k|) ^ 2)
      (Filter.Eventually.of_forall fun w => ?_)).trans (by simp)
    rw [Real.norm_eq_abs, add_right_comm]
    exact h.taylor _ _

/-- The bounds of one step: the increment is bounded, small, and close to its linear part. -/
theorem Smooth.step_bounds (h : Smooth S K f a) {s : ℝ} (hs : 0 ≤ s) (x v : κ → ℝ) :
    |f (x + s • v) - f x| ≤ 2 * K ∧
    |f (x + s • v) - f x| ≤ 2 * K * (s * ∑ k ∈ S, |v k|) ∧
    |s * ∑ k ∈ S, a k x * v k| ≤ K * (s * ∑ k ∈ S, |v k|) ∧
    |f (x + s • v) - f x - s * ∑ k ∈ S, a k x * v k| ≤ K * (s * ∑ k ∈ S, |v k|) ^ 2 := by
  have hK := h.nonneg
  set r := s * ∑ k ∈ S, |v k| with hr
  have hr0 : 0 ≤ r := mul_nonneg hs (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have b1 : |f (x + s • v) - f x| ≤ 2 * K := by
    have := abs_sub (f (x + s • v)) (f x)
    linarith [h.bound x, h.bound (x + s • v)]
  have b3 : |s * ∑ k ∈ S, a k x * v k| ≤ K * r := by
    rw [abs_mul, abs_of_nonneg hs, hr, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hs
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h.abound k x) (abs_nonneg _)
  have b4 : |f (x + s • v) - f x - s * ∑ k ∈ S, a k x * v k| ≤ K * r ^ 2 := by
    have := h.taylor x (s • v)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs, ← Finset.mul_sum,
      mul_left_comm _ s] at this
    exact this
  refine ⟨b1, ?_, b3, b4⟩
  rcases le_total r 1 with h1 | h1
  · have b5 : |f (x + s • v) - f x| ≤ K * r ^ 2 + K * r := by
      have := abs_add_le (f (x + s • v) - f x - s * ∑ k ∈ S, a k x * v k)
        (s * ∑ k ∈ S, a k x * v k)
      rw [sub_add_cancel] at this
      linarith
    nlinarith [mul_nonneg hK hr0, mul_nonneg (mul_nonneg hK hr0) (sub_nonneg.2 h1)]
  · nlinarith

variable (hμ : StepLaw μ)
include hμ

theorem StepLaw.memLp_sum (α : κ → ℝ) (S : Finset κ) :
    MemLp (fun v => ∑ k ∈ S, α k * v k) 3 μ :=
  memLp_finsetSum _ fun k _ => (hμ.mem k).const_mul _

theorem StepLaw.integrable_sum (α : κ → ℝ) (S : Finset κ) :
    Integrable (fun v => ∑ k ∈ S, α k * v k) μ := by
  have := hμ.prob
  exact (hμ.memLp_sum α S).integrable (by norm_num)

theorem StepLaw.integrable_sum_sq (α : κ → ℝ) (S : Finset κ) :
    Integrable (fun v => (∑ k ∈ S, α k * v k) ^ 2) μ := by
  have := hμ.prob
  exact ((hμ.memLp_sum α S).mono_exponent (p := 2) (by norm_num)).integrable_sq

theorem StepLaw.integral_sum (α : κ → ℝ) (S : Finset κ) :
    ∫ v, ∑ k ∈ S, α k * v k ∂μ = 0 := by
  have := hμ.prob
  rw [integral_finsetSum _ fun k _ => ((hμ.mem k).integrable (by norm_num)).const_mul _]
  simp [integral_const_mul, hμ.mean]

theorem StepLaw.memLp_abs (S : Finset κ) : MemLp (fun v : κ → ℝ => ∑ k ∈ S, |v k|) 3 μ :=
  memLp_finsetSum _ fun k _ => (hμ.mem k).abs

theorem StepLaw.integrable_cube (S : Finset κ) :
    Integrable (fun v : κ → ℝ => (∑ k ∈ S, |v k|) ^ 3) μ := by
  have := (hμ.memLp_abs S).integrable_norm_pow (p := 3) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun v => ?_)
  simp [abs_of_nonneg (Finset.sum_nonneg fun (k : κ) (_ : k ∈ S) => abs_nonneg (v k))]

theorem StepLaw.integrable_abs_sq (S : Finset κ) :
    Integrable (fun v : κ → ℝ => (∑ k ∈ S, |v k|) ^ 2) μ := by
  have := hμ.prob
  exact ((hμ.memLp_abs S).mono_exponent (p := 2) (by norm_num)).integrable_sq

end PlanarASD.GaussProduct
