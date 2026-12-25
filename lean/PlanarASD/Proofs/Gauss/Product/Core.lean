module

public import PlanarASD.Proofs.Gauss.Product.Average
public import PlanarASD.Proofs.Gauss.Product.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field

/-! # The finite-dimensional cases of Lemma 4.7 and Lemma 4.8

For smooth functions of finitely many Gaussian variables we prove `E ∏ (f i) ^ p ≤ ∏ (E f i) ^ p`
and `E exp (c f) ≤ exp (c² σ² / 2 + c E f)`. Both inequalities hold for one step of size `s` up to a
factor `exp (C s³)`, and `s⁻²` steps give the claim. -/

public section

open MeasureTheory Filter Topology

namespace PlanarASD.GaussProduct

variable {κ : Type*} {μ : Measure (κ → ℝ)} {S : Finset κ} {K : ℝ}

/-- The error term disappears for small steps. -/
theorem le_of_steps {A B D C : ℝ}
    (h : ∀ m : ℕ, 0 < m → A ≤ Real.exp (m * (D * (√m)⁻¹ ^ 2 + C * (√m)⁻¹ ^ 3)) * B) :
    A ≤ Real.exp D * B := by
  have h1 : Tendsto (fun m : ℕ => (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h2 : Tendsto (fun m : ℕ => Real.exp (D + C * (√(m : ℝ))⁻¹) * B) atTop
      (𝓝 (Real.exp (D + C * 0) * B)) :=
    ((Real.continuous_exp.tendsto _).comp ((h1.const_mul C).const_add D)).mul_const B
  rw [mul_zero, add_zero] at h2
  refine ge_of_tendsto h2 (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have e : (m : ℝ) * (D * (√m)⁻¹ ^ 2 + C * (√m)⁻¹ ^ 3) = D + C * (√m)⁻¹ := by
    have : (m : ℝ) * (√(m : ℝ))⁻¹ ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt hm0.le, mul_inv_cancel₀ hm0.ne']
    linear_combination (D + C * (√(m : ℝ))⁻¹) * this
  rw [← e]
  exact h m hm

/-- One step for the exponential. -/
theorem exp_step (hμ : StepLaw μ) {f : (κ → ℝ) → ℝ} {a : κ → (κ → ℝ) → ℝ} (hf : Smooth S K f a)
    {V : ℝ} (x : κ → ℝ) (hV : ∫ v, (∑ k ∈ S, a k x * v k) ^ 2 ∂μ ≤ V) (c : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    let M := 2 * |c| * K
    avg μ s (fun y => Real.exp (c * f y)) x ≤
      Real.exp (c ^ 2 * V / 2 * s ^ 2 +
        (M ^ 3 * Real.exp M + M ^ 2) * (∫ v, (∑ k ∈ S, |v k|) ^ 3 ∂μ) * s ^ 3) *
        Real.exp (c * avg μ s f x) := by
  intro M
  have := hμ.prob
  have hK := hf.nonneg
  have hM : 0 ≤ M := by positivity
  set A := M ^ 3 * Real.exp M + M ^ 2
  set l : (κ → ℝ) → ℝ := fun v => ∑ k ∈ S, a k x * v k with hl
  have pt : ∀ v, Real.exp (c * (f (x + s • v) - f x)) ≤ 1 + c * (f (x + s • v) - f x) +
      c ^ 2 * s ^ 2 / 2 * (l v) ^ 2 + A * s ^ 3 * (∑ k ∈ S, |v k|) ^ 3 := by
    intro v
    obtain ⟨b1, b2, b3, b4⟩ := hf.step_bounds hs x v
    have hc := abs_nonneg c
    have hr : 0 ≤ s * ∑ k ∈ S, |v k| :=
      mul_nonneg hs (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have := exp_le_of_close (M := M) (r := s * ∑ k ∈ S, |v k|)
      (U := c * (f (x + s • v) - f x)) (L := c * (s * l v)) hM hr
      (by rw [abs_mul]; nlinarith) (by rw [abs_mul]; nlinarith)
      (by rw [abs_mul]; nlinarith [mul_nonneg (mul_nonneg hc hK) hr])
      (by
        rw [← mul_sub, abs_mul]
        nlinarith [mul_nonneg (mul_nonneg hc hK) (sq_nonneg (s * ∑ k ∈ S, |v k|))])
    refine this.trans (le_of_eq ?_)
    ring
  have i1 : Integrable (fun v => f (x + s • v)) μ := integrable_step hf.meas hf.bound x s
  have i2 : Integrable (fun v => c * (f (x + s • v) - f x)) μ :=
    (i1.sub (integrable_const _)).const_mul c
  have i3 := (hμ.integrable_sum_sq (fun k => a k x) S).const_mul (c ^ 2 * s ^ 2 / 2)
  have i4 := (hμ.integrable_cube S).const_mul (A * s ^ 3)
  have i5 : Integrable (fun v => 1 + c * (f (x + s • v) - f x)) μ := (integrable_const 1).add i2
  have i6 : Integrable (fun v => 1 + c * (f (x + s • v) - f x) + c ^ 2 * s ^ 2 / 2 * (l v) ^ 2) μ :=
    i5.add i3
  have b0 : ∀ y, |Real.exp (c * f y)| ≤ Real.exp (|c| * K) := fun y => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf.bound y) (abs_nonneg _)
  have m0 : Measurable fun y => Real.exp (c * f y) := Real.measurable_exp.comp (hf.meas.const_mul c)
  have i0 : Integrable (fun v => Real.exp (c * (f (x + s • v) - f x))) μ := by
    refine ((integrable_step m0 b0 x s).const_mul (Real.exp (-(c * f x)))).congr
      (Eventually.of_forall fun v => ?_)
    simp only [← Real.exp_add]; congr 1; ring
  have key : ∫ v, Real.exp (c * (f (x + s • v) - f x)) ∂μ ≤ 1 + c * (avg μ s f x - f x) +
      c ^ 2 * s ^ 2 / 2 * ∫ v, (l v) ^ 2 ∂μ + A * s ^ 3 * ∫ v, (∑ k ∈ S, |v k|) ^ 3 ∂μ := by
    refine (integral_mono i0 (i6.add i4) pt).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add i6 i4, integral_add i5 i3, integral_add (integrable_const 1) i2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub i1 (integrable_const _)]
    simp [avg, hl]
  have e : avg μ s (fun y => Real.exp (c * f y)) x =
      Real.exp (c * f x) * ∫ v, Real.exp (c * (f (x + s • v) - f x)) ∂μ := by
    rw [← integral_const_mul, avg]
    congr 1; funext v; rw [← Real.exp_add]; congr 1; ring
  rw [e, ← Real.exp_add]
  calc _ ≤ Real.exp (c * f x) * Real.exp (c * (avg μ s f x - f x) + (c ^ 2 * V / 2 * s ^ 2 +
        A * (∫ v, (∑ k ∈ S, |v k|) ^ 3 ∂μ) * s ^ 3)) := by
        gcongr
        refine (key.trans ?_).trans (Real.add_one_le_exp _)
        have : c ^ 2 * s ^ 2 / 2 * ∫ v, (l v) ^ 2 ∂μ ≤ c ^ 2 * s ^ 2 / 2 * V := by gcongr
        linarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The finite-dimensional case of Lemma 4.8: the exponential moment, with the sharp constant. -/
theorem exp_core (hμ : StepLaw μ) {f : (κ → ℝ) → ℝ} {a : κ → (κ → ℝ) → ℝ} (hf : Smooth S K f a)
    {σ : ℝ}
    (hlip : ∀ x (b : κ → ℝ), |∑ k ∈ S, a k x * b k| ≤ σ * √(∑ k ∈ S, b k ^ 2))
    (hvar : ∀ α : κ → ℝ, ∫ v, (∑ k ∈ S, α k * v k) ^ 2 ∂μ ≤ ∑ k ∈ S, α k ^ 2) (c : ℝ) :
    ∫ v, Real.exp (c * f v) ∂μ ≤ Real.exp (c ^ 2 * σ ^ 2 / 2) * Real.exp (c * ∫ v, f v ∂μ) := by
  have := hμ.prob
  let 𝒞 : (Unit → (κ → ℝ) → ℝ) → Prop := fun g => ∃ a : κ → (κ → ℝ) → ℝ, Smooth S K (g ()) a ∧
    ∀ x (b : κ → ℝ), |∑ k ∈ S, a k x * b k| ≤ σ * √(∑ k ∈ S, b k ^ 2)
  set M := 2 * |c| * K with hM
  set C := (M ^ 3 * Real.exp M + M ^ 2) * (∫ v, (∑ k ∈ S, |v k|) ^ 3 ∂μ) with hC
  refine le_of_steps (C := C) fun m hm => ?_
  have hm0 : (0 : ℝ) < √m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  set s : ℝ := (√(m : ℝ))⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have h := iterate_step hμ (𝒞 := 𝒞) (N := fun y => Real.exp (c * y ()))
    (ε := c ^ 2 * σ ^ 2 / 2 * s ^ 2 + C * s ^ 3) hs0
    (fun g ⟨a, h1, _⟩ j => ⟨h1.meas, K, h1.bound⟩) ?_ ?_ ?_ m (fun _ => f) ⟨a, hf, hlip⟩ 0
  · rw [mul_inv_cancel₀ hm0.ne'] at h
    simpa [avg] using h
  · rintro g ⟨a, h1, _⟩
    refine ⟨Real.measurable_exp.comp (h1.meas.const_mul c), Real.exp (|c| * K), fun x => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1.bound x) (abs_nonneg _)
  · rintro g ⟨a, h1, h2⟩
    refine ⟨_, h1.avg s, fun x b => ?_⟩
    have i3 : ∀ k ∈ S, Integrable (fun w => a k (x + s • w) * b k) μ := fun k _ =>
      (integrable_step (h1.ameas k) (h1.abound k) x s).mul_const _
    have e : ∑ k ∈ S, avg μ s (a k) x * b k = ∫ w, ∑ k ∈ S, a k (x + s • w) * b k ∂μ := by
      rw [integral_finsetSum _ i3]; simp only [integral_mul_const, avg]
    rw [e, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun w => h2 _ b)).trans (by simp)
  · rintro g ⟨a, h1, h2⟩ x
    refine exp_step hμ h1 x ((hvar _).trans ?_) c hs0
    have h3 := (le_abs_self _).trans (h2 x fun k => a k x)
    simp only [← sq] at h3
    have h4 : 0 ≤ ∑ k ∈ S, a k x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h5 := Real.sq_sqrt h4
    have h6 := Real.sqrt_nonneg (∑ k ∈ S, a k x ^ 2)
    set q := √(∑ k ∈ S, a k x ^ 2)
    rw [← h5] at h3 ⊢
    rcases h6.eq_or_lt with h7 | h7
    · rw [← h7]; simpa using sq_nonneg σ
    · have : q ≤ σ := by nlinarith
      gcongr

variable {ι : Type*} [Fintype ι]

/-- One step for the product. -/
theorem prod_step (hμ : StepLaw μ) {f : ι → (κ → ℝ) → ℝ} {a : ι → κ → (κ → ℝ) → ℝ}
    (hf : ∀ i, Smooth S K (f i) (a i)) {c p : ℝ} (hc : 0 < c) (hcK : c ≤ K)
    (hcf : ∀ i x, c ≤ f i x) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : κ → ℝ)
    (hC : ∀ b : ι → ℝ, p * ∫ v, (∑ i, b i * ∑ k ∈ S, a i k x * v k) ^ 2 ∂μ ≤
      ∑ i, ∫ v, (b i * ∑ k ∈ S, a i k x * v k) ^ 2 ∂μ)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    avg μ s (fun y => ∏ i, f i y ^ p) x ≤
      Real.exp ((prodConst (Fintype.card ι) (c / K) (2 * K / c) *
          (∫ v, (∑ k ∈ S, |v k|) ^ 3 ∂μ) + Fintype.card ι *
          ((2 * K / c * ∫ v, (∑ k ∈ S, |v k|) ^ 2 ∂μ) ^ 2 / (c / K))) * s ^ 3) *
        ∏ i, avg μ s (f i) x ^ p := by
  have := hμ.prob
  have hK : 0 < K := hc.trans_le hcK
  set δ := c / K with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one hK).2 hcK
  set M := 2 * K / c with hM
  have hM0 : 0 ≤ M := by positivity
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set A := prodConst (Fintype.card ι) δ M with hA
  have hA0 : 0 ≤ A := prodConst_nonneg _ hδ0 hM0
  set m2 := ∫ v, (∑ k ∈ S, |v k|) ^ 2 ∂μ with hm2
  set m3 := ∫ v, (∑ k ∈ S, |v k|) ^ 3 ∂μ with hm3
  have hm2' : 0 ≤ m2 := integral_nonneg fun _ => sq_nonneg _
  have ht : ∀ i, 0 < f i x := fun i => hc.trans_le (hcf i x)
  let z : ι → (κ → ℝ) → ℝ := fun i v => (f i (x + s • v) - f i x) / f i x
  let l : ι → (κ → ℝ) → ℝ := fun i v => s * (∑ k ∈ S, a i k x * v k) / f i x
  have dv : ∀ i u B, 0 ≤ B → |u| ≤ B → |u / f i x| ≤ B / c := fun i u B hB hu => by
    rw [abs_div, abs_of_pos (ht i)]; exact div_le_div₀ hB hu hc (hcf i x)
  have z1 : ∀ i v, 1 + z i v = f i (x + s • v) / f i x := fun i v => by
    have := (ht i).ne'
    simp only [z]; field_simp; ring
  have ge1 : ∀ i y, δ ≤ f i y / f i x := fun i y =>
    div_le_div₀ (hc.le.trans (hcf i y)) (hcf i y) (ht i) ((le_abs_self _).trans ((hf i).bound x))
  have pt : ∀ v, ∏ i, (1 + z i v) ^ p ≤ 1 + p * ∑ i, z i v +
      (p ^ 2 * (∑ i, l i v) ^ 2 - p * ∑ i, l i v ^ 2) / 2 +
      A * s ^ 3 * (∑ k ∈ S, |v k|) ^ 3 := by
    intro v
    have hr : 0 ≤ s * ∑ k ∈ S, |v k| :=
      mul_nonneg hs (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have := prod_rpow_le (r := s * ∑ k ∈ S, |v k|) (z := fun i => z i v) (l := fun i => l i v)
      hp hp1 hδ0 hδ1 hM0 hr (fun i => by rw [z1]; exact ge1 i _)
      (fun i => dv i _ _ (by positivity) ((hf i).step_bounds hs x v).1)
      (fun i => (dv i _ _ (by positivity) ((hf i).step_bounds hs x v).2.1).trans
        (le_of_eq (by rw [hM]; ring)))
      (fun i => (dv i _ _ (by positivity) ((hf i).step_bounds hs x v).2.2.1).trans (by
        rw [hM, div_mul_eq_mul_div]; gcongr; linarith))
      (fun i => by
        rw [← sub_div]
        refine (dv i _ _ (by positivity) ((hf i).step_bounds hs x v).2.2.2).trans ?_
        rw [hM, div_mul_eq_mul_div]; gcongr; linarith)
    refine this.trans (le_of_eq ?_)
    ring
  have iz : ∀ i, Integrable (z i) μ := fun i =>
    ((integrable_step (hf i).meas (hf i).bound x s).sub (integrable_const _)).div_const _
  let α : ι → κ → ℝ := fun i k => s / f i x * a i k x
  have lα : ∀ i v, l i v = ∑ k ∈ S, α i k * v k := fun i v => by
    simp only [l, α, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have il : ∀ i, Integrable (l i) μ := fun i => by
    simpa only [← lα] using hμ.integrable_sum (α i) S
  have il0 : ∀ i, ∫ v, l i v ∂μ = 0 := fun i => by
    simpa only [← lα] using hμ.integral_sum (α i) S
  have il2 : ∀ i, Integrable (fun v => l i v ^ 2) μ := fun i => by
    simpa only [← lα] using hμ.integrable_sum_sq (α i) S
  have isl : Integrable (fun v => (∑ i, l i v) ^ 2) μ := by
    have h := hμ.integrable_sum_sq (fun k => ∑ i, α i k) S
    refine h.congr (Eventually.of_forall fun v => ?_)
    simp only [lα, Finset.sum_mul]
    rw [Finset.sum_comm]
  have i1 : Integrable (fun v => 1 + p * ∑ i, z i v) μ :=
    (integrable_const _).add ((integrable_finsetSum _ fun i _ => iz i).const_mul p)
  have i2 : Integrable (fun v => (p ^ 2 * (∑ i, l i v) ^ 2 - p * ∑ i, l i v ^ 2) / 2) μ :=
    ((isl.const_mul _).sub ((integrable_finsetSum _ fun i _ => il2 i).const_mul p)).div_const _
  have i3 := (hμ.integrable_cube S).const_mul (A * s ^ 3)
  have i12 : Integrable (fun v => 1 + p * ∑ i, z i v +
      (p ^ 2 * (∑ i, l i v) ^ 2 - p * ∑ i, l i v ^ 2) / 2) μ := i1.add i2
  have mf : Measurable fun y => ∏ i, f i y ^ p :=
    Finset.measurable_fun_prod _ fun i _ => (hf i).meas.pow_const p
  have bf : ∀ y, |∏ i, f i y ^ p| ≤ ∏ _i : ι, K ^ p := fun y => by
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    have h0 : 0 ≤ f i y := hc.le.trans (hcf i y)
    rw [abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_rpow h0 ((le_abs_self _).trans ((hf i).bound y)) hp
  have ef : ∀ v, ∏ i, f i (x + s • v) ^ p = (∏ i, f i x ^ p) * ∏ i, (1 + z i v) ^ p := fun v => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.mul_rpow (ht i).le (by rw [z1]; exact hδ0.le.trans (ge1 i _)), z1,
      mul_div_cancel₀ _ (ht i).ne']
  have hT : 0 < ∏ i, f i x ^ p := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i) p
  have ip : Integrable (fun v => ∏ i, (1 + z i v) ^ p) μ := by
    refine ((integrable_step mf bf x s).const_mul (∏ i, f i x ^ p)⁻¹).congr
      (Eventually.of_forall fun v => ?_)
    simp only [ef]
    rw [inv_mul_cancel_left₀ hT.ne']
  let Z : ι → ℝ := fun i => ∫ v, z i v ∂μ
  have Z1 : ∀ i, 1 + Z i = avg μ s (f i) x / f i x := fun i => by
    have := (ht i).ne'
    have e : Z i = (avg μ s (f i) x - f i x) / f i x := by
      simp only [Z, z]
      rw [integral_div, integral_sub (integrable_step (hf i).meas (hf i).bound x s)
        (integrable_const _)]
      simp [avg]
    rw [e]; field_simp; ring
  have neg : ∫ v, (p ^ 2 * (∑ i, l i v) ^ 2 - p * ∑ i, l i v ^ 2) / 2 ∂μ ≤ 0 := by
    rw [integral_div, integral_sub (isl.const_mul _)
      ((integrable_finsetSum _ fun i _ => il2 i).const_mul p), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i _ => il2 i]
    have h := hC fun i => s / f i x
    have e : ∀ i v, s / f i x * ∑ k ∈ S, a i k x * v k = l i v := fun i v => by
      simp only [l]; ring
    simp only [e] at h
    nlinarith [mul_le_mul_of_nonneg_left h hp]
  have up : ∫ v, ∏ i, (1 + z i v) ^ p ∂μ ≤ 1 + p * ∑ i, Z i + A * m3 * s ^ 3 := by
    refine (integral_mono ip (i12.add i3) pt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i12 i3, integral_add i1 i2, integral_add (integrable_const 1)
      ((integrable_finsetSum _ fun i _ => iz i).const_mul p), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i _ => iz i]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have Zb : ∀ i, |Z i| ≤ M * m2 * s ^ 2 := by
    intro i
    have e : Z i = ∫ v, (z i v - l i v) ∂μ := by
      rw [integral_sub (iz i) (il i), il0, sub_zero]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hμ.integrable_abs_sq S).const_mul (M * s ^ 2))
      (Eventually.of_forall fun v => ?_)).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs, ← sub_div]
      refine (dv i _ _ (by positivity) ((hf i).step_bounds hs x v).2.2.2).trans ?_
      have h1 : 0 ≤ K * (s * ∑ k ∈ S, |v k|) ^ 2 / c := by positivity
      have h2 : M * s ^ 2 * (∑ k ∈ S, |v k|) ^ 2 = 2 * (K * (s * ∑ k ∈ S, |v k|) ^ 2 / c) := by
        rw [hM]; ring
      rw [h2]; linarith
    · rw [integral_const_mul]; ring
  have low : p * ∑ i, Z i - n * ((M * m2) ^ 2 / δ) * s ^ 3 ≤ ∑ i, p * Real.log (1 + Z i) := by
    have h : ∀ i, Z i - (M * m2) ^ 2 / δ * s ^ 3 ≤ Real.log (1 + Z i) := by
      intro i
      have h1 := le_log_one_add hδ0 (z := Z i) (by
        rw [Z1]
        exact div_le_div₀ (hc.le.trans (le_avg (hf i).meas (hf i).bound (hcf i) s x))
          (le_avg (hf i).meas (hf i).bound (hcf i) s x) (ht i)
          ((le_abs_self _).trans ((hf i).bound x)))
      have h2 : Z i ^ 2 ≤ (M * m2) ^ 2 * s ^ 3 := by
        calc Z i ^ 2 = |Z i| ^ 2 := (sq_abs _).symm
          _ ≤ (M * m2 * s ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Zb i) 2
          _ = (M * m2) ^ 2 * (s ^ 3 * s) := by ring
          _ ≤ _ := by gcongr; exact mul_le_of_le_one_right (by positivity) hs1
      have h3 : Z i ^ 2 / δ ≤ (M * m2) ^ 2 / δ * s ^ 3 := by
        rw [div_mul_eq_mul_div]; gcongr
      linarith
    rw [← Finset.mul_sum]
    have h1 : ∑ i, Z i - n * ((M * m2) ^ 2 / δ * s ^ 3) ≤ ∑ i, Real.log (1 + Z i) := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => h i)
      rw [Finset.sum_sub_distrib]; simp [hn]
    have h2 : 0 ≤ n * ((M * m2) ^ 2 / δ * s ^ 3) := by positivity
    have h3 := mul_le_of_le_one_left h2 hp1
    have h4 := mul_le_mul_of_nonneg_left h1 hp
    nlinarith
  have hZ : ∀ i, 0 < 1 + Z i := fun i => by
    rw [Z1]; exact div_pos (hc.trans_le (le_avg (hf i).meas (hf i).bound (hcf i) s x)) (ht i)
  have fin : ∏ i, avg μ s (f i) x ^ p =
      (∏ i, f i x ^ p) * Real.exp (∑ i, p * Real.log (1 + Z i)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm p, ← Real.rpow_def_of_pos (hZ i), ← Real.mul_rpow (ht i).le (hZ i).le, Z1,
      mul_div_cancel₀ _ (ht i).ne']
  rw [fin, avg]
  simp only [ef]
  rw [integral_const_mul, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ((up.trans ?_).trans (Real.add_one_le_exp _)) hT.le
  linarith

/-- The finite-dimensional case of Lemma 4.7. The functions `f i` depend on the coordinates in
`𝒢 i`. -/
theorem prod_core (hμ : StepLaw μ) {f : ι → (κ → ℝ) → ℝ} {a : ι → κ → (κ → ℝ) → ℝ}
    (hf : ∀ i, Smooth S K (f i) (a i)) {c p : ℝ} (hc : 0 < c) (hcK : c ≤ K)
    (hcf : ∀ i x, c ≤ f i x) (hp : 0 ≤ p) (hp1 : p ≤ 1) {𝒢 : ι → Set κ}
    (ha : ∀ i, ∀ k ∉ 𝒢 i, ∀ x, a i k x = 0)
    (hC : ∀ α : ι → κ → ℝ, (∀ i, ∀ k ∉ 𝒢 i, α i k = 0) →
      p * ∫ v, (∑ i, ∑ k ∈ S, α i k * v k) ^ 2 ∂μ ≤ ∑ i, ∫ v, (∑ k ∈ S, α i k * v k) ^ 2 ∂μ) :
    ∫ v, ∏ i, f i v ^ p ∂μ ≤ ∏ i, (∫ v, f i v ∂μ) ^ p := by
  have := hμ.prob
  let 𝒞 : (ι → (κ → ℝ) → ℝ) → Prop := fun g => ∃ a : ι → κ → (κ → ℝ) → ℝ,
    (∀ i, Smooth S K (g i) (a i)) ∧ (∀ i x, c ≤ g i x) ∧ ∀ i, ∀ k ∉ 𝒢 i, ∀ x, a i k x = 0
  set C := prodConst (Fintype.card ι) (c / K) (2 * K / c) *
          (∫ v, (∑ k ∈ S, |v k|) ^ 3 ∂μ) + Fintype.card ι *
          ((2 * K / c * ∫ v, (∑ k ∈ S, |v k|) ^ 2 ∂μ) ^ 2 / (c / K))
  suffices ∫ v, ∏ i, f i v ^ p ∂μ ≤ Real.exp 0 * ∏ i, (∫ v, f i v ∂μ) ^ p by simpa using this
  refine le_of_steps (C := C) fun m hm => ?_
  have hm0 : (0 : ℝ) < √m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hm1 : (1 : ℝ) ≤ √m := Real.one_le_sqrt.2 (by exact_mod_cast hm)
  set s : ℝ := (√(m : ℝ))⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have h := iterate_step hμ (𝒞 := 𝒞) (N := fun y => ∏ i, y i ^ p)
    (ε := 0 * s ^ 2 + C * s ^ 3) hs0
    (fun g ⟨a, h1, _⟩ j => ⟨(h1 j).meas, K, (h1 j).bound⟩) ?_ ?_ ?_ m f ⟨a, hf, hcf, ha⟩ 0
  · rw [mul_inv_cancel₀ hm0.ne'] at h
    simpa [avg] using h
  · rintro g ⟨a, h1, h2, _⟩
    refine ⟨Finset.measurable_fun_prod _ fun i _ => (h1 i).meas.pow_const p, ∏ _i : ι, K ^ p,
      fun y => ?_⟩
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    have h0 : 0 ≤ g i y := hc.le.trans (h2 i y)
    rw [abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_rpow h0 ((le_abs_self _).trans ((h1 i).bound y)) hp
  · rintro g ⟨a, h1, h2, h3⟩
    exact ⟨_, fun i => (h1 i).avg s, fun i x => le_avg (h1 i).meas (h1 i).bound (h2 i) s x,
      fun i k hk x => by simp [avg, h3 i k hk]⟩
  · rintro g ⟨a, h1, h2, h3⟩ x
    rw [zero_mul, zero_add]
    refine prod_step hμ h1 hc hcK h2 hp hp1 x (fun b => ?_) hs0 (inv_le_one_of_one_le₀ hm1)
    have := hC (fun i k => b i * a i k x) fun i k hk => by simp [h3 i k hk]
    simpa only [mul_assoc, ← Finset.mul_sum] using this

end PlanarASD.GaussProduct
