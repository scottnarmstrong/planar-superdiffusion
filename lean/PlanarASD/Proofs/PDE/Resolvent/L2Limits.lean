module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Limits in `L²` written with `eLpNorm`

Tool for the Dirichlet problem (§12.1): products of two sequences that converge in `L²` have
convergent integrals, and dominated convergence in `L²`. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.Resolvent

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℝ E]

/-- The scalar product of two functions of `L²` is integrable. -/
theorem integrable_inner_of_memLp {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- The scalar product of `L²` as an integral. -/
theorem inner_toLp_eq {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, ⟪f x, g x⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- If `f n → f` and `g n → g` in `L²`, then `∫ ⟪f n, g n⟫ → ∫ ⟪f, g⟫`. -/
theorem tendsto_integral_inner {f : ℕ → α → E} {f' : α → E} {g : ℕ → α → E} {g' : α → E}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf' : MemLp f' 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hg' : MemLp g' 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (fun x => f n x - f' x) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => g n x - g' x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪f n x, g n x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪f' x, g' x⟫ ∂μ)) := by
  have t1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f' hf').2 h1
  have t2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g' hg').2 h2
  have t := t1.inner (𝕜 := ℝ) t2
  simp only [inner_toLp_eq] at t
  exact t

/-- The same with a fixed second factor. -/
theorem tendsto_integral_inner_left {f : ℕ → α → E} {f' g : α → E}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf' : MemLp f' 2 μ) (hg : MemLp g 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (fun x => f n x - f' x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪f n x, g x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪f' x, g x⟫ ∂μ)) :=
  tendsto_integral_inner (g := fun _ => g) hf hf' (fun _ => hg) hg h1 (by simp)

/-- The product of two real functions of `L²` is integrable. -/
theorem integrable_mul_of_memLp {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := by
  simpa [mul_comm] using integrable_inner_of_memLp hf hg

/-- `∫ f n * g n → ∫ f * g` for real functions that converge in `L²`. -/
theorem tendsto_integral_mul {f : ℕ → α → ℝ} {f' : α → ℝ} {g : ℕ → α → ℝ} {g' : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf' : MemLp f' 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hg' : MemLp g' 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (fun x => f n x - f' x) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => g n x - g' x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, f' x * g' x ∂μ)) := by
  simpa [mul_comm] using tendsto_integral_inner hf hf' hg hg' h1 h2

/-- Dominated convergence in `L²`. -/
theorem tendsto_eLpNorm_of_dominated {f : ℕ → α → F} {b : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hb : MemLp b 2 μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have key : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖b x‖ₑ ^ (2 : ℝ))
      (fun n => (hf n).enorm.pow_const _) (fun n => ?_) ?_ ?_
    · filter_upwards [hle n] with x hx
      gcongr
      exact enorm_le_iff_norm_le.2 (hx.trans (le_abs_self _))
    · have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by simp) (by simp) hb
      simpa using this.ne
    · filter_upwards [hlim] with x hx
      have := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp hx.enorm
      simpa [Function.comp_def] using this
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _ |>.comp key
  simp only [lintegral_zero] at h2
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine h2.congr fun n => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) (hf n)]
  simp

/-- A sequence that converges in `L²` has a subsequence that converges almost everywhere. -/
theorem exists_subseq_tendsto_ae {f : ℕ → α → F} {f' : α → F}
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f' x) 2 μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f (ns n) x) atTop (𝓝 (f' x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by simp) h).exists_seq_tendsto_ae

end PlanarASD.Resolvent
