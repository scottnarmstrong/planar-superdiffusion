module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Families of functions that are the partial derivatives of each other

Deterministic tool for Lemma 4.1. A family `Y l` of
continuous functions, `l` a list of directions, with
`Y l (x + v) - Y l x = ∫₀¹ ∑ i, v i * Y (i :: l) (x + s v) ds`, consists of smooth functions, and
the norm of the `j`-th derivative of `Y l` is at most `2 ^ j` times the largest `|Y (l' ++ l)|` with
`l'` of length `j`. Also the convergence of the Riemann sums of a continuous function. -/

public section

open MeasureTheory Filter Topology Set

namespace PlanarASD.Kernels

/-- The Riemann sums of a continuous function converge. -/
theorem tendsto_riemann {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun M : ℕ => ∑ i ∈ Finset.range (M + 1), (1 / ((M : ℝ) + 1)) * g (i / ((M : ℝ) + 1)))
      atTop (𝓝 (∫ s in (0 : ℝ)..1, g s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨M₀, fun M hM => ?_⟩
  set r : ℝ := 1 / ((M : ℝ) + 1) with hr
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ := (one_div_le_one_div_of_le (by positivity)
    (by have : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
        linarith)).trans_lt hM₀
  have hr1 : ((M + 1 : ℕ) : ℝ) * r = 1 := by rw [hr]; push_cast; field_simp
  have hsum : ∫ s in (0 : ℝ)..1, g s =
      ∑ i ∈ Finset.range (M + 1), ∫ s in ((i : ℝ) * r)..(((i + 1 : ℕ) : ℝ) * r), g s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i : ℝ) * r)
      fun i _ => hg.intervalIntegrable _ _, hr1]
    simp
  have hterm : ∀ i ∈ Finset.range (M + 1), |r * g (i / ((M : ℝ) + 1)) -
      ∫ s in ((i : ℝ) * r)..(((i + 1 : ℕ) : ℝ) * r), g s| ≤ ε / 2 * r := by
    intro i hi
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      exact_mod_cast Finset.mem_range.1 hi
    have e : (i : ℝ) / ((M : ℝ) + 1) = i * r := by rw [hr]; ring
    have e1 : ((i + 1 : ℕ) : ℝ) * r = i * r + r := by push_cast; ring
    have hle : (i : ℝ) * r + r ≤ 1 := by
      rw [← e1, ← hr1]; gcongr
    have h0 : 0 ≤ (i : ℝ) * r := by positivity
    have e2 : r * g (i * r) - ∫ s in ((i : ℝ) * r)..(i * r + r), g s =
        ∫ s in ((i : ℝ) * r)..(i * r + r), (g (i * r) - g s) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _)]
      simp
    rw [e, e1, e2]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (f := fun s => g (i * r) - g s) (a := (i : ℝ) * r) (b := i * r + r) fun s hs => by
        rw [uIoc_of_le (by linarith)] at hs
        have := h (i * r) ⟨h0, by linarith⟩ s ⟨by linarith [hs.1], by linarith [hs.2]⟩
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
        rw [← dist_eq_norm]
        exact this.le
    rw [add_sub_cancel_left, abs_of_pos hr0] at h1
    exact h1
  rw [Real.dist_eq, hsum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i ∈ Finset.range (M + 1), ε / 2 * r :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = ε / 2 * (((M + 1 : ℕ) : ℝ) * r) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ < ε := by rw [hr1]; linarith

/-- The derivative made from the partial derivatives. -/
@[expose] noncomputable def jetDeriv (Y : List (Fin 2) → Plane → ℝ) (l : List (Fin 2))
    (x : Plane) : Plane →L[ℝ] ℝ :=
  ∑ i, Y (i :: l) x • (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)

variable {Y : List (Fin 2) → Plane → ℝ}

theorem jetDeriv_apply (l : List (Fin 2)) (x v : Plane) :
    jetDeriv Y l x v = ∑ i, v i * Y (i :: l) x := by
  simp [jetDeriv, mul_comm]

theorem continuous_jetDeriv (hc : ∀ l, Continuous (Y l)) (l : List (Fin 2)) :
    Continuous (jetDeriv Y l) :=
  continuous_finsetSum _ fun i _ => (hc (i :: l)).smul continuous_const

variable (hc : ∀ l, Continuous (Y l))
  (h : ∀ l x v, Y l (x + v) - Y l x = ∫ s in (0 : ℝ)..1, ∑ i, v i * Y (i :: l) (x + s • v))

include hc h

theorem hasFDerivAt_jet (l : List (Fin 2)) (x : Plane) :
    HasFDerivAt (Y l) (jetDeriv Y l x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (continuous_jetDeriv hc l).continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) hδ] with v hv
  rw [mem_ball_zero_iff] at hv
  have hF : Continuous fun s : ℝ => ∑ i, v i * Y (i :: l) (x + s • v) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((hc _).comp (by fun_prop))
  have e : Y l (x + v) - Y l x - jetDeriv Y l x v =
      ∫ s in (0 : ℝ)..1, (jetDeriv Y l (x + s • v) - jetDeriv Y l x) v := by
    have e1 : ∀ s : ℝ, (jetDeriv Y l (x + s • v) - jetDeriv Y l x) v =
        (∑ i, v i * Y (i :: l) (x + s • v)) - jetDeriv Y l x v := fun s => by
      rw [sub_apply, jetDeriv_apply l (x + s • v)]
    simp only [e1]
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) intervalIntegrable_const, h]
    simp
  rw [e]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖v‖)
    (f := fun s => (jetDeriv Y l (x + s • v) - jetDeriv Y l x) v) (a := (0 : ℝ)) (b := 1)
    fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← dist_eq_norm]
      refine (hball ?_).le
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hv
  simpa using h1

theorem fderiv_jet (l : List (Fin 2)) : fderiv ℝ (Y l) = jetDeriv Y l :=
  funext fun x => (hasFDerivAt_jet hc h l x).fderiv

theorem contDiff_jet (j : ℕ) : ∀ l, ContDiff ℝ j (Y l) := by
  induction j with
  | zero => exact fun l => contDiff_zero.2 (hc l)
  | succ j ih =>
    intro l
    push_cast
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_jet hc h l x).differentiableAt, by simp, ?_⟩
    rw [fderiv_jet hc h l]
    exact ContDiff.sum fun i _ => (ih (i :: l)).smul contDiff_const

theorem norm_iteratedFDeriv_jet_le (j : ℕ) : ∀ (l : List (Fin 2)) (x : Plane) (B : ℝ),
    (∀ l' : List (Fin 2), l'.length = j → |Y (l' ++ l) x| ≤ B) →
      ‖iteratedFDeriv ℝ j (Y l) x‖ ≤ 2 ^ j * B := by
  induction j with
  | zero =>
    intro l x B hB
    simpa using hB [] rfl
  | succ j ih =>
    intro l x B hB
    rw [← norm_iteratedFDeriv_fderiv, fderiv_jet hc h l]
    have hcd : ∀ i : Fin 2, ContDiff ℝ j fun z : Plane =>
        Y (i :: l) z • (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) := fun i =>
      (contDiff_jet hc h j (i :: l)).smul contDiff_const
    have e : iteratedFDeriv ℝ j (jetDeriv Y l) x = ∑ i, iteratedFDeriv ℝ j
        (fun z : Plane => Y (i :: l) z • (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)) x :=
      iteratedFDeriv_fun_sum_apply fun i _ => (hcd i).contDiffAt
    rw [e]
    have hi : ∀ i : Fin 2, ‖iteratedFDeriv ℝ j
        (fun z : Plane => Y (i :: l) z • (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)) x‖ ≤
          2 ^ j * B := fun i => by
      have hB' := ih (i :: l) x B fun l' hl' => by
        simpa using hB (l' ++ [i]) (by simp [hl'])
      refine le_trans (ContinuousLinearMap.norm_iteratedFDeriv_comp_left
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.proj i : Plane →L[ℝ] ℝ))
        (contDiff_jet hc h j (i :: l)).contDiffAt le_rfl) ?_
      rw [ContinuousLinearMap.norm_toSpanSingleton]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hB'
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact PiLp.norm_apply_le v i
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_))
    simp; ring

end PlanarASD.Kernels
