module

public import PlanarASD.Statements.Insertion.Disk
public import PlanarASD.Statements.Field.Shells
import PlanarASD.Proofs.Closing.Close1
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Field.AssemblyFields
import PlanarASD.Proofs.Field.Shells.SobolevTools
import PlanarASD.Proofs.Gauss.Kernels.HolderTail
import PlanarASD.Proofs.Gauss.Kernels.LongShells
import PlanarASD.Proofs.Gauss.Kernels.PartField
import PlanarASD.Proofs.Gauss.Product.Law
import PlanarASD.Proofs.Insertion.Sites.Diff
import PlanarASD.Proofs.Insertion.Sites.Fields
import PlanarASD.Proofs.Insertion.Sites.Move
import PlanarASD.Proofs.Insertion.Sites.PatternSet
import PlanarASD.Proofs.Insertion.Sites.ShellNorms
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The pattern (Lemma 10.6)

Proof of `Pattern.Stmt`. First the values at `±e₁` and the modulus of continuity give
`P[ψ - H ∈ 𝒫_r^κ] ≥ c₁/2`; then Fubini gives one smooth function `g₀` with
`P[Ψ + g₀ ∈ 𝒫_r^κ] ≥ c₁/(8A)`; then a shift of the short noise replaces `g₀` by `g`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD.Sites

/-! ## Tools -/

private theorem gaussianReal_le_volume (S : Set ℝ) : gaussianReal 0 1 S ≤ volume S := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply']
  refine (lintegral_mono fun x => ?_).trans_eq (setLIntegral_one S)
  rw [gaussianPDF]
  refine ENNReal.ofReal_le_one.2 ?_
  rw [gaussianPDFReal]
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi * (1 : ℝ≥0)) := by
    rw [NNReal.coe_one, mul_one, Real.one_le_sqrt]
    linarith [Real.two_le_pi]
  refine (mul_le_mul (inv_le_one_of_one_le₀ h1) (Real.exp_le_one_iff.2 ?_) (Real.exp_pos _).le
    zero_le_one).trans_eq (one_mul 1)
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

private theorem norm_iteratedFDeriv_comp_smul_le {F : Plane → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (a : ℝ) (j : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ j (fun y => F (a • y)) x‖ ≤ ‖iteratedFDeriv ℝ j F (a • x)‖ * |a| ^ j := by
  set L : Plane →L[ℝ] Plane := a • ContinuousLinearMap.id ℝ Plane with hL
  have e : (fun y => F (a • y)) = F ∘ L := rfl
  rw [e, L.iteratedFDeriv_comp_right hF x (WithTop.coe_le_coe.2 (le_top : (j : ℕ∞) ≤ ⊤))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun y => ?_
  rw [hL, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_eq_abs]

/-! ## The modulus of continuity at `±e₁` -/

private def modGood (κ δ : ℝ) : Set C(Plane, ℝ) :=
  {f | (∀ x ∈ Metric.closedBall e₁ κ, |f x - f e₁| ≤ δ) ∧
    ∀ x ∈ Metric.closedBall (-e₁) κ, |f x - f (-e₁)| ≤ δ}

private theorem isClosed_modGood (κ δ : ℝ) : IsClosed (modGood κ δ) := by
  have h : ∀ e : Plane, IsClosed {f : C(Plane, ℝ) |
      ∀ x ∈ Metric.closedBall e κ, |f x - f e| ≤ δ} := by
    intro e
    simp only [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    exact ((continuous_eval_const x).sub (continuous_eval_const e)).abs
  exact (h e₁).inter (h (-e₁))

/-- A radius `κ` such that a random continuous function varies little near `±e₁`, proof of Lemma
10.6. -/
private theorem exists_modulus {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} (hψ : Measurable ψ) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ κ < δ ∧ κ < 1 ∧
      P {ω | ψ ω ∉ modGood κ δ} ≤ ENNReal.ofReal ε := by
  set r : ℕ → ℝ := fun n => 1 / (n + 2) with hr
  set B : ℕ → Set Ω := fun n => {ω | ψ ω ∉ modGood (r n) δ} with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    (hψ (isClosed_modGood (r n) δ).measurableSet).compl
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have hanti : Antitone B := by
    intro a b hab ω hω hgood
    have hrab : r b ≤ r a := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    exact hω ⟨fun x hx => hgood.1 x (Metric.closedBall_subset_closedBall hrab hx),
      fun x hx => hgood.2 x (Metric.closedBall_subset_closedBall hrab hx)⟩
  have hinter : ⋂ n, B n = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    rw [mem_iInter] at hω
    have h : ∀ e : Plane, ∃ d > 0, ∀ x ∈ Metric.ball e d, |ψ ω x - ψ ω e| ≤ δ := by
      intro e
      obtain ⟨d, hd, h⟩ := Metric.continuous_iff.1 (ψ ω).continuous e δ hδ
      exact ⟨d, hd, fun x hx => (h x hx).le⟩
    obtain ⟨d₁, hd₁, h₁⟩ := h e₁
    obtain ⟨d₂, hd₂, h₂⟩ := h (-e₁)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hd₁ hd₂)
    have hrn : r n < min d₁ d₂ := by
      refine lt_of_le_of_lt ?_ hn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hω n ⟨fun x hx => h₁ x (Metric.closedBall_subset_ball
        (hrn.trans_le (min_le_left _ _)) hx),
      fun x hx => h₂ x (Metric.closedBall_subset_ball (hrn.trans_le (min_le_right _ _)) hx)⟩
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hBm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨min (r n) (min (δ / 2) (1 / 2)), lt_min (hr0 n) (lt_min (by linarith) (by norm_num)),
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)),
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)), ?_⟩
  have hn' : P (B n) ≤ ENNReal.ofReal ε := hn.le
  refine le_trans (measure_mono (t := B n) ?_) hn'
  intro ω hω hgood
  apply hω
  have hle : min (r n) (min (δ / 2) (1 / 2)) ≤ r n := min_le_left _ _
  exact ⟨fun x hx => hgood.1 x (Metric.closedBall_subset_closedBall hle hx),
    fun x hx => hgood.2 x (Metric.closedBall_subset_closedBall hle hx)⟩

/-! ## One smooth function -/

private theorem measurable_dilate (a : ℝ) :
    Measurable fun z : C(Plane, ℝ) => z.comp ⟨fun x : Plane => a • x, by fun_prop⟩ :=
  ContinuousMap.measurable_iff_eval.2 fun x => (continuous_eval_const (a • x)).measurable

/-- `z(5 ·)` has a `diffNorm` of at most `30 N` if the derivatives of `z - z 0` are at most `N`. -/
private theorem diffNorm_dilate_le {z : C(Plane, ℝ)} (hz : ContDiff ℝ (⊤ : ℕ∞) z) {N : ℝ}
    (hN : ∀ j ≤ 2, ∀ x ∈ Metric.closedBall (0 : Plane) 8,
      ‖iteratedFDeriv ℝ j (fun y => z y - z 0) x‖ ≤ N) :
    diffNorm (z.comp ⟨fun x : Plane => (5 : ℝ) • x, by fun_prop⟩) ≤ ENNReal.ofReal (30 * N) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) fun y => z y - z 0 := hz.sub contDiff_const
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by norm_num) 0 (Metric.mem_closedBall_self
    (by norm_num)))
  have hw : ContDiff ℝ (⊤ : ℕ∞) fun x : Plane => z ((5 : ℝ) • x) - z 0 :=
    hg.comp (contDiff_id.const_smul (5 : ℝ))
  have hb : ∀ j ≤ 2, ∀ x ∈ Metric.closedBall (0 : Plane) (3 / 2),
      ‖iteratedFDeriv ℝ j (fun y => z ((5 : ℝ) • y) - z 0) x‖ ≤ N * 5 ^ j := by
    intro j hj x hx
    refine (norm_iteratedFDeriv_comp_smul_le hg 5 j x).trans ?_
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num)]
    refine mul_le_mul_of_nonneg_right (hN j hj _ ?_) (by positivity)
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num)]
    linarith
  refine (diffNorm_le_of_deriv (c := z 0) (g := fun x : Plane => z ((5 : ℝ) • x) - z 0)
    (fun x => (sub_add_cancel _ _).symm)
    (hw.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
    (hb 1 (by norm_num)) (hb 2 le_rfl)).trans (le_of_eq ?_)
  congr 1
  ring

/-- Bounds for `z` on the disk of radius five from `diffNorm (z(5 ·))`. -/
private theorem deriv_le_of_diffNorm {z : C(Plane, ℝ)} (hz : ContDiff ℝ (⊤ : ℕ∞) z)
    (h0 : z 0 = 0) {A : ℝ} (hA : 0 ≤ A)
    (h : diffNorm (z.comp ⟨fun x : Plane => (5 : ℝ) • x, by fun_prop⟩) ≤ ENNReal.ofReal A) :
    ∀ j ≤ 2, ∀ x ∈ Metric.closedBall (0 : Plane) 5, ‖iteratedFDeriv ℝ j z x‖ ≤ 5 * A := by
  set w : C(Plane, ℝ) := z.comp ⟨fun x : Plane => (5 : ℝ) • x, by fun_prop⟩ with hw
  have hws : ContDiff ℝ (⊤ : ℕ∞) w := hz.comp (contDiff_id.const_smul (5 : ℝ))
  have hd : ∀ x ∈ Metric.closedBall (0 : Plane) 5, ‖iteratedFDeriv ℝ 1 z x‖ ≤ A ∧
      ‖iteratedFDeriv ℝ 2 z x‖ ≤ A := by
    intro x hx
    have hx1 : (5 : ℝ)⁻¹ • x ∈ Metric.closedBall (0 : Plane) 1 := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 5⁻¹ by norm_num)]
      linarith
    have h1 := norm_fderiv_add_le_diffNorm
      (hws.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) hx1
    have h2 := h1.trans (ENNReal.toReal_le_of_le_ofReal hA h)
    have e : (z : Plane → ℝ) = fun y => w ((5 : ℝ)⁻¹ • y) := by
      funext y
      change z y = z ((5 : ℝ) • (5 : ℝ)⁻¹ • y)
      rw [smul_inv_smul₀ (show (5 : ℝ) ≠ 0 by norm_num)]
    have h3 : ∀ j : ℕ, ‖iteratedFDeriv ℝ j z x‖ ≤
        ‖iteratedFDeriv ℝ j w ((5 : ℝ)⁻¹ • x)‖ := by
      intro j
      rw [e]
      refine (norm_iteratedFDeriv_comp_smul_le hws _ j x).trans ?_
      refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ?_)
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 5⁻¹ by norm_num)]; norm_num
    have n1 := norm_nonneg (iteratedFDeriv ℝ 1 w ((5 : ℝ)⁻¹ • x))
    have n2 := norm_nonneg (iteratedFDeriv ℝ 2 w ((5 : ℝ)⁻¹ • x))
    exact ⟨(h3 1).trans (by linarith), (h3 2).trans (by linarith)⟩
  intro j hj x hx
  have h5 : A ≤ 5 * A := by linarith
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    have h1 := (convex_closedBall (0 : Plane) 5).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hz.differentiable (by simp)) y) (C := A) (fun y hy => by
        rw [← norm_iteratedFDeriv_one]; exact (hd y hy).1)
      (Metric.mem_closedBall_self (by norm_num)) hx
    rw [h0, sub_zero, sub_zero] at h1
    rw [mem_closedBall_zero_iff] at hx
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hx hA
  · exact (hd x hx).1.trans h5
  · exact (hd x hx).2.trans h5

/-- **One smooth function** (proof of Lemma 10.6), with the constant `A` before the noise. -/
private theorem exists_one_function {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {c : ℝ}
    (hc : 0 < c) {n₁ : ℤ} (hn : n₁ ≤ 0) : ∃ A : ℝ, 1 ≤ A ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : NoiseSpace μ → Ω → ℝ) (Ψ Z ψ : Ω → C(Plane, ℝ)), IsIsonormal W P →
        IsFieldOf (partKernel (shells (Iic n₁)) (shellKernel γ φ)) W P Ψ →
        IsFieldOf (partKernel (shells (Ioi n₁)) (streamKernel γ φ)) W P Z →
        IsFieldOf (streamKernel γ φ) W P ψ →
        ∀ S : Set C(Plane, ℝ), MeasurableSet S →
          ENNReal.ofReal c ≤ (P.prod (gaussianReal 0 1))
            {p | ψ p.1 - ContinuousMap.const Plane p.2 ∈ S} →
          ∃ g₀ : C(Plane, ℝ), ContDiff ℝ (⊤ : ℕ∞) g₀ ∧
            (∀ j ≤ 2, ∀ x ∈ Metric.closedBall (0 : Plane) 5, ‖iteratedFDeriv ℝ j g₀ x‖ ≤ 6 * A) ∧
            ENNReal.ofReal (c / (4 * A)) ≤ P {ω | Ψ ω + g₀ ∈ S} := by
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  set b := min (γ / 2) (1 - γ) with hb
  have hb0 : 0 < b := lt_min (by linarith) (by linarith)
  have hγb : γ ∈ Icc b (1 - b) :=
    ⟨(min_le_left _ _).trans (by linarith), by linarith [min_le_right (γ / 2) (1 - γ)]⟩
  obtain ⟨cH, CH, hcH, hHT⟩ := FieldHolderTail.proof φ μ hφ hμ b hb0
  obtain ⟨CL, hCL⟩ := LongShells.proof φ μ hφ hμ b hb0 2 1 (-n₁).toNat 8
  set KH : ℝ := ∫ x, |x| ∂gaussianReal 0 1 with hKH
  have hKH0 : 0 ≤ KH := integral_nonneg fun _ => abs_nonneg _
  set E₁ : ℝ := (1 + 1 / cH) * max CH 0 with hE₁
  set E₂ : ℝ := max CL 0 * (3 : ℝ) ^ (-((1 - γ) * (1 : ℕ) * n₁)) with hE₂
  have hE₁0 : 0 ≤ E₁ := by positivity
  have hE₂0 : 0 ≤ E₂ := mul_nonneg (le_max_right _ _) (by positivity)
  refine ⟨max 1 (4 * (30 * E₂ + KH + E₁) / c), le_max_left _ _,
    fun Ω _ P _ W Ψ Z ψ hW hΨ hZ hψ S hS hcS => ?_⟩
  set A := max 1 (4 * (30 * E₂ + KH + E₁) / c) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  have hAc : 4 * (30 * E₂ + KH + E₁) ≤ c * A := by
    have := le_max_right 1 (4 * (30 * E₂ + KH + E₁) / c)
    rw [← hA, div_le_iff₀ hc] at this
    linarith
  -- the two tails
  obtain ⟨N₁, hN₁m, hN₁ae, hN₁int⟩ : ∃ N : Ω → ℝ, Measurable N ∧
      (∀ᵐ ω ∂P, |Ψ ω 0| ≤ N ω) ∧ ∫⁻ ω, ‖N ω‖ₑ ∂P ≤ ENNReal.ofReal E₁ := by
    have hk : partKernel (shells (Iic n₁)) (tildeKernel γ φ) =
        partKernel (shells (Iic n₁)) (shellKernel γ φ) := by
      funext x
      refine indicator_congr fun q hq => ?_
      have hq' : ¬0 < q.1 := not_lt.2 (le_trans hq hn)
      rw [tildeKernel, ite_eq_right hq', sub_zero]
    obtain ⟨N, hNm, hae, hexp⟩ := hHT b γ le_rfl
      (by linarith [min_le_left (γ / 2) (1 - γ)])
      (by linarith [min_le_right (γ / 2) (1 - γ)]) (tildeKernel γ φ) (Or.inr rfl) _
      (measurableSet_shells (Iic n₁)) Ω P W Ψ hW (hk ▸ hΨ)
    refine ⟨N, hNm, ?_, ?_⟩
    · filter_upwards [hae] with ω h
      have h0 : (0 : Plane) ∈ Metric.closedBall (0 : Plane) 1 :=
        Metric.mem_closedBall_self zero_le_one
      exact (h 0 h0 0 h0).1
    · have h1 : ∀ ω, ‖N ω‖ₑ ≤ ENNReal.ofReal (1 + 1 / cH) *
          ENNReal.ofReal (Real.exp (cH * N ω ^ 2)) := by
        intro ω
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := abs_pow_le_exp hcH (N ω) 1
        rwa [pow_one, Nat.factorial_one, Nat.cast_one, pow_one] at this
      refine (lintegral_mono h1).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hE₁,
        ENNReal.ofReal_mul (show 0 ≤ 1 + 1 / cH by positivity)]
      exact mul_le_mul_right (hexp.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
  have hn₁ : -(((-n₁).toNat : ℕ) : ℤ) ≤ n₁ := by omega
  obtain ⟨_, hbd⟩ := hCL γ hγb Ω P W hW n₁ Z hn₁ hZ
  obtain ⟨N₂, hN₂m, hN₂ae, hN₂int⟩ := hbd 0
  have hsm : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (Z ω) := by
    have h : ∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (Z ω) := by
      refine ae_all_iff.2 fun k => ?_
      obtain ⟨_, hk⟩ := LongShells.proof φ μ hφ hμ b hb0 k 1 (-n₁).toNat 1
      exact (hk γ hγb Ω P W hW n₁ Z hn₁ hZ).1
    filter_upwards [h] with ω hω
    exact contDiff_infty.2 hω
  have hN₂E : ∫⁻ ω, ‖N₂ ω‖ₑ ∂P ≤ ENNReal.ofReal E₂ := by
    have h := hN₂int
    simp only [pow_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hZ0 : ∀ᵐ ω ∂P, Z ω 0 = 0 := by
    obtain ⟨g, hg, he⟩ := hZ.eval 0
    have hg0 : g = 0 := by
      refine Lp.ext ?_
      filter_upwards [hg, Lp.coeFn_zero ℝ 2 (noiseMeasure μ)] with p a b
      rw [a, b, partKernel, Pi.zero_apply]
      have : streamKernel γ φ 0 p = 0 := sub_self _
      by_cases hp : p ∈ shells (Ioi n₁)
      · rw [indicator_of_mem hp, this]
      · rw [indicator_of_notMem hp]
    have h0 := hW.smul_ae 0 0
    rw [zero_smul] at h0
    filter_upwards [he, h0] with ω a b
    rw [a, hg0, b, zero_mul]
  -- the split of the stream
  have hsplit : ∀ᵐ ω ∂P, ∀ x, ψ ω x = (Ψ ω x - Ψ ω 0) + Z ω x := by
    refine field_add hW hψ (isFieldOf_sub_const hW hΨ 0) hZ fun x q => ?_
    simp only [partKernel]
    by_cases hq : q ∈ shells (Iic n₁)
    · have hq' : q ∉ shells (Ioi n₁) := fun h => (show n₁ < q.1 from h).not_ge hq
      rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_notMem hq', add_zero,
        streamKernel]
    · have hq' : q ∈ shells (Ioi n₁) := show n₁ < q.1 from not_le.1 hq
      rw [indicator_of_notMem hq, indicator_of_notMem hq, indicator_of_mem hq', sub_self, zero_add]
  -- the measurable set of the good long parts
  set T : Set C(Plane, ℝ) := {z | diffNorm (z.comp ⟨fun x : Plane => (5 : ℝ) • x, by fun_prop⟩) ≤
    ENNReal.ofReal A} with hT
  have hTm : MeasurableSet T :=
    (measurable_diffNorm.comp (measurable_dilate 5)) measurableSet_Iic
  set F : C(Plane, ℝ) × C(Plane, ℝ) → ℝ≥0∞ := fun q => T.indicator (fun _ => 1) q.2 *
    ∫⁻ s in Icc (-A) A, S.indicator (fun _ => 1) (q.1 + q.2 - ContinuousMap.const Plane s) with hF
  have hFm : Measurable F := by
    refine ((measurable_const.indicator hTm).comp measurable_snd).mul ?_
    have h3 : Measurable fun r : (C(Plane, ℝ) × C(Plane, ℝ)) × ℝ =>
        r.1.1 + r.1.2 - ContinuousMap.const Plane r.2 := by
      refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
      exact (((continuous_eval_const x).measurable.comp (measurable_fst.comp measurable_fst)).add
        ((continuous_eval_const x).measurable.comp (measurable_snd.comp measurable_fst))).sub
        measurable_snd
    exact Measurable.lintegral_prod_right'
      (f := fun r : (C(Plane, ℝ) × C(Plane, ℝ)) × ℝ =>
        S.indicator (fun _ => (1 : ℝ≥0∞)) (r.1.1 + r.1.2 - ContinuousMap.const Plane r.2))
      ((measurable_const.indicator hS).comp h3)
  -- the good event on the product space
  set G : Set (Ω × ℝ) := {p | ψ p.1 - ContinuousMap.const Plane p.2 ∈ S} with hG
  set B₁ : Set (Ω × ℝ) := {p | A ≤ 30 * ‖N₂ p.1‖} with hB₁
  set B₂ : Set (Ω × ℝ) := {p | A ≤ |p.2| + ‖N₁ p.1‖} with hB₂
  have hB₁P : (P.prod (gaussianReal 0 1)) B₁ ≤ ENNReal.ofReal (30 * E₂ / A) := by
    have h1 : B₁ = {ω | ENNReal.ofReal (A / 30) ≤ ‖N₂ ω‖ₑ} ×ˢ univ := by
      ext p
      simp only [hB₁, mem_ofPred_eq, mem_prod, mem_univ, and_true]
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), div_le_iff₀' (by norm_num)]
    rw [h1, Measure.prod_prod, measure_univ, mul_one]
    refine (meas_ge_le_lintegral_div hN₂m.enorm.aemeasurable
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hN₂E _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1; field_simp
  have hB₂P : (P.prod (gaussianReal 0 1)) B₂ ≤ ENNReal.ofReal ((KH + E₁) / A) := by
    have hm : Measurable fun p : Ω × ℝ => ‖p.2‖ₑ + ‖N₁ p.1‖ₑ :=
      measurable_snd.enorm.add (hN₁m.comp measurable_fst).enorm
    have h1 : B₂ = {p | ENNReal.ofReal A ≤ ‖p.2‖ₑ + ‖N₁ p.1‖ₑ} := by
      ext p
      change A ≤ |p.2| + ‖N₁ p.1‖ ↔ ENNReal.ofReal A ≤ ‖p.2‖ₑ + ‖N₁ p.1‖ₑ
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (add_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.norm_eq_abs p.2]
    rw [h1]
    refine (meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.2 hA0).ne'
      ENNReal.ofReal_ne_top).trans ?_
    have h2 : ∫⁻ p, ‖p.2‖ₑ + ‖N₁ p.1‖ₑ ∂P.prod (gaussianReal 0 1) ≤
        ENNReal.ofReal (KH + E₁) := by
      have h3 : ∫⁻ p, ‖p.2‖ₑ ∂P.prod (gaussianReal 0 1) = ENNReal.ofReal KH := by
        rw [lintegral_prod _ measurable_snd.enorm.aemeasurable]
        change ∫⁻ _ : Ω, ∫⁻ y : ℝ, ‖y‖ₑ ∂gaussianReal 0 1 ∂P = _
        rw [lintegral_const, measure_univ, mul_one, hKH]
        have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
        have := ofReal_integral_norm_eq_lintegral_enorm hi
        simpa only [Real.norm_eq_abs] using this.symm
      have h4 : ∫⁻ p, ‖N₁ p.1‖ₑ ∂P.prod (gaussianReal 0 1) = ∫⁻ ω, ‖N₁ ω‖ₑ ∂P := by
        have h5 : Measurable fun p : Ω × ℝ => ‖N₁ p.1‖ₑ := (hN₁m.comp measurable_fst).enorm
        rw [lintegral_prod _ h5.aemeasurable]
        refine lintegral_congr fun ω => ?_
        change ∫⁻ _ : ℝ, ‖N₁ ω‖ₑ ∂gaussianReal 0 1 = _
        rw [lintegral_const, measure_univ, mul_one]
      rw [lintegral_add_left measurable_snd.enorm, h3, h4, ENNReal.ofReal_add hKH0 hE₁0]
      exact add_le_add le_rfl hN₁int
    refine (ENNReal.div_le_div_right h2 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos hA0]
  have hbad : (P.prod (gaussianReal 0 1)) (B₁ ∪ B₂) ≤ ENNReal.ofReal (c / 2) := by
    refine (measure_union_le _ _).trans ((add_le_add hB₁P hB₂P).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_div, div_le_iff₀ hA0]
    linarith
  have hgood : ENNReal.ofReal (c / 2) ≤ (P.prod (gaussianReal 0 1)) (G \ (B₁ ∪ B₂)) := by
    have h1 : ENNReal.ofReal c ≤ (P.prod (gaussianReal 0 1)) (G \ (B₁ ∪ B₂)) +
        ENNReal.ofReal (c / 2) := by
      refine hcS.trans ((measure_mono ?_).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl hbad)))
      rw [sdiff_union_self]
      exact subset_union_left
    have h2 : ENNReal.ofReal c = ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [h2] at h1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  -- for one noise
  have hGm : MeasurableSet (G \ (B₁ ∪ B₂)) := by
    refine (?_ : MeasurableSet G).diff (MeasurableSet.union ?_ ?_)
    · have h3 : Measurable fun p : Ω × ℝ => ψ p.1 - ContinuousMap.const Plane p.2 := by
        refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
        exact ((ContinuousMap.measurable_iff_eval.1 hψ.measurable x).comp measurable_fst).sub
          measurable_snd
      exact h3 hS
    · exact measurableSet_le measurable_const ((hN₂m.comp measurable_fst).norm.const_mul _)
    · exact measurableSet_le measurable_const
        ((continuous_abs.measurable.comp measurable_snd).add (hN₁m.comp measurable_fst).norm)
  have hslice : ∀ᵐ ω ∂P, gaussianReal 0 1 (Prod.mk ω ⁻¹' (G \ (B₁ ∪ B₂))) ≤ F (Ψ ω, Z ω) := by
    filter_upwards [hsm, hZ0, hsplit, hN₁ae, hN₂ae] with ω hs h0 hsp h1 h2
    by_cases hb1 : A ≤ 30 * ‖N₂ ω‖
    · have : Prod.mk ω ⁻¹' (G \ (B₁ ∪ B₂)) = ∅ :=
        eq_empty_of_forall_notMem fun h hh => hh.2 (Or.inl hb1)
      rw [this, measure_empty]
      exact zero_le
    have hZT : Z ω ∈ T := by
      refine (diffNorm_dilate_le hs h2).trans (ENNReal.ofReal_le_ofReal ?_)
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans (not_le.1 hb1).le
    set a : ℝ := Ψ ω 0 with ha
    set V : Set ℝ := {s | s ∈ Icc (-A) A ∧ Ψ ω + Z ω - ContinuousMap.const Plane s ∈ S} with hV
    have hsub : Prod.mk ω ⁻¹' (G \ (B₁ ∪ B₂)) ⊆ (fun h => h + a) ⁻¹' V := by
      intro h hh
      have hB : ¬A ≤ |h| + ‖N₁ ω‖ := fun hc' => hh.2 (Or.inr hc')
      refine ⟨?_, ?_⟩
      · have h3 : |h + a| ≤ A := by
          refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (not_le.1 hB).le)
          exact h1.trans (le_abs_self _)
        exact abs_le.1 h3
      · have e : Ψ ω + Z ω - ContinuousMap.const Plane (h + a) =
            ψ ω - ContinuousMap.const Plane h := by
          ext x
          change Ψ ω x + Z ω x - (h + a) = ψ ω x - h
          rw [hsp x]; ring
        rw [e]
        exact hh.1
    refine (measure_mono hsub).trans ((gaussianReal_le_volume _).trans ?_)
    rw [measure_preimage_add_right]
    have hVm : MeasurableSet V := by
      have h3 : Measurable fun s : ℝ => Ψ ω + Z ω - ContinuousMap.const Plane s := by
        refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
        exact measurable_const.sub measurable_id
      exact measurableSet_Icc.inter (h3 hS)
    refine le_of_eq ?_
    simp only [hF]
    rw [indicator_of_mem hZT, one_mul, ← lintegral_indicator_one hVm,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases h3 : s ∈ Icc (-A) A
    · rw [indicator_of_mem h3]
      by_cases h4 : Ψ ω + Z ω - ContinuousMap.const Plane s ∈ S
      · rw [indicator_of_mem h4, indicator_of_mem (show s ∈ V from ⟨h3, h4⟩), Pi.one_apply]
      · rw [indicator_of_notMem h4, indicator_of_notMem (show s ∉ V from fun h => h4 h.2)]
    · rw [indicator_of_notMem h3, indicator_of_notMem (show s ∉ V from fun h => h3 h.1)]
  have hmain : ENNReal.ofReal (c / 2) ≤ ∫⁻ ω, F (Ψ ω, Z ω) ∂P := by
    refine hgood.trans ?_
    rw [Measure.prod_apply hGm]
    exact lintegral_mono_ae hslice
  -- independence
  have hind : IndepFun Ψ Z P := by
    have h := IndependentParts.proof μ Ω P W hW (Fin 2) ![shells (Iic n₁), shells (Ioi n₁)]
      ![shellKernel γ φ, streamKernel γ φ] ![Ψ, Z]
      (fun i j hij => by
        have hd : Disjoint (shells (Iic n₁)) (shells (Ioi n₁)) :=
          disjoint_left.2 fun q h1 h2 => (show n₁ < q.1 from h2).not_ge h1
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hd
        · exact hd.symm
        · exact absurd rfl hij)
      (fun i => by
        fin_cases i
        · exact hΨ
        · exact hZ)
    exact h.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  set h : C(Plane, ℝ) → ℝ≥0∞ := fun z => ∫⁻ w, F (w, z) ∂P.map Ψ with hh
  have : IsProbabilityMeasure (P.map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.measurable.aemeasurable).2 inferInstance
  have hhm : Measurable h := hFm.lintegral_prod_left'
  have hFh : ∫⁻ ω, F (Ψ ω, Z ω) ∂P = ∫⁻ ω, h (Z ω) ∂P := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hΨ.measurable.aemeasurable
      hZ.measurable.aemeasurable).1 hind
    rw [← lintegral_map (μ := P) hFm (hΨ.measurable.prodMk hZ.measurable), h1,
      lintegral_prod_symm' _ hFm, lintegral_map hhm hZ.measurable]
  rw [hFh] at hmain
  obtain ⟨ω, ⟨hs, h0⟩, hω⟩ : ∃ ω, (ContDiff ℝ (⊤ : ℕ∞) (Z ω) ∧ Z ω 0 = 0) ∧
      ENNReal.ofReal (c / 2) ≤ h (Z ω) := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᵐ ω ∂P, h (Z ω) < ENNReal.ofReal (c / 2) := by
      filter_upwards [hsm, hZ0] with ω a b
      exact hcon ω ⟨a, b⟩
    have h2 := lintegral_strict_mono (μ := P) (IsProbabilityMeasure.ne_zero P)
      (aemeasurable_const (b := ENNReal.ofReal (c / 2)))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((lintegral_mono_ae (h1.mono fun _ h => h.le)).trans_eq (by
          rw [lintegral_const, measure_univ, mul_one]))) h1
    rw [lintegral_const, measure_univ, mul_one] at h2
    exact (h2.trans_le hmain).false
  -- choose the constant
  set z₀ : C(Plane, ℝ) := Z ω with hz₀
  have hzT : z₀ ∈ T := by
    by_contra hcon
    have : h z₀ = 0 := by
      simp only [hh, hF, indicator_of_notMem hcon, zero_mul, lintegral_zero]
    rw [this, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hω
    linarith
  have hswap : h z₀ = ∫⁻ s in Icc (-A) A, P {ω | Ψ ω + (z₀ - ContinuousMap.const Plane s) ∈ S} := by
    have h3 : Measurable fun r : C(Plane, ℝ) × ℝ =>
        S.indicator (fun _ => (1 : ℝ≥0∞)) (r.1 + z₀ - ContinuousMap.const Plane r.2) := by
      refine (measurable_const.indicator hS).comp (ContinuousMap.measurable_iff_eval.2 fun x => ?_)
      exact (((continuous_eval_const x).measurable.comp measurable_fst).add measurable_const).sub
        measurable_snd
    have h4 : h z₀ = ∫⁻ w, (∫⁻ s in Icc (-A) A,
        S.indicator (fun _ => (1 : ℝ≥0∞)) (w + z₀ - ContinuousMap.const Plane s)) ∂P.map Ψ := by
      refine lintegral_congr fun w => ?_
      simp only [hF, indicator_of_mem hzT, one_mul]
    rw [h4, lintegral_lintegral_swap h3.aemeasurable]
    refine lintegral_congr fun s => ?_
    have h5 : Measurable fun w : C(Plane, ℝ) => w + z₀ - ContinuousMap.const Plane s := by
      refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
      exact ((continuous_eval_const x).measurable.add measurable_const).sub measurable_const
    have h6 : (fun w => S.indicator (fun _ => (1 : ℝ≥0∞)) (w + z₀ - ContinuousMap.const Plane s)) =
        ((fun w => w + z₀ - ContinuousMap.const Plane s) ⁻¹' S).indicator 1 := rfl
    rw [h6, lintegral_indicator_one (h5 hS), Measure.map_apply hΨ.measurable (h5 hS)]
    congr 1
    ext w
    change Ψ w + z₀ - ContinuousMap.const Plane s ∈ S ↔ Ψ w + (z₀ - ContinuousMap.const Plane s) ∈ S
    rw [add_sub_assoc]
  obtain ⟨s, hsA, hsP⟩ : ∃ s ∈ Icc (-A) A, ENNReal.ofReal (c / (4 * A)) ≤
      P {ω | Ψ ω + (z₀ - ContinuousMap.const Plane s) ∈ S} := by
    by_contra hcon
    push Not at hcon
    have h1 : h z₀ ≤ ENNReal.ofReal (c / (4 * A)) * volume (Icc (-A) A) := by
      rw [hswap, ← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun s hs => (hcon s hs).le
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 : c / (4 * A) * (A - -A) = c / 2 := by field_simp; ring
    rw [h2] at h1
    -- the inequality is strict
    have h3 : h z₀ = ENNReal.ofReal (c / 2) := le_antisymm h1 hω
    have h4 : ∀ᵐ s ∂volume.restrict (Icc (-A) A),
        P {ω | Ψ ω + (z₀ - ContinuousMap.const Plane s) ∈ S} < ENNReal.ofReal (c / (4 * A)) :=
      (ae_restrict_mem measurableSet_Icc).mono hcon
    have h7 : volume.restrict (Icc (-A) A) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero, not_le]
      linarith
    have h5 := lintegral_strict_mono (μ := volume.restrict (Icc (-A) A)) h7
      (aemeasurable_const (b := ENNReal.ofReal (c / (4 * A))))
      (by rw [← hswap, h3]; exact ENNReal.ofReal_ne_top) h4
    rw [← hswap, h3, setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
      h2] at h5
    exact h5.false
  refine ⟨z₀ - ContinuousMap.const Plane s, hs.sub contDiff_const, fun j hj x hx => ?_, hsP⟩
  have hb := deriv_le_of_diffNorm hs h0 hA0.le hzT j hj x hx
  have e : (⇑(z₀ - ContinuousMap.const Plane s) : Plane → ℝ) = (⇑z₀) - fun _ => s := rfl
  have hzs : ContDiff ℝ j z₀ := hs.of_le (WithTop.coe_le_coe.2 (le_top : (j : ℕ∞) ≤ ⊤))
  rw [e, iteratedFDeriv_sub_apply hzs.contDiffAt contDiffAt_const]
  refine (norm_sub_le _ _).trans ?_
  have hsb : ‖iteratedFDeriv ℝ j (fun _ : Plane => s) x‖ ≤ A := by
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact abs_le.2 hsA
    · rw [iteratedFDeriv_const_of_ne hj0, Pi.zero_apply, norm_zero]
      exact hA0.le
  linarith

/-! ## All smooth functions -/

/-- The bound of the norm of the shift that adds `F` to the short shells, proof of Lemma 10.6. -/
private theorem exists_short_shift {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {n₁ : ℤ}
    (hn : n₁ ≤ 0) (K : ℝ) : ∃ H : ℝ, ∀ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F →
      tsupport F ⊆ Metric.closedBall 0 3 → (∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ K) →
      (∀ x, MemLp (partKernel (shells (Iic n₁)) (shellKernel γ φ) x) 2 (noiseMeasure μ)) →
      ∃ h : NoiseSpace μ, ‖h‖ ≤ H ∧
        ∀ x, ∫ p, partKernel (shells (Iic n₁)) (shellKernel γ φ) x p * h p ∂noiseMeasure μ =
          F x := by
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  set b := min γ (1 - γ) with hb
  have hb0 : 0 < b := lt_min hγ0 (by linarith)
  have hγb : γ ∈ Icc b (1 - b) := ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨Cs, hCs⟩ := SmoothShift.proof φ μ hφ hμ b hb0
  obtain ⟨CT, hCT⟩ := SobolevTools.proof
  set l : ℝ := (3 : ℝ) ^ n₁ with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by
    rw [hl]
    exact zpow_le_one_of_nonpos₀ (by norm_num) hn
  set V : ℝ≥0∞ := ∫⁻ _ in Metric.closedBall (0 : Plane) (3 / l),
    (ENNReal.ofReal K ^ 2 + ENNReal.ofReal K ^ 2) with hV
  have hVtop : V ≠ ∞ := by
    rw [hV, setLIntegral_const]
    refine ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) measure_closedBall_lt_top.ne <;>
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  set E : ℝ≥0∞ := (Cs : ℝ≥0∞) * ((CT : ℝ≥0∞) * V) with hE
  have hEtop : E ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hVtop)
  refine ⟨l ^ (-γ) * (1 + E.toReal), fun F hF hsupp hbd hker => ?_⟩
  set F₁ : Plane → ℝ := fun y => F (l • y) with hF₁
  have hF₁s : ContDiff ℝ (⊤ : ℕ∞) F₁ := hF.comp (contDiff_id.const_smul l)
  have hsupp₁ : Function.support F₁ ⊆ Metric.closedBall 0 (3 / l) := by
    intro x hx
    have h1 := hsupp (subset_tsupport F hx)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hl0.le] at h1
    rw [mem_closedBall_zero_iff, le_div_iff₀' hl0]
    exact h1
  have hF₁c : HasCompactSupport F₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp₁
  have htsupp : tsupport F₁ ⊆ Metric.closedBall 0 (3 / l) :=
    closure_minimal hsupp₁ Metric.isClosed_closedBall
  obtain ⟨_, h, hnorm, hsupp_h, hint⟩ := hCs γ hγb F₁ hF₁s hF₁c
  have hsob : sobolevSq (1 + γ) F₁ ≤ (CT : ℝ≥0∞) * V := by
    obtain ⟨_, hmono, _, hj⟩ := hCT F₁ hF₁s hF₁c
    refine ((hmono (1 + γ) 2 (by linarith) (by linarith)).2).trans ?_
    have h2 := hj 2 (by simp)
    rw [Nat.cast_ofNat] at h2
    refine h2.trans (mul_le_mul_right ?_ _)
    rw [hV, ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Plane) (3 / l)
    · rw [indicator_of_mem hx]
      have h0 : ‖F₁ x‖ ≤ K := by
        have := hbd 0 (by norm_num) (l • x)
        rwa [norm_iteratedFDeriv_zero] at this
      have h2' : ‖iteratedFDeriv ℝ 2 F₁ x‖ ≤ K := by
        refine (norm_iteratedFDeriv_comp_smul_le hF l 2 x).trans ?_
        refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ?_))
          (hbd 2 le_rfl _)
        rwa [abs_of_pos hl0]
      rw [← ofReal_norm, ← ofReal_norm]
      exact add_le_add (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h0) _)
        (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h2') _)
    · have h0 : F₁ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (htsupp h)
      have h2' : iteratedFDeriv ℝ 2 F₁ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h =>
          hx (htsupp (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) 2 h))
      rw [indicator_of_notMem hx, h0, h2', enorm_zero, enorm_zero]
      simp
  have hhE : ‖h‖ₑ ^ 2 ≤ E := hnorm.trans (mul_le_mul_right hsob _)
  have hhn : ‖h‖ ≤ 1 + E.toReal := by
    have h1 := ENNReal.toReal_mono hEtop hhE
    rw [ENNReal.toReal_pow, toReal_enorm] at h1
    nlinarith [norm_nonneg h]
  -- move the shift to the shells up to `3 ^ n₁`
  have hmp := measurePreserving_noiseMove μ (-n₁) 0
  set h' : NoiseSpace μ := l ^ (-γ) • Lp.compMeasurePreserving (noiseMove (-n₁) 0) hmp h with hh'
  refine ⟨h', ?_, fun x => ?_⟩
  · rw [hh', norm_smul, Lp.norm_compMeasurePreserving,
      Real.norm_of_nonneg (Real.rpow_nonneg hl0.le _)]
    exact mul_le_mul_of_nonneg_left hhn (Real.rpow_nonneg hl0.le _)
  · have hfw := measurePreserving_noiseMove μ n₁ 0
    have hcoe : h' =ᵐ[noiseMeasure μ] fun p => l ^ (-γ) * h (noiseMove (-n₁) 0 p) := by
      filter_upwards [Lp.coeFn_smul (l ^ (-γ)) (Lp.compMeasurePreserving
        (noiseMove (-n₁) 0) hmp h), Lp.coeFn_compMeasurePreserving h hmp] with p a b
      rw [hh', a, Pi.smul_apply, b, smul_eq_mul]
      rfl
    have hinv : ∀ q, noiseMove (-n₁) 0 (noiseMove n₁ 0 q) = q := by
      intro q
      simp only [noiseMove, smul_zero, add_zero, add_neg_cancel_right]
    have hm : AEStronglyMeasurable (fun p =>
        partKernel (shells (Iic n₁)) (shellKernel γ φ) x p * h' p) (noiseMeasure μ) :=
      (hker x).aestronglyMeasurable.mul (Lp.aestronglyMeasurable h')
    nth_rw 1 [← hfw.map_eq]
    rw [integral_map hfw.aemeasurable (by rw [hfw.map_eq]; exact hm)]
    have e : F x = F₁ (l⁻¹ • x) := by
      simp only [hF₁, smul_inv_smul₀ hl0.ne']
    rw [e, ← hint]
    refine integral_congr_ae ?_
    have hcoe' := hfw.quasiMeasurePreserving.ae_eq_comp hcoe
    filter_upwards [hcoe', hμ.ae_mem, hsupp_h] with q a hq hs
    have hsc : 0 < scale q := mul_pos (by positivity) (by linarith [hq.1])
    have a' : h' (noiseMove n₁ 0 q) = l ^ (-γ) * h q := by
      have := a
      simp only [Function.comp_apply] at this
      rw [this, hinv]
    rw [a']
    by_cases hq1 : 0 < q.1
    · rw [hs hq1, mul_zero, mul_zero, mul_zero]
    have hq1' : q.1 ≤ 0 := not_lt.1 hq1
    have hmem : noiseMove n₁ 0 q ∈ shells (Iic n₁) := by
      change q.1 + n₁ ≤ n₁
      omega
    have h1 := shellKernel_noiseMove (γ := γ) (φ := φ) n₁ 0 (l⁻¹ • x) hsc
    rw [zero_add, ← hl, smul_inv_smul₀ hl0.ne'] at h1
    rw [partKernel, indicator_of_mem hmem, tildeKernel, ite_eq_right hq1, sub_zero, ← h1]
    ring

end PlanarASD.Sites

namespace PlanarASD

open Sites in
/-- **Lemma 10.6**. -/
theorem Pattern.proof : Pattern.Stmt := by
  intro φ μ _ hφ hμ γ hγ α _ c₁ hc₁
  obtain ⟨hc0, r₀, hr₀, hcount⟩ := hc₁
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  obtain ⟨⟨Ω₀, _, P₀, ψ₀, hP₀, hψ₀⟩, hlaw⟩ := StreamExists.proof φ μ hφ hμ γ hγ
  set δ : ℝ := c₁ / 32 with hδ
  have hδ0 : 0 < δ := by positivity
  have hψ₀m : Measurable ψ₀ := by
    obtain ⟨W₀, _, h⟩ := hψ₀
    exact h.measurable
  obtain ⟨κ, hκ0, hκδ, hκ1, hκ⟩ := exists_modulus (P := P₀) hψ₀m hδ0 (show 0 < c₁ / 4 by positivity)
  refine ⟨κ, ⟨hκ0, hκ1⟩, fun n₁ hn M₂ => ?_⟩
  obtain ⟨A, hA1, hone⟩ := exists_one_function hφ hμ hγ (show 0 < c₁ / 2 by positivity) hn
  have hA0 : 0 < A := by linarith
  -- the derivatives of `χ (g₀ - g)`
  set χ : ContDiffBump (0 : Plane) := ⟨57 / 20, 59 / 20, by norm_num, by norm_num⟩ with hχ
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contDiff
  obtain ⟨X, hX0, hX⟩ : ∃ X : ℝ, 0 ≤ X ∧ ∀ j ≤ 2, ∀ x : Plane, ‖iteratedFDeriv ℝ j χ x‖ ≤ X := by
    have h : ∀ j : ℕ, ∃ C : ℝ, ∀ x : Plane, ‖iteratedFDeriv ℝ j χ x‖ ≤ C := by
      intro j
      refine (χ.hasCompactSupport.iteratedFDeriv j).exists_bound_of_continuous ?_
      exact hχs.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 (le_top : (j : ℕ∞) ≤ ⊤))
    choose C hC using h
    have hC0 : ∀ j, 0 ≤ C j := fun j => (norm_nonneg _).trans (hC j 0)
    refine ⟨C 0 + C 1 + C 2, by linarith [hC0 0, hC0 1, hC0 2], fun j hj x => ?_⟩
    refine (hC j x).trans ?_
    interval_cases j <;> linarith [hC0 0, hC0 1, hC0 2]
  set K : ℝ := 4 * X * (6 * A + max M₂ 0) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ 6 * A + max M₂ 0 := add_nonneg (by linarith) (le_max_right _ _)
    positivity
  obtain ⟨H, hH⟩ := exists_short_shift hφ hμ hγ hn K
  refine ⟨Real.exp (-H ^ 2) * (c₁ / 2 / (4 * A)) ^ 2, min r₀ 1,
    mul_pos (Real.exp_pos _) (by positivity), lt_min hr₀ one_pos, ?_⟩
  intro Ω _ P _ W Ψ hW hΨ r hr hrr g hgs hgb
  have hr0 : 0 < r := by obtain ⟨k, rfl⟩ := hr; positivity
  have hrr₀ : r ≤ r₀ := hrr.trans (min_le_left _ _)
  obtain ⟨Z, hZ⟩ := (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ _
    (measurableSet_shells (Ioi n₁))).1
  obtain ⟨ψ, hψ⟩ := (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ univ MeasurableSet.univ).1
  have hψ' : IsFieldOf (streamKernel γ φ) W P ψ := by
    have e : partKernel univ (streamKernel γ φ) = streamKernel γ φ := by
      funext x
      exact indicator_univ _
    rwa [e] at hψ
  have hstream : IsStream φ μ γ P ψ := ⟨W, hW, hψ'⟩
  have hSm : MeasurableSet (patternCore c₁ γ α κ r) :=
    (isOpen_patternCore c₁ γ α κ hr0).measurableSet
  -- the values at `±e₁`, proof of Lemma 10.6
  have hstep : ENNReal.ofReal (c₁ / 2) ≤ (P.prod (gaussianReal 0 1))
      {p | ψ p.1 - ContinuousMap.const Plane p.2 ∈ patternCore c₁ γ α κ r} := by
    set P' := P.prod (gaussianReal 0 1) with hP'
    have hfst : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) P' P := measurePreserving_fst
    have hstream' : IsStream φ μ γ P' (fun p => ψ p.1) := by
      refine ⟨fun h p => W h p.1, GaussProduct.isonormal_comp hW hfst,
        hψ'.measurable.comp measurable_fst, fun x => ?_⟩
      obtain ⟨f, hf, he⟩ := hψ'.eval x
      exact ⟨f, hf, hfst.quasiMeasurePreserving.ae_eq_comp he⟩
    have hmap : P'.map Prod.snd = gaussianReal 0 1 := measurePreserving_snd.map_eq
    have hind : IndepFun (fun p : Ω × ℝ => p.2) (fun p => ψ p.1) P' :=
      (indepFun_prod (μ := P) (ν := gaussianReal 0 1) hψ'.measurable measurable_id).symm
    have h1 := hcount (Ω × ℝ) P' (fun p => ψ p.1) hstream' (fun p => p.2) measurable_snd hmap hind
      r hr hrr₀
    set G : Set (Ω × ℝ) := {p | ψ p.1 - ContinuousMap.const Plane p.2 ∈ patternSet c₁ γ α r}
      with hG
    set V : Plane → Set (Ω × ℝ) := fun e => {p | |ψ p.1 e - p.2| ≤ 2 * δ} with hV
    set M : Set (Ω × ℝ) := {p | ψ p.1 ∉ modGood κ δ} with hM
    have hVP : ∀ e, P' (V e) ≤ ENNReal.ofReal (4 * δ) := by
      intro e
      have hVm : MeasurableSet (V e) := by
        refine measurableSet_le ?_ measurable_const
        exact (((ContinuousMap.measurable_iff_eval.1 hψ'.measurable e).comp measurable_fst).sub
          measurable_snd).norm
      rw [hP', Measure.prod_apply hVm]
      refine (lintegral_mono (g := fun _ => ENNReal.ofReal (4 * δ)) fun ω => ?_).trans_eq (by
        rw [lintegral_const, measure_univ, mul_one])
      have hsub : Prod.mk ω ⁻¹' V e ⊆ Icc (ψ ω e - 2 * δ) (ψ ω e + 2 * δ) := by
        intro h hh
        have := abs_le.1 (show |ψ ω e - h| ≤ 2 * δ from hh)
        exact ⟨by linarith, by linarith⟩
      refine (measure_mono hsub).trans ((gaussianReal_le_volume _).trans ?_)
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hMP : P' M ≤ ENNReal.ofReal (c₁ / 4) := by
      have hGm : MeasurableSet (modGood κ δ)ᶜ := (isClosed_modGood κ δ).measurableSet.compl
      have h2 : M = (Prod.fst ⁻¹' (ψ ⁻¹' (modGood κ δ)ᶜ) : Set (Ω × ℝ)) := rfl
      rw [h2, hfst.measure_preimage (hψ'.measurable hGm).nullMeasurableSet,
        ← Measure.map_apply hψ'.measurable hGm,
        hlaw Ω Ω₀ P P₀ ψ ψ₀ hstream hψ₀, Measure.map_apply hψ₀m hGm]
      exact hκ
    have hsub : G ⊆ {p | ψ p.1 - ContinuousMap.const Plane p.2 ∈ patternCore c₁ γ α κ r} ∪
        (V e₁ ∪ V (-e₁) ∪ M) := by
      intro p hp
      by_cases h2 : p ∈ V e₁ ∪ V (-e₁) ∪ M
      · exact Or.inr h2
      refine Or.inl ⟨hp, ?_⟩
      simp only [mem_union, not_or] at h2
      obtain ⟨⟨hv1, hv2⟩, hm⟩ := h2
      have hm' : ψ p.1 ∈ modGood κ δ := not_not.1 hm
      obtain ⟨s1, s2⟩ := sign_of_mem_patternSet hc0 hr0 hp
      change 0 < ψ p.1 e₁ - p.2 at s1
      change ψ p.1 (-e₁) - p.2 < 0 at s2
      have a1 : 2 * δ < ψ p.1 e₁ - p.2 := by
        have : ¬|ψ p.1 e₁ - p.2| ≤ 2 * δ := hv1
        rwa [abs_of_pos s1, not_le] at this
      have a2 : ψ p.1 (-e₁) - p.2 < -(2 * δ) := by
        have : ¬|ψ p.1 (-e₁) - p.2| ≤ 2 * δ := hv2
        rw [abs_of_neg s2, not_le] at this
        linarith
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have := abs_le.1 (hm'.1 x hx)
        change κ < ψ p.1 x - p.2
        linarith [this.1]
      · have := abs_le.1 (hm'.2 x hx)
        change ψ p.1 x - p.2 < -κ
        linarith [this.2]
    have hbad : P' (V e₁ ∪ V (-e₁) ∪ M) ≤ ENNReal.ofReal (c₁ / 2) := by
      refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans ?_)
      refine (add_le_add (add_le_add (hVP _) (hVP _)) hMP).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by rw [hδ]; linarith)
    have h2 := h1.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl hbad)))
    have h3 : ENNReal.ofReal c₁ = ENNReal.ofReal (c₁ / 2) + ENNReal.ofReal (c₁ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [h3] at h2
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2
  obtain ⟨g₀, hg₀s, hg₀b, hg₀P⟩ := hone Ω P W Ψ Z ψ hW hΨ hZ hψ' _ hSm hstep
  -- all smooth functions, proof of Lemma 10.6
  obtain ⟨U, hUo, hUs, hgU⟩ := hgs
  have hball : Metric.ball (0 : Plane) 3 ⊆ closedSquare 0 6 := by
    intro x hx i
    rw [mem_ball_zero_iff] at hx
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  set F : Plane → ℝ := fun x => χ x * (g₀ x - g x) with hF
  have hsuppχ : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) (59 / 20) →
      F =ᶠ[nhds x] fun _ => 0 := by
    intro x hx
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    have : χ y = 0 := by
      refine χ.zero_of_le_dist ?_
      rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hy
      exact hy.le
    change χ y * _ = 0
    rw [this, zero_mul]
  have hin : ∀ x : Plane, x ∈ Metric.closedBall (0 : Plane) (59 / 20) → x ∈ Metric.ball 0 3 :=
    fun x hx => Metric.closedBall_subset_ball (by norm_num) hx
  have hgx : ∀ x ∈ Metric.ball (0 : Plane) 3, ContDiffAt ℝ (⊤ : ℕ∞) g x := fun x hx =>
    hgU.contDiffAt (hUo.mem_nhds (hUs (hball hx)))
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Plane) (59 / 20)
    · exact hχs.contDiffAt.mul (hg₀s.contDiffAt.sub (hgx x (hin x hx)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hsuppχ x hx)
  have hFsupp : tsupport F ⊆ Metric.closedBall 0 3 := by
    refine (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_closedBall (by norm_num : (59 / 20 : ℝ) ≤ 3))
    by_contra h
    exact hx (hsuppχ x h).eq_of_nhds
  have hFb : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ K := by
    intro j hj x
    by_cases hx : x ∈ Metric.closedBall (0 : Plane) (59 / 20)
    swap
    · rw [((hsuppχ x hx).iteratedFDeriv ℝ j).eq_of_nhds]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [norm_iteratedFDeriv_zero, norm_zero]; exact hK0
      · rw [iteratedFDeriv_const_of_ne hj0, Pi.zero_apply, norm_zero]; exact hK0
    have hx3 := hin x hx
    set s : Set Plane := Metric.ball 0 3 with hs
    have hso : IsOpen s := Metric.isOpen_ball
    have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g₀ x - g x) s := fun y hy =>
      (hg₀s.contDiffAt.sub (hgx y hy)).contDiffWithinAt
    have hle : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.2 (le_top : (j : ℕ∞) ≤ ⊤)
    have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) hχs.contDiffOn hdiff
      hso.uniqueDiffOn hx3 hle
    rw [iteratedFDerivWithin_of_isOpen j hso hx3] at hmul
    refine hmul.trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i χ s x‖ *
          ‖iteratedFDerivWithin ℝ (j - i) (fun x => g₀ x - g x) s x‖ ≤
        (j.choose i : ℝ) * (X * (6 * A + max M₂ 0)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [iteratedFDerivWithin_of_isOpen i hso hx3, iteratedFDerivWithin_of_isOpen (j - i) hso hx3]
      refine mul_le_mul (hX i (by omega) x) ?_ (norm_nonneg _) hX0
      have hk : j - i ≤ 2 := by omega
      have hkle : ((j - i : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_le_coe.2 (le_top : ((j - i : ℕ) : ℕ∞) ≤ ⊤)
      have e : (fun x => g₀ x - g x) = (⇑g₀) - ⇑g := rfl
      rw [e, iteratedFDeriv_sub_apply (hg₀s.contDiffAt.of_le hkle) ((hgx x hx3).of_le hkle)]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine hg₀b (j - i) hk x ?_
        exact Metric.closedBall_subset_closedBall (by norm_num : (59 / 20 : ℝ) ≤ 5) hx
      · exact (hgb (j - i) hk x (hball hx3)).trans (le_max_left _ _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, hK]
    have h4 : ((2 ^ j : ℕ) : ℝ) ≤ 4 := by
      interval_cases j <;> norm_num
    refine (mul_le_mul_of_nonneg_right h4 (mul_nonneg hX0 (add_nonneg (by linarith)
      (le_max_right _ _)))).trans_eq (by ring)
  obtain ⟨h, hhn, hhF⟩ := hH F hFs hFsupp hFb fun x => hΨ.memLp x
  have hrel := FieldRelativeShift.proof μ Ω P W hW _ Ψ hΨ h ⟨F, hFs.continuous⟩ hhF
  set B : Set C(Plane, ℝ) := (fun f => f + g₀) ⁻¹' patternCore c₁ γ α κ r with hB
  set T : Set C(Plane, ℝ) := (fun f => f + g) ⁻¹' patternCore c₁ γ α κ r with hT
  have hBm : MeasurableSet B := (continuous_add_const g₀).measurable hSm
  have h2 := hrel B univ T hBm MeasurableSet.univ (fun _ => by simp) (subset_univ _) fun f hf => by
    refine mem_patternCore_congr hκ1 (f := f + g₀) (fun x hx => ?_) hf
    have hχ1 : χ x = 1 := by
      refine χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall ?_ hx)
      change (2 : ℝ) ≤ 57 / 20
      norm_num
    change f x + g₀ x = f x + χ x * (g₀ x - g x) + g x
    rw [hχ1]; ring
  rw [show {ω | Ψ ω ∈ univ} = (univ : Set Ω) from rfl, measure_univ, mul_one] at h2
  have h3 : ENNReal.ofReal ((c₁ / 2 / (4 * A)) ^ 2) ≤ P {ω | Ψ ω ∈ B} ^ 2 := by
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' hg₀P 2
  have h4 := h3.trans h2
  have h5 : Real.exp (‖h‖ ^ 2) ≤ Real.exp (H ^ 2) :=
    Real.exp_le_exp.2 (pow_le_pow_left₀ (norm_nonneg _) hhn 2)
  have h6 := h4.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h5) _)
  change _ ≤ P {ω | Ψ ω ∈ T}
  have h7 : ENNReal.ofReal (Real.exp (-H ^ 2)) * ENNReal.ofReal (Real.exp (H ^ 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (mul_le_mul_right h6 _).trans_eq ?_
  rw [← mul_assoc, h7, one_mul]

end PlanarASD
