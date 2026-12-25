module

public import PlanarASD.Defs.Shells
public import PlanarASD.Proofs.Gauss.Kernels.LongKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PlanarASD.Proofs.Gauss.Chaining.FieldExists
import PlanarASD.Proofs.Gauss.Kernels.Jet
import PlanarASD.Proofs.Gauss.Kernels.NoiseInt

/-! # The derivatives of the sum of the long shells

Tool for Lemma 4.1. The fields of the derivatives
of the kernel are the derivatives of the field: the increment along a segment is the limit of
Riemann sums, whose first-order remainders tend to zero in `L²`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace PlanarASD.Kernels

/-- The kernel of the derivative of the sum of the shells `λ > 3 ^ n` in the directions `l`; for the
empty list it is centred at `0`. -/
@[expose] noncomputable def jetKernel (γ : ℝ) (φ : Plane → ℝ) (n : ℤ) (l : List (Fin 2))
    (x : Plane) (p : NoisePoint) : ℝ :=
  longKernel (γ - l.length) (partialDeriv φ l) n x p - if l = [] then longKernel γ φ n 0 p else 0

variable {γ : ℝ} {φ : Plane → ℝ} {n : ℤ}

theorem jetKernel_nil :
    jetKernel γ φ n [] = partKernel (shells (Ioi n)) (streamKernel γ φ) := by
  funext x p
  by_cases hp : p ∈ shells (Ioi n)
  · simp [jetKernel, partKernel, longKernel, streamKernel, indicator_of_mem hp, shellKernel_eq,
      partialDeriv]
  · simp [jetKernel, partKernel, longKernel, indicator_of_notMem hp]

theorem jetKernel_of_ne {l : List (Fin 2)} (hl : l ≠ []) (x : Plane) :
    jetKernel γ φ n l x = longKernel (γ - l.length) (partialDeriv φ l) n x := by
  funext p; simp [jetKernel, hl]

theorem jetKernel_sub (l : List (Fin 2)) (x y : Plane) (p : NoisePoint) :
    jetKernel γ φ n l x p - jetKernel γ φ n l y p =
      longKernel (γ - l.length) (partialDeriv φ l) n x p -
        longKernel (γ - l.length) (partialDeriv φ l) n y p := by
  simp [jetKernel]

/-- The first-order remainder of the kernels. -/
theorem jetKernel_remainder (l : List (Fin 2)) (x v : Plane) (p : NoisePoint) :
    jetKernel γ φ n l (x + v) p - jetKernel γ φ n l x p -
        ∑ i, v i * jetKernel γ φ n (i :: l) x p =
      longKernel (γ - l.length) (partialDeriv φ l) n (x + v) p -
        longKernel (γ - l.length) (partialDeriv φ l) n x p -
          longKernel (γ - l.length - 1) (fun z => fderiv ℝ (partialDeriv φ l) z v) n x p := by
  rw [jetKernel_sub, longKernel_fderiv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jetKernel_of_ne (List.cons_ne_nil i l)]
  congr 2
  push_cast [List.length_cons]
  ring

/-- The increment along a segment is the integral of the derivative, for one segment. -/
private theorem ae_segment {μ : Measure ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : NoiseSpace μ → Ω → ℝ} (hW : IsIsonormal W P)
    {Y : List (Fin 2) → Ω → C(Plane, ℝ)} (hY : ∀ l, IsFieldOf (jetKernel γ φ n l) W P (Y l))
    (l : List (Fin 2)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x v : Plane, ∫⁻ p, ENNReal.ofReal ((jetKernel γ φ n l (x + v) p -
      jetKernel γ φ n l x p - ∑ i, v i * jetKernel γ φ n (i :: l) x p) ^ 2) ∂noiseMeasure μ ≤
        ENNReal.ofReal (B * ‖v‖ ^ 4)) (x v : Plane) :
    ∀ᵐ ω ∂P, Y l ω (x + v) - Y l ω x =
      ∫ s in (0 : ℝ)..1, ∑ i, v i * Y (i :: l) ω (x + s • v) := by
  let r : ℕ → ℝ := fun M => 1 / ((M : ℝ) + 1)
  have hr0 : ∀ M, 0 < r M := fun M => by positivity
  have hr1 : ∀ M : ℕ, ((M : ℝ) + 1) * r M = 1 := fun M => by simp only [r]; field_simp
  let z : ℕ → ℕ → Plane := fun M i => x + ((i : ℝ) * r M) • v
  have hz : ∀ M i, z M i + r M • v = z M (i + 1) := fun M i => by
    simp only [z]; push_cast; module
  let d : ℕ → ℕ → NoisePoint → ℝ := fun M i p => jetKernel γ φ n l (z M i + r M • v) p -
    jetKernel γ φ n l (z M i) p - ∑ a, (r M • v) a * jetKernel γ φ n (a :: l) (z M i) p
  have hjm : ∀ l x, AEMeasurable (jetKernel γ φ n l x) (noiseMeasure μ) := fun l x =>
    (NoiseInt.of_field (hY l) x).memLp_kernel.aestronglyMeasurable.aemeasurable
  have hdm : ∀ M i, AEMeasurable (d M i) (noiseMeasure μ) := fun M i =>
    ((hjm _ _).sub (hjm _ _)).sub (Finset.aemeasurable_fun_sum _ fun a _ => (hjm _ _).const_mul _)
  have hd : ∀ M i, NoiseInt W P (d M i) fun ω => Y l ω (z M (i + 1)) - Y l ω (z M i) -
      r M * ∑ a, v a * Y (a :: l) ω (z M i) := fun M i => by
    have h1 := ((NoiseInt.of_field (hY l) (z M i + r M • v)).sub hW (.of_field (hY l) (z M i))).sub
      hW (NoiseInt.sum hW (fun a => (r M • v) a) fun a => .of_field (hY (a :: l)) (z M i))
    refine h1.congr .rfl (.of_forall fun ω => ?_)
    simp only [hz, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, mul_assoc]
  have hsum : ∀ M, NoiseInt W P (fun p => ∑ i ∈ Finset.range (M + 1), d M i p) fun ω =>
      (Y l ω (x + v) - Y l ω x) - ∑ i ∈ Finset.range (M + 1), r M *
        ∑ a, v a * Y (a :: l) ω (x + ((i : ℝ) / ((M : ℝ) + 1)) • v) := fun M => by
    refine (NoiseInt.sum hW (fun _ : Fin (M + 1) => 1) fun i => hd M i).congr
      (.of_forall fun p => ?_) (.of_forall fun ω => ?_)
    · simp only [one_mul]
      exact Fin.sum_univ_eq_sum_range (fun i => d M i p) (M + 1)
    · simp only [one_mul]
      rw [Fin.sum_univ_eq_sum_range (fun i => Y l ω (z M (i + 1)) - Y l ω (z M i) -
        r M * ∑ a, v a * Y (a :: l) ω (z M i)) (M + 1), Finset.sum_sub_distrib,
        Finset.sum_range_sub fun i => Y l ω (z M i)]
      have e0 : z M 0 = x := by simp [z]
      have e1 : z M (M + 1) = x + v := by
        simp only [z]; push_cast; rw [hr1, one_smul]
      rw [e0, e1]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [z, r, mul_one_div]
  have hbound : ∀ M, ∫⁻ p, ENNReal.ofReal ((∑ i ∈ Finset.range (M + 1), d M i p) ^ 2)
      ∂noiseMeasure μ ≤ ENNReal.ofReal (B * ‖v‖ ^ 4 * r M ^ 2) := fun M => by
    calc _ ≤ ∫⁻ p, ENNReal.ofReal ((M : ℝ) + 1) * ∑ i ∈ Finset.range (M + 1),
          ENNReal.ofReal (d M i p ^ 2) ∂noiseMeasure μ := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := sq_sum_le_card_mul_sum_sq (s := Finset.range (M + 1)) (f := fun i => d M i p)
          simpa using this
      _ = ENNReal.ofReal ((M : ℝ) + 1) * ∑ i ∈ Finset.range (M + 1),
          ∫⁻ p, ENNReal.ofReal (d M i p ^ 2) ∂noiseMeasure μ := by
          have hm : ∀ i, AEMeasurable (fun p => ENNReal.ofReal (d M i p ^ 2)) (noiseMeasure μ) :=
            fun i => ((hdm M i).pow_const 2).ennreal_ofReal
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' _ fun i _ => hm i]
      _ ≤ ENNReal.ofReal ((M : ℝ) + 1) * ∑ _i ∈ Finset.range (M + 1),
          ENNReal.ofReal (B * ‖r M • v‖ ^ 4) :=
          mul_le_mul_right (Finset.sum_le_sum fun i _ => hB _ _) _
      _ = ENNReal.ofReal (B * ‖v‖ ^ 4 * r M ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity,
            ← ENNReal.ofReal_mul (by positivity), Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, norm_smul, Real.norm_of_nonneg (hr0 M).le]
          congr 1
          push_cast
          calc _ = (((M : ℝ) + 1) * r M) ^ 2 * (B * ‖v‖ ^ 4 * r M ^ 2) := by ring
            _ = _ := by rw [hr1]; ring
  have hB0' : Tendsto (fun M => B * ‖v‖ ^ 4 * r M ^ 2) atTop (𝓝 0) := by
    have h : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (h.pow 2).const_mul (B * ‖v‖ ^ 4)
  have hlim : ∀ ω, Tendsto (fun M : ℕ => (Y l ω (x + v) - Y l ω x) -
      ∑ i ∈ Finset.range (M + 1), r M *
        ∑ a, v a * Y (a :: l) ω (x + ((i : ℝ) / ((M : ℝ) + 1)) • v)) atTop
      (𝓝 ((Y l ω (x + v) - Y l ω x) -
        ∫ s in (0 : ℝ)..1, ∑ i, v i * Y (i :: l) ω (x + s • v))) := fun ω =>
    (tendsto_riemann (g := fun s => ∑ a, v a * Y (a :: l) ω (x + s • v))
      (by fun_prop)).const_sub _
  filter_upwards [ae_eq_zero_of_tendsto hW hsum hbound hB0' (.of_forall hlim)] with ω hω
  exact sub_eq_zero.1 hω

/-- The sum of the long shells and its derivatives, as fields for one noise. -/
theorem exists_jet {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NoiseSpace μ → Ω → ℝ} (hW : IsIsonormal W P) {Z : Ω → C(Plane, ℝ)}
    (hZ : IsFieldOf (partKernel (shells (Ioi n)) (streamKernel γ φ)) W P Z) :
    ∃ Y : List (Fin 2) → Ω → C(Plane, ℝ), Y [] = Z ∧
      (∀ l, IsFieldOf (jetKernel γ φ n l) W P (Y l)) ∧
      ∀ᵐ ω ∂P, ∀ l x v, Y l ω (x + v) - Y l ω x =
        ∫ s in (0 : ℝ)..1, ∑ i, v i * Y (i :: l) ω (x + s • v) := by
  set b := min γ (1 - γ) with hb
  have hb0 : 0 < b := lt_min hγ.1 (by linarith [hγ.2])
  have hb1 : γ ≤ 1 - b := by linarith [min_le_right γ (1 - γ)]
  have hγ0 := hγ.1
  have hγ1 := hγ.2
  have hsm := partialDeriv_smooth hφ.contDiff hφ.hasCompactSupport
  have hbd := fun l : List (Fin 2) =>
    exists_long_bound hμ hb0 (hsm l).1 (hsm l).2 ((l.length : ℝ) + 1)
  choose A hA hbd using hbd
  have hρ : ∀ l : List (Fin 2), |γ - l.length| ≤ (l.length : ℝ) + 1 := fun l => by
    have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have hρ1 : ∀ l : List (Fin 2), γ - l.length ≤ 1 - b := fun l => by
    have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    linarith
  have hex : ∀ l : List (Fin 2), ∃ Y : Ω → C(Plane, ℝ),
      IsFieldOf (jetKernel γ φ n l) W P Y ∧ (l = [] → Y = Z) := by
    intro l
    rcases eq_or_ne l [] with rfl | hl
    · exact ⟨Z, by rw [jetKernel_nil]; exact hZ, fun _ => rfl⟩
    have hlen : (1 : ℝ) ≤ l.length := by exact_mod_cast List.length_pos_iff.2 hl
    have hm : ∀ x, Measurable (jetKernel γ φ n l x) := fun x => by
      rw [jetKernel_of_ne hl]; exact measurable_longKernel (hsm l).1.continuous n x
    obtain ⟨Y, hY⟩ := FieldExists.proof μ Ω P W hW (jetKernel γ φ n l) (fun x => by
      refine (memLp_and_integral_le (hm x) (B := A l * (3 : ℝ) ^ (2 * (γ - l.length) * n))
        (mul_nonneg (hA l) (by positivity)) ?_).1
      rw [jetKernel_of_ne hl]
      exact (hbd l _ (hρ l) n x x).1 (by linarith)) 1 one_pos fun R =>
        ⟨A l * (3 : ℝ) ^ (2 * (γ - l.length - 1) * n), fun x _ y _ => by
          refine (memLp_and_integral_le ((hm x).sub (hm y))
            (mul_nonneg (mul_nonneg (hA l) (by positivity)) (by positivity)) ?_).2
          simp only [Pi.sub_apply, jetKernel_sub]
          refine ((hbd l _ (hρ l) n x y).2.1 (hρ1 l)).trans (le_of_eq ?_)
          rw [mul_one, Real.rpow_two]⟩
    exact ⟨Y, hY, fun h => absurd h hl⟩
  choose Y hY hY0 using hex
  refine ⟨Y, hY0 [] rfl, hY, ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∀ l, ∀ k : ℕ,
      Y l ω ((TopologicalSpace.denseSeq (Plane × Plane) k).1 +
        (TopologicalSpace.denseSeq (Plane × Plane) k).2) -
          Y l ω (TopologicalSpace.denseSeq (Plane × Plane) k).1 =
      ∫ s in (0 : ℝ)..1, ∑ i, (TopologicalSpace.denseSeq (Plane × Plane) k).2 i *
        Y (i :: l) ω ((TopologicalSpace.denseSeq (Plane × Plane) k).1 +
          s • (TopologicalSpace.denseSeq (Plane × Plane) k).2) := by
    refine ae_all_iff.2 fun l => ae_all_iff.2 fun k => ?_
    refine ae_segment hW hY l
      (B := A l * (3 : ℝ) ^ (2 * (γ - l.length - 2) * n))
      (mul_nonneg (hA l) (by positivity)) (fun x v => ?_) _ _
    simp only [jetKernel_remainder]
    exact (hbd l _ (hρ l) n x v).2.2 (hρ1 l)
  filter_upwards [h1] with ω h l x v
  have c1 : Continuous fun q : Plane × Plane => Y l ω (q.1 + q.2) - Y l ω q.1 := by fun_prop
  have c2 : Continuous fun q : Plane × Plane =>
      ∫ s in (0 : ℝ)..1, ∑ i, q.2 i * Y (i :: l) ω (q.1 + s • q.2) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    fun_prop
  have := Continuous.ext_on (TopologicalSpace.denseRange_denseSeq (Plane × Plane)) c1 c2
    (by rintro _ ⟨k, rfl⟩; exact h l k)
  exact congrFun this (x, v)

end PlanarASD.Kernels
