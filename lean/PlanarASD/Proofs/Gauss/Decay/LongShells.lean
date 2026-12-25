module

public import PlanarASD.Statements.Background.Gauss.Shift
public import PlanarASD.Proofs.Gauss.Decay.Kernels
import PlanarASD.Proofs.Gauss.Decay.Linear
import PlanarASD.Proofs.Gauss.Decay.Sobolev
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import PlanarASD.Proofs.Gauss.Chaining.FieldExists
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # The long shells are a small part of an observation in a disk

For `DecayOfCorrelations.Stmt`: step `u.longHS`, proof of Lemma 4.6. For each realization
of the long shells one takes the shift of the cut-off of their sum (`SmoothShift`), and uses
Bessel's inequality and (4.4) (`LongShells`). -/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD.Decay

/-- The derivatives of a cut-off of `g`, centred at `z`, are bounded by those of `g`. -/
private theorem norm_iteratedFDeriv_cutoff_le {χ g : Plane → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hsupp : tsupport χ ⊆ Metric.closedBall 0 2) {B N : ℝ} (hB : 0 ≤ B)
    (hN : 0 ≤ N) (hχb : ∀ i ≤ 2, ∀ v, ‖iteratedFDeriv ℝ i χ v‖ ≤ B) (z : Plane)
    (hgb : ∀ i ≤ 2, ∀ x ∈ Metric.closedBall z 2, ‖iteratedFDeriv ℝ i g x‖ ≤ N) :
    tsupport (fun x => χ (x - z) * g x) ⊆ Metric.closedBall z 2 ∧
      ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j (fun x => χ (x - z) * g x) x‖ ≤ 4 * B * N := by
  have hsup : tsupport (fun x => χ (x - z) * g x) ⊆ Metric.closedBall z 2 := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have h1 : x - z ∈ tsupport χ := subset_tsupport χ (left_ne_zero_of_mul hx)
    simpa [dist_eq_norm] using hsupp h1
  refine ⟨hsup, fun j hj x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall z 2
  swap
  · have h0 : iteratedFDeriv ℝ j (fun x => χ (x - z) * g x) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (hsup (tsupport_iteratedFDeriv_subset j h))
    rw [h0, norm_zero]
    positivity
  have hχz : ContDiff ℝ (⊤ : ℕ∞) fun x => χ (x - z) := hχ.comp (contDiff_id.sub contDiff_const)
  refine (norm_iteratedFDeriv_mul_le hχz hg x (n := j)
    (WithTop.coe_le_coe.mpr le_top)).trans ?_
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => χ (x - z)) x‖ *
        ‖iteratedFDeriv ℝ (j - i) g x‖ ≤ (j.choose i : ℝ) * (B * N) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, iteratedFDeriv_comp_sub]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hχb i (hij.trans hj) _) (hgb _ ((Nat.sub_le _ _).trans hj) x hx)
        (norm_nonneg _) hB) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB hN)
  exact_mod_cast Nat.pow_le_pow_right two_pos hj

variable (hKI : KernelIncrement.Stmt) (hLS : LongShells.Stmt) (hSS : SmoothShift.Stmt)
  {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ)

include hKI hLS hSS hφ hμ

/-- The estimate at the unit scale: a disk of radius one and the shells `l > 3 ^ k`. -/
private theorem longShells_unit (b : ℝ) (hb : 0 < b) (n₁ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ ∈ Icc b (1 - b), ∀ gx : Plane → NoiseSpace μ,
      (∀ x, gx x =ᵐ[noiseMeasure μ] streamKernel γ φ x) → ∀ k : ℤ, -(n₁ : ℤ) ≤ k →
      ∀ (z : Plane) (N : ℕ) (e : Fin N → NoiseSpace μ), Orthonormal ℝ e →
      (∀ i, e i ∈ Submodule.span ℝ ((fun x => gx x - gx z) '' Metric.closedBall z 1)) →
      ∑ i, ‖restr (shells (Ioi k)) (measurableSet_shells _) (e i)‖ ^ 2 ≤
        C * (3 : ℝ) ^ (-((1 - γ) * 2 * k)) := by
  obtain ⟨CKI, hCKI⟩ := hKI φ μ hφ hμ b hb
  obtain ⟨CSS, hCSS⟩ := hSS φ μ hφ hμ b hb
  obtain ⟨CLS, hCLS⟩ := hLS φ μ hφ hμ b hb 2 2 n₁ 2
  obtain ⟨K, hK, hsob⟩ := exists_sobolevSq_two_le
  let χ : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (χ : Plane → ℝ) := χ.contDiff
  have hχt : tsupport (χ : Plane → ℝ) ⊆ Metric.closedBall 0 2 := χ.tsupport_eq.subset
  have hbounds : ∀ i : ℕ, ∃ B : ℝ, ∀ v, ‖iteratedFDeriv ℝ i (χ : Plane → ℝ) v‖ ≤ B := fun i =>
    (χ.hasCompactSupport.iteratedFDeriv i).exists_bound_of_continuous
      (hχs.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  choose Bi hBi using hbounds
  set B : ℝ := |Bi 0| + |Bi 1| + |Bi 2| with hB
  have hB0 : 0 ≤ B := by positivity
  have hχb : ∀ i ≤ 2, ∀ v, ‖iteratedFDeriv ℝ i (χ : Plane → ℝ) v‖ ≤ B := by
    intro i hi v
    refine (hBi i v).trans ((le_abs_self _).trans ?_)
    have h0 := abs_nonneg (Bi 0)
    have h1 := abs_nonneg (Bi 1)
    have h2 := abs_nonneg (Bi 2)
    interval_cases i <;> linarith
  refine ⟨CSS * (K * (4 * B) ^ 2) * max CLS 0, by positivity,
    fun γ hγ gx hgx k hk z N e he hspan => ?_⟩
  have hγ0 : 0 < γ := hb.trans_le hγ.1
  have hγ1 : γ < 1 := lt_of_le_of_lt hγ.2 (by linarith)
  obtain ⟨Ω, mΩ, P, W, hP, hW⟩ :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : NoiseSpace μ → Ω → ℝ),
        IsProbabilityMeasure P ∧ IsIsonormal W P := by
    have := noiseSpace_secondCountable μ
    exact exists_isonormal (NoiseSpace μ)
  set S : Set NoisePoint := shells (Ioi k) with hS
  have hSm : MeasurableSet S := measurableSet_shells _
  set ker : Plane → NoisePoint → ℝ := partKernel S (streamKernel γ φ) with hker
  have hst : ∀ x, MemLp (streamKernel γ φ x) 2 (noiseMeasure μ) := fun x =>
    (hCKI γ hγ x x).2.1
  have hkm : ∀ x, MemLp (ker x) 2 (noiseMeasure μ) := fun x => (hst x).indicator hSm
  have hhol : ∀ x y, ∫ p, (ker x p - ker y p) ^ 2 ∂noiseMeasure μ ≤ CKI * ‖x - y‖ ^ (2 * γ) := by
    intro x y
    refine le_trans ?_ (hCKI γ hγ x y).2.2
    refine integral_mono ((hkm x).sub (hkm y)).integrable_sq
      ((hst x).sub (hst y)).integrable_sq fun p => ?_
    by_cases hp : p ∈ S
    · simp only [hker, partKernel, Set.indicator_of_mem hp, le_refl]
    · simp only [hker, partKernel, Set.indicator_of_notMem hp, sub_self]
      rw [zero_pow two_ne_zero]
      exact sq_nonneg _
  obtain ⟨Z, hZ⟩ := FieldExists.proof μ Ω P W hW ker hkm γ hγ0
    (fun _ => ⟨CKI, fun x _ y _ => hhol x y⟩)
  set p : Plane → NoiseSpace μ := fun x => restr S hSm (gx x) with hp
  have hpker : ∀ x, p x =ᵐ[noiseMeasure μ] ker x := by
    intro x
    filter_upwards [restr_coeFn S hSm (gx x), hgx x] with q h1 h2
    rw [hp]
    simp only [h1, hker, partKernel]
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, h2]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
  have hZW : ∀ x, (fun ω => Z ω x) =ᵐ[P] W (p x) := by
    intro x
    obtain ⟨g, hg, hZg⟩ := hZ.eval x
    have : g = p x := Lp.ext (hg.trans (hpker x).symm)
    rwa [this] at hZg
  -- smoothness of the long shells and the bound of their derivatives
  have hsmooth : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (Z ω) := by
    have hm : ∀ m : ℕ, ∀ᵐ ω ∂P, ContDiff ℝ m (Z ω) := by
      intro m
      obtain ⟨Cm, hCm⟩ := hLS φ μ hφ hμ b hb m 2 n₁ 2
      exact (hCm γ hγ Ω P W hW k Z hk hZ).1
    filter_upwards [ae_all_iff.mpr hm] with ω hω
    exact contDiff_infty.mpr hω
  obtain ⟨Nz, hNz, hNb, hNi⟩ := (hCLS γ hγ Ω P W hW k Z hk hZ).2 z
  -- the coefficients of the family
  have hrep : ∀ i, ∃ l : Plane →₀ ℝ, (l.support : Set Plane) ⊆ Metric.closedBall z 1 ∧
      ∑ a ∈ l.support, l a • (gx a - gx z) = e i := by
    intro i
    obtain ⟨l, hl, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp (hspan i)
    exact ⟨l, (Finsupp.mem_supported ℝ l).mp hl, by
      rw [← hsum, Finsupp.linearCombination_apply]
      rfl⟩
  choose l hl hsum using hrep
  have hrestr : ∀ i, restr S hSm (e i) = ∑ a ∈ (l i).support, l i a • (p a - p z) := by
    intro i
    rw [← hsum i, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, map_sub]
  have hWe : ∀ i, ∀ᵐ ω ∂P, W (restr S hSm (e i)) ω =
      ∑ a ∈ (l i).support, l i a * (Z ω a - Z ω z) := by
    intro i
    have h1 := sum_ae hW (l i).support (l i) fun a => p a - p z
    rw [← hrestr i] at h1
    have h2 : ∀ᵐ ω ∂P, ∀ a ∈ (l i).support, W (p a - p z) ω = Z ω a - Z ω z := by
      refine (eventually_all_finset _).mpr fun a _ => ?_
      filter_upwards [Chaining.isonormal_sub_ae hW (p a) (p z), hZW a, hZW z] with ω e1 e2 e3
      rw [e1, e2, e3]
    filter_upwards [h1, h2] with ω e1 e2
    rw [e1]
    exact Finset.sum_congr rfl fun a ha => by rw [e2 a ha]
  -- the shift, for each realization
  have hpt : ∀ᵐ ω ∂P, ∑ i, W (restr S hSm (e i)) ω ^ 2 ≤
      CSS * (K * (4 * B) ^ 2) * Nz ω ^ 2 := by
    filter_upwards [hsmooth, hNb, ae_all_iff.mpr hWe] with ω hsm hN hwe
    set N' : ℝ := max (Nz ω) 0 with hN'
    have hN'0 : 0 ≤ N' := le_max_right _ _
    set g : Plane → ℝ := fun y => Z ω y - Z ω z with hg
    have hgs : ContDiff ℝ (⊤ : ℕ∞) g := hsm.sub contDiff_const
    set F : Plane → ℝ := fun x => χ (x - z) * g x with hF
    have hFs : ContDiff ℝ (⊤ : ℕ∞) F := (hχs.comp (contDiff_id.sub contDiff_const)).mul hgs
    obtain ⟨hFt, hFb⟩ := norm_iteratedFDeriv_cutoff_le hχs hgs hχt hB0 hN'0 hχb z
      (fun i hi x hx => (hN i hi x hx).trans (le_max_left _ _))
    have hFc : HasCompactSupport F :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z 2)
        ((subset_tsupport F).trans hFt)
    obtain ⟨h, hhn, hhF⟩ := (hCSS γ hγ F hFs hFc).1
    have hF1 : ∀ x ∈ Metric.closedBall z 1, F x = Z ω x - Z ω z := by
      intro x hx
      have : χ (x - z) = 1 := χ.one_of_mem_closedBall (by
        simpa [dist_eq_norm, χ] using hx)
      simp only [hF, hg, this, one_mul]
    have hFz : F z = 0 := by simp [hF, hg]
    have hin : ∀ x, ⟪gx x, h⟫ = F x - F 0 := by
      intro x
      rw [inner_eq_integral, ← hhF x]
      refine integral_congr_ae ?_
      filter_upwards [hgx x] with q hq
      rw [hq]
    have hei : ∀ i, ⟪e i, h⟫ = W (restr S hSm (e i)) ω := by
      intro i
      rw [hwe i]
      conv_lhs => rw [← hsum i]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [real_inner_smul_left, inner_sub_left, hin, hin, sub_sub_sub_cancel_right, hFz,
        sub_zero, hF1 a (hl i ha)]
    have hbessel : ∑ i, ⟪e i, h⟫ ^ 2 ≤ ‖h‖ ^ 2 := by
      refine le_trans (le_of_eq ?_) (he.sum_inner_products_le h (s := Finset.univ))
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    have hsobF : sobolevSq 2 F ≤ ENNReal.ofReal (K * (4 * B * N') ^ 2) :=
      hsob F hFs z hFt _ (by positivity) hFb
    have hnorm : ‖h‖ ^ 2 ≤ CSS * (K * (4 * B * N') ^ 2) := by
      have h1 : ‖h‖ₑ ^ 2 ≤ CSS * ENNReal.ofReal (K * (4 * B * N') ^ 2) :=
        hhn.trans (mul_le_mul_right
          ((homSobolevSq_le_sobolevSq_two hγ0.le hγ1.le F).trans hsobF) _)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg h), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul CSS.coe_nonneg] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hN2 : N' ^ 2 ≤ Nz ω ^ 2 := by
      rcases le_total (Nz ω) 0 with h0 | h0
      · rw [hN', max_eq_right h0]
        nlinarith
      · rw [hN', max_eq_left h0]
    calc ∑ i, W (restr S hSm (e i)) ω ^ 2 = ∑ i, ⟪e i, h⟫ ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hei]
      _ ≤ CSS * (K * (4 * B * N') ^ 2) := hbessel.trans hnorm
      _ = CSS * (K * (4 * B) ^ 2) * N' ^ 2 := by ring
      _ ≤ CSS * (K * (4 * B) ^ 2) * Nz ω ^ 2 :=
          mul_le_mul_of_nonneg_left hN2 (by positivity)
  -- expectation
  set A : ℝ := CSS * (K * (4 * B) ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hint : ∀ i, Integrable (fun ω => W (restr S hSm (e i)) ω ^ 2) P := fun i =>
    (hW.memLp _).integrable_sq
  have hlhs : ∑ i, ‖restr S hSm (e i)‖ ^ 2 = ∫ ω, ∑ i, W (restr S hSm (e i)) ω ^ 2 ∂P := by
    rw [integral_finsetSum _ fun i _ => hint i]
    exact Finset.sum_congr rfl fun i _ => (integral_sq_eq hW _).symm
  have hrhs0 : 0 ≤ max CLS 0 * (3 : ℝ) ^ (-((1 - γ) * 2 * k)) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _)
  have hfin : ENNReal.ofReal (∑ i, ‖restr S hSm (e i)‖ ^ 2) ≤
      ENNReal.ofReal (A * (max CLS 0 * (3 : ℝ) ^ (-((1 - γ) * 2 * k)))) := by
    rw [hlhs, ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => hint i)
      (Eventually.of_forall fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc ∫⁻ ω, ENNReal.ofReal (∑ i, W (restr S hSm (e i)) ω ^ 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal A * ‖Nz ω‖ₑ ^ 2 ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt] with ω hω
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
            ← ENNReal.ofReal_mul hA0]
          exact ENNReal.ofReal_le_ofReal hω
      _ = ENNReal.ofReal A * ∫⁻ ω, ‖Nz ω‖ₑ ^ 2 ∂P :=
          lintegral_const_mul _ (hNz.enorm.pow_const 2)
      _ ≤ ENNReal.ofReal A *
            ENNReal.ofReal (max CLS 0 * (3 : ℝ) ^ (-((1 - γ) * 2 * k))) := by
          refine mul_le_mul_right (hNi.trans (ENNReal.ofReal_le_ofReal ?_)) _
          push_cast
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by norm_num) _)
      _ = _ := (ENNReal.ofReal_mul hA0).symm
  refine ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA0 hrhs0)).mp hfin).trans (le_of_eq ?_)
  simp only [hA]
  ring

/-- **Step `u.longHS`**, proof of Lemma 4.6: for an orthonormal family of observations in a disk of
radius `r`, the parts in the shells `l > 3 ^ n` with `3 ^ n ≥ c₀ r` have a small sum of squares. -/
theorem longShells_le (b : ℝ) (hb : 0 < b) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ ∈ Icc b (1 - b), ∀ gx : Plane → NoiseSpace μ,
      (∀ x, gx x =ᵐ[noiseMeasure μ] streamKernel γ φ x) → ∀ (r : ℝ) (n : ℤ), 0 < r →
      c₀ * r ≤ (3 : ℝ) ^ n → ∀ (z : Plane) (N : ℕ) (e : Fin N → NoiseSpace μ), Orthonormal ℝ e →
      (∀ i, e i ∈ Submodule.span ℝ ((fun x => gx x - gx z) '' Metric.closedBall z r)) →
      ∑ i, ‖restr (shells (Ioi n)) (measurableSet_shells _) (e i)‖ ^ 2 ≤
        C * (r / (3 : ℝ) ^ n) ^ (2 * (1 - γ)) := by
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show 0 < c₀ / 3 by positivity)
    (show (1 / 3 : ℝ) < 1 by norm_num)
  obtain ⟨C, hC, hunit⟩ := longShells_unit hKI hLS hSS hφ hμ b hb n₁
  refine ⟨9 * C, by positivity, fun γ hγ gx hgx r n hr hrn z N e he hspan => ?_⟩
  have hγ0 : 0 < γ := hb.trans_le hγ.1
  have hγ1 : γ < 1 := lt_of_le_of_lt hγ.2 (by linarith)
  obtain ⟨m', hm'⟩ := exists_mem_Ioc_zpow hr (show (1 : ℝ) < 3 by norm_num)
  set m : ℤ := m' + 1 with hm
  have hrm : r ≤ (3 : ℝ) ^ m := hm'.2
  have hm3 : (3 : ℝ) ^ m ≤ 3 * r := by
    rw [hm, zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    linarith [hm'.1]
  have hpos : (0 : ℝ) < 3 ^ m := zpow_pos (by norm_num) _
  have hposn : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have hk : -(n₁ : ℤ) ≤ n - m := by
    have h1 : (3 : ℝ) ^ (-(n₁ : ℤ)) < 3 ^ (n - m) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_eq_one_div, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
      refine hn₁.trans_le ?_
      rw [div_le_div_iff₀ (by norm_num) hpos]
      nlinarith [mul_le_mul_of_nonneg_left hm3 hc₀.le]
    exact ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h1).le
  set w : Plane := ((3 : ℝ) ^ m)⁻¹ • z with hw
  have hdil : ∀ x, dil m (gx x) = ((3 : ℝ) ^ m) ^ γ • gx (((3 : ℝ) ^ m)⁻¹ • x) := by
    intro x
    refine Lp.ext ?_
    filter_upwards [dil_coeFn m (gx x),
      (measurePreserving_shiftShell (μ := μ) m).quasiMeasurePreserving.ae (hgx x),
      Lp.coeFn_smul (((3 : ℝ) ^ m) ^ γ) (gx (((3 : ℝ) ^ m)⁻¹ • x)),
      hgx (((3 : ℝ) ^ m)⁻¹ • x), ae_scale_mem hμ] with q h1 h2 h3 h4 h5
    have hq : (0 : ℝ) ≤ q.2.1 := le_trans (by norm_num) h5.1
    rw [h1, Function.comp_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul]
    unfold streamKernel
    rw [shellKernel_shiftShell γ φ m x hq, shellKernel_shiftShell γ φ m 0 hq, smul_zero, mul_sub]
  have hspan' : ∀ i, dil m (e i) ∈
      Submodule.span ℝ ((fun x => gx x - gx w) '' Metric.closedBall w 1) := by
    intro i
    have hmap : Submodule.span ℝ ((fun x => gx x - gx z) '' Metric.closedBall z r) ≤
        (Submodule.span ℝ ((fun x => gx x - gx w) '' Metric.closedBall w 1)).comap
          (dil m).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearIsometry.coe_toLinearMap]
      rw [map_sub, hdil, hdil, ← smul_sub]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨((3 : ℝ) ^ m)⁻¹ • x, ?_, rfl⟩)
      rw [Metric.mem_closedBall, hw, dist_smul₀, norm_inv, Real.norm_of_nonneg hpos.le,
        inv_mul_le_iff₀ hpos, mul_one]
      exact (Metric.mem_closedBall.mp hx).trans hrm
    exact hmap (hspan i)
  have he' : Orthonormal ℝ fun i => dil m (e i) := he.comp_linearIsometry (dil m)
  have h := hunit γ hγ gx hgx (n - m) hk w N _ he' hspan'
  have hnorm : ∀ i, ‖restr (shells (Ioi n)) (measurableSet_shells _) (e i)‖ =
      ‖restr (shells (Ioi (n - m))) (measurableSet_shells _) (dil m (e i))‖ := by
    intro i
    rw [← dil_restr, LinearIsometry.norm_map]
  simp_rw [hnorm]
  refine h.trans ?_
  have hpow : (3 : ℝ) ^ (-((1 - γ) * 2 * ((n - m : ℤ) : ℝ))) =
      ((3 : ℝ) ^ m / 3 ^ n) ^ (2 * (1 - γ)) := by
    rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), ← Real.rpow_intCast 3 (m - n),
      ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have h9 : (3 : ℝ) ^ (2 * (1 - γ)) ≤ 9 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show 2 * (1 - γ) ≤ 2 by linarith)).trans_eq ?_
    rw [Real.rpow_two]
    norm_num
  have hle : ((3 : ℝ) ^ m / 3 ^ n) ^ (2 * (1 - γ)) ≤ 9 * (r / (3 : ℝ) ^ n) ^ (2 * (1 - γ)) := by
    have h1 : (3 : ℝ) ^ m / 3 ^ n ≤ 3 * (r / 3 ^ n) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hm3 hposn.le
    refine (Real.rpow_le_rpow (by positivity) h1 (by linarith)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg (by positivity) _)
  rw [hpow]
  calc C * ((3 : ℝ) ^ m / 3 ^ n) ^ (2 * (1 - γ))
      ≤ C * (9 * (r / (3 : ℝ) ^ n) ^ (2 * (1 - γ))) := mul_le_mul_of_nonneg_left hle hC
    _ = 9 * C * (r / (3 : ℝ) ^ n) ^ (2 * (1 - γ)) := by ring

end PlanarASD.Decay
