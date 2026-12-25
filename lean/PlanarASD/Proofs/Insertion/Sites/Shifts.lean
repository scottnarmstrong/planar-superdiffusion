module

public import PlanarASD.Statements.Insertion.Typical
public import PlanarASD.Statements.Field.Shells
public import PlanarASD.Proofs.Insertion.Sites.ShellNorms
public import PlanarASD.Proofs.Insertion.Sites.Radii
import PlanarASD.Proofs.Insertion.Sites.ManyRadii
import PlanarASD.Proofs.Field.Shells.ShellShift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # The shift shell by shell, and "most radii" from `ManyRadii` (proof of Lemma 10.5)

What the three applications of (10.10) share: the functions that the shifts of the shells
add, and the passage from the bound for the number of large `X_R` to `MostRadii`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Sites

/-- `min(l/R, R/l)^κ` for `l = 3 ^ n` and `R = 3 ^ m`, as a function of `n - m`. -/
@[expose] noncomputable def weight (κ : ℝ) (j : ℤ) : ℝ := (3 : ℝ) ^ (-(κ * |(j : ℝ)|))

theorem weight_pos (κ : ℝ) (j : ℤ) : 0 < weight κ j := by unfold weight; positivity

theorem summable_weight' {κ : ℝ} (hκ : 0 < κ) : Summable (weight κ) := by
  have hr : (3 : ℝ) ^ (-κ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg : Summable fun n : ℕ => ((3 : ℝ) ^ (-κ)) ^ n :=
    summable_geometric_of_lt_one (by positivity) hr
  have e : ∀ n : ℕ, weight κ n = ((3 : ℝ) ^ (-κ)) ^ n := by
    intro n
    rw [weight, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Int.cast_natCast, Nat.abs_cast,
      neg_mul]
  refine Summable.of_nat_of_neg (hg.congr fun n => (e n).symm) (hg.congr fun n => ?_)
  rw [← e n]
  simp only [weight, Int.cast_neg, abs_neg]

theorem summable_shellNorm_mul {μ : Measure ℝ} (h : NoiseSpace μ) {κ : ℝ} (hκ : 0 < κ) (m : ℤ) :
    Summable fun n => shellNorm h n * weight κ (n - m) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (shellNorm_nonneg h n) (weight_pos _ _).le)
    (fun n => mul_le_mul_of_nonneg_right (shellNorm_le h n) (weight_pos _ _).le)
    (((summable_weight' hκ).comp_injective (sub_left_injective (b := m))).mul_left ‖h‖)

/-- The functions that the shifts of the shells add to the fields. -/
structure ShellFns (γ C : ℝ) (φ : Plane → ℝ) {μ : Measure ℝ} (h : NoiseSpace μ)
    (F : ℤ → Plane → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (F n)
  shell : ∀ n x, ∫ p, shellKernel γ φ x p * shellPart h n p ∂noiseMeasure μ = F n x
  stream : ∀ n x, ∫ p, streamKernel γ φ x p * shellPart h n p ∂noiseMeasure μ = F n x - F n 0
  deriv : ∀ n, ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j (F n) x‖ ≤
    C * (3 : ℝ) ^ ((γ - j) * n) * shellNorm h n
  incr : ∀ n, ∀ R : ℝ, 0 < R → ∀ x y : Plane, ‖x - y‖ ≤ 2 * R → |F n x - F n y| ≤
    C * shellNorm h n * R ^ γ * min (((3 : ℝ) ^ n / R) ^ γ) ((R / (3 : ℝ) ^ n) ^ (1 - γ))

theorem exists_shellFns {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ)
    (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : NoiseSpace μ, ∃ F, ShellFns γ C φ h F := by
  set b := min γ (1 - γ) with hb
  have hb0 : 0 < b := lt_min hγ.1 (by linarith [hγ.2])
  have hγb : γ ∈ Icc b (1 - b) := ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  obtain ⟨C, hC⟩ := ShellShift.proof φ μ hφ hμ b hb0 2
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun h => ?_⟩
  have key := fun n => hC γ hγb n (shellPart h n) (shellPart_ae_zero h n)
  choose F hF hshell hstream htilde hder hinc using key
  refine ⟨F, hF, hshell, hstream, fun n j hj x => ?_, fun n R hR x y hxy => ?_⟩
  · refine (hder n j hj x).trans ?_
    rw [norm_shellPart]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (shellNorm_nonneg h n)
  · refine (hinc n R hR x y hxy).trans ?_
    rw [norm_shellPart]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (shellNorm_nonneg h n)) (by positivity))
      (le_min (by positivity) (by positivity))

/-- **Most radii**, from (10.10): if the property fails only where `X_R > t`. -/
theorem exists_mostRadii {κ : ℝ} (hκ : 0 < κ) : ∃ T : ℝ, 8 ≤ T ∧ ∀ (μ : Measure ℝ)
    [IsFiniteMeasure μ] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P → ∀ (ι : Type) [Fintype ι]
    (k : ι → Plane → NoisePoint → ℝ) (X : ι → Ω → C(Plane, ℝ)), (∀ i, IsFieldOf (k i) W P (X i)) →
    ∀ (N : ℕ), 20 ≤ N → ∀ (Φ : ℤ → (ι → C(Plane, ℝ)) → ℝ) (A₁ : ℝ), 0 < A₁ →
    (∀ m ∈ radiusIndex N, Measurable (Φ m) ∧ (∀ f, 0 ≤ Φ m f) ∧
      ∫⁻ ω, ENNReal.ofReal (Φ m fun i => X i ω) ∂P ≤ ENNReal.ofReal A₁) →
    (∀ h : NoiseSpace μ, ∃ F : ι → C(Plane, ℝ),
      (∀ i x, ∫ p, k i x p * h p ∂noiseMeasure μ = F i x) ∧
      ∀ᵐ ω ∂P, ∀ m ∈ radiusIndex N, |Φ m (fun i => X i ω + F i) - Φ m fun i => X i ω| ≤
        A₁ * ∑' n : ℤ, shellNorm h n * weight κ (n - m)) →
    ∀ (Good : ℝ → Ω → Prop), (∀ᵐ ω ∂P, ∀ m ∈ radiusIndex N, ¬ Good ((3 : ℝ) ^ m) ω →
      T * A₁ < Φ m fun i => X i ω) →
    MostRadii P ((3 : ℝ) ^ (-(N : ℤ))) Good := by
  obtain ⟨c, hc, hMR⟩ := ManyRadii.proof κ hκ
  refine ⟨max 8 (√(400 / c)), le_max_left _ _, ?_⟩
  intro μ _ Ω _ P _ W hW ι _ k X hX N hN Φ A₁ hA₁ hΦ hLip Good hGood
  set T := max 8 (√(400 / c)) with hT
  have ht : 8 * A₁ ≤ T * A₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) hA₁.le
  have h := hMR μ Ω P W hW ι k X hX (radiusIndex N) Φ A₁ hA₁ hΦ (fun h => by
    obtain ⟨F, hF, hae⟩ := hLip h
    refine ⟨F, hF, ?_⟩
    filter_upwards [hae] with ω hω m hm
    refine (hω m hm).trans_eq ?_
    congr 1
    refine tsum_congr fun n => ?_
    simp only [weight, Int.cast_sub]) (T * A₁) ht
  refine mostRadii_of_index ?_
  have hsub : ∀ᵐ ω ∂P, (radiusIndex N).card ≤
      4 * {m ∈ (radiusIndex N : Set ℤ) | ¬ Good ((3 : ℝ) ^ m) ω}.ncard →
      (radiusIndex N).card ≤
        4 * {m ∈ (radiusIndex N : Set ℤ) | T * A₁ < Φ m fun i => X i ω}.ncard := by
    filter_upwards [hGood] with ω hω hcard
    refine hcard.trans (Nat.mul_le_mul_left 4 (ncard_le_ncard (fun m hm => ?_)
      ((radiusIndex N).finite_toSet.sep _)))
    exact ⟨hm.1, hω m hm.1 hm.2⟩
  refine (measure_mono_ae hsub).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  refine two_exp_le (by omega) ?_
  have e : T * A₁ / A₁ = T := by field_simp
  rw [e]
  have h1 : 400 / c ≤ T ^ 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 400 / c by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  rw [div_le_iff₀ hc] at h1
  have h2 : (N : ℝ) ≤ 40 * (radiusIndex N).card := by exact_mod_cast card_radiusIndex hN
  have h3 := mul_le_mul_of_nonneg_right h1
    (show (0 : ℝ) ≤ (radiusIndex N).card from Nat.cast_nonneg _)
  nlinarith

end PlanarASD.Sites
