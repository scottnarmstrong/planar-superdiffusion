module

public import PlanarASD.Defs.Units
import PlanarASD.Proofs.Inverse.AssemblyBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The mesh squares of the large square

Tool for Proposition 13.7. For a triadic `l ≤ 1` the square `Λ = (-r^{-2}, r^{-2})²` is, up to a
null set, the union of the mesh squares of side `l` that are contained in the closure of `Λ`,
proof of Proposition 13.7. -/

public section

open MeasureTheory Set

namespace PlanarASD.Decay

private theorem index_eq {l a : ℝ} (hl : 0 < l) {k k' : ℤ} (h1 : |a - l * (k + 1 / 2)| < l / 2)
    (h2 : |a - l * (k' + 1 / 2)| < l / 2) : k = k' := by
  rw [abs_lt] at h1 h2
  have a1 : (k : ℝ) < k' + 1 := lt_of_mul_lt_mul_left (by linarith) hl.le
  have a2 : (k' : ℝ) < k + 1 := lt_of_mul_lt_mul_left (by linarith) hl.le
  have a1' : k < k' + 1 := by exact_mod_cast a1
  have a2' : k' < k + 1 := by exact_mod_cast a2
  omega

/-- Up to a null set, `Λ` is the union of its mesh squares of side `l`. -/
theorem exists_mesh {r l : ℝ} (hr : IsTriadic r) (hr1 : r ≤ 1) (hl : IsTriadic l) (hl1 : l ≤ 1) :
    ∃ K : Finset (Fin 2 → ℤ), (∀ k ∈ K, meshSquare l k ⊆ closedSquare 0 (2 * (r ^ 2)⁻¹) ∧
      openSquare (meshCentre l k) l ⊆ bigSquare r) ∧
      ∀ f : Plane → ℝ, IntegrableOn f (bigSquare r) →
        ∫ x in bigSquare r, f x = ∑ k ∈ K, ∫ x in openSquare (meshCentre l k) l, f x := by
  obtain ⟨m, rfl⟩ := hr
  obtain ⟨n, rfl⟩ := hl
  have h3 : (1 : ℝ) < 3 := by norm_num
  have hm : m ≤ 0 := (zpow_le_one_iff_right₀ h3).1 hr1
  have hn : n ≤ 0 := (zpow_le_one_iff_right₀ h3).1 hl1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (((3 : ℝ) ^ m) ^ 2)⁻¹ = (3 : ℝ) ^ n * N := by
    refine ⟨3 ^ (-2 * m - n).toNat, ?_⟩
    have e : ((-2 * m - n).toNat : ℤ) = -2 * m - n := Int.toNat_of_nonneg (by omega)
    push_cast
    rw [← zpow_natCast (3 : ℝ) (-2 * m - n).toNat, e, ← zpow_add₀ (by norm_num), ← zpow_natCast,
      ← zpow_mul, ← zpow_neg]
    congr 1
    push_cast
    ring
  set l : ℝ := (3 : ℝ) ^ n with hldef
  have hl : 0 < l := by positivity
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hN
      exact absurd hN (by positivity)
    · exact h
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  set K : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Ico (-(N : ℤ)) N with hK
  have hbig : bigSquare ((3 : ℝ) ^ m) = openSquare 0 (2 * (l * N)) := by rw [bigSquare, hN]
  rw [hbig, hN]
  have hmem : ∀ k ∈ K, ∀ i, -(l * N) ≤ l * k i ∧ l * (k i + 1) ≤ l * N := by
    intro k hk i
    have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hk i)
    have h1 : -(N : ℝ) ≤ k i := by exact_mod_cast h.1
    have h2 : (k i : ℝ) + 1 ≤ N := by exact_mod_cast h.2
    constructor
    · nlinarith
    · exact mul_le_mul_of_nonneg_left h2 hl.le
  have hsub : ∀ k ∈ K, openSquare (meshCentre l k) l ⊆ openSquare 0 (2 * (l * N)) := by
    intro k hk x hx i
    have h1 := abs_lt.1 (hx i)
    have h2 := hmem k hk i
    simp only [meshCentre] at h1
    simp only [PiLp.zero_apply, sub_zero]
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hdis : ∀ k k', k ≠ k' →
      Disjoint (openSquare (meshCentre l k) l) (openSquare (meshCentre l k') l) := by
    intro k k' h
    rw [Set.disjoint_left]
    exact fun x hx hx' => h (funext fun i => index_eq hl (hx i) (hx' i))
  have hms : ∀ k, MeasurableSet (openSquare (meshCentre l k) l) := fun k =>
    InverseAsm.measurableSet_openSquare _ _
  have hside : 0 < 2 * (l * N) := by positivity
  refine ⟨K, fun k hk => ⟨fun x hx i => ?_, hsub k hk⟩, fun f hf => ?_⟩
  · have h1 := mem_meshSquare.1 hx i
    have h2 := hmem k hk i
    simp only [PiLp.zero_apply, sub_zero]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hae : (⋃ k ∈ K, openSquare (meshCentre l k) l) =ᵐ[volume] openSquare 0 (2 * (l * N)) := by
      refine ae_eq_of_subset_of_measure_ge (iUnion₂_subset hsub) ?_
        (Finset.measurableSet_biUnion _ fun k _ => hms k).nullMeasurableSet
        (InverseAsm.volume_openSquare_ne_top _ hside)
      rw [measure_biUnion_finset (fun k _ k' _ h => hdis k k' h) fun k _ => hms k]
      simp only [InverseAsm.volume_openSquare _ hl, InverseAsm.volume_openSquare _ hside,
        Finset.sum_const, nsmul_eq_mul]
      have hc : K.card = (2 * N) ^ 2 := by
        rw [hK, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Int.card_Ico]
        congr 1
        omega
      rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast
      ring
    rw [← setIntegral_congr_set hae, integral_biUnion_finset K (fun k _ => hms k)
      (fun k _ k' _ h => hdis k k' h) fun k hk => hf.mono_set (hsub k hk)]

end PlanarASD.Decay
