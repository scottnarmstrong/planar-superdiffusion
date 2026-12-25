module

public import PlanarASD.Statements.Background.Gauss.Noise
public import PlanarASD.Statements.Background.Gauss.Shift
public import PlanarASD.Statements.Field.Products
public import PlanarASD.Statements.Field.Stream
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import PlanarASD.Proofs.Gauss.Isonormal.Basic

/-! # The product inequality for regions of the field, and annuli

Proof of `ProductAnnuli.Stmt` (Lemma 4.7(i)) from the product inequality, the decay
of correlations and `IncrementEvents`. The general step `product_le_of_regions` is also used for
squares. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

/-- The bound is symmetric in the two spaces. -/
theorem HSLe.symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G G' : Submodule ℝ H} {c : ℝ} (h : HSLe G G' c) : HSLe G' G c := by
  intro m n e e' he he' h1 h2
  rw [Finset.sum_comm]
  refine (le_of_eq ?_).trans (h n m e' e he' he h2 h1)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]

/-- The correlations are at most the Hilbert-Schmidt norm, §4.3. -/
theorem HSLe.inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G G' : Submodule ℝ H} {c : ℝ} (h : HSLe G G' c) (hc : 0 ≤ c) {g g' : H} (hg : g ∈ G)
    (hg' : g' ∈ G') : |⟪g, g'⟫| ≤ c * (‖g‖ * ‖g'‖) := by
  rcases eq_or_ne g 0 with rfl | h0
  · simp
  rcases eq_or_ne g' 0 with rfl | h0'
  · simp
  have o : ∀ v : H, v ≠ 0 → Orthonormal ℝ fun _ : Fin 1 => ‖v‖⁻¹ • v := fun v hv =>
    ⟨fun _ => by simp [norm_smul, norm_ne_zero_iff.2 hv],
      fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have := h 1 1 _ _ (o g h0) (o g' h0') (fun _ => G.smul_mem _ hg) fun _ => G'.smul_mem _ hg'
  simp only [Finset.univ_unique, Finset.sum_singleton, real_inner_smul_left,
    real_inner_smul_right] at this
  have h2 := abs_le_of_sq_le_sq this hc
  have hpos : 0 < ‖g‖ * ‖g'‖ := by positivity
  have e : ⟪g, g'⟫ = (‖g'‖⁻¹ * (‖g‖⁻¹ * ⟪g, g'⟫)) * (‖g‖ * ‖g'‖) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hpos]
  gcongr

/-- The product inequality for functions of the increments in regions `K i` around `z i`. -/
theorem product_le_of_regions (hP : ProductInequality.Stmt) (hI : IncrementEvents.Stmt)
    {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)} (hψ : IsStream φ μ γ P ψ)
    {ι : Type} [Fintype ι] (z : ι → Plane) (K : ι → Set Plane) (ρ : ι → ι → ℝ) {q : ℝ}
    (hq : 1 ≤ q) (hρ : ∀ i j, ρ i j = ρ j i) (hρ₀ : ∀ i j, 0 ≤ ρ i j)
    (hK : ∀ i j, 1 ≤ ρ i j ∨
      HSLe (incSpace μ γ φ (z i) (K i)) (incSpace μ γ φ (z j) (K j)) (ρ i j))
    (hsum : ∀ i, ∑ j, ρ i j ≤ q) (F : ι → C(Plane, ℝ) → ℝ≥0∞) (hF : ∀ i, Measurable (F i))
    (hdep : ∀ i, DependsOnInc (z i) (K i) (F i)) :
    ∫⁻ ω, ∏ i, F i (ψ ω) ∂P ≤ ∏ i, (∫⁻ ω, F i (ψ ω) ^ q ∂P) ^ (1 / q) := by
  obtain ⟨W, hW, hψ⟩ := hψ
  have := noiseSpace_secondCountable μ
  choose F' hF' hae using fun i => (hI φ μ γ Ω P W ψ hW (.inl hψ) (z i) (K i)).2 (F i) (hF i)
    (hdep i)
  let e := (Fintype.equivFin ι).symm
  have key := hP (NoiseSpace μ) Ω P W hW (Fintype.card ι)
    (fun i => incSpace μ γ φ (z (e i)) (K (e i))) (fun i j => ρ (e i) (e j)) q hq
    (fun i j => hρ _ _) (fun i j => hρ₀ _ _) (fun i j g hg h hh => by
      rcases hK (e i) (e j) with h1 | h1
      · calc |⟪g, h⟫| ≤ 1 * (‖g‖ * ‖h‖) := by simpa using abs_real_inner_le_norm g h
          _ ≤ _ := by gcongr
      · exact h1.inner_le (hρ₀ _ _) hg hh)
    (fun i => (Equiv.sum_comp e fun j => ρ (e i) j).trans_le (hsum _)) (fun i => F' (e i))
    fun i => hF' (e i)
  rw [Equiv.prod_comp e fun i => (∫⁻ ω, F' i (fun g => W g ω) ^ q ∂P) ^ (1 / q)] at key
  simp_rw [fun ω => Equiv.prod_comp e fun i => F' i (fun g => W g ω)] at key
  have hall := ae_all_iff.2 hae
  calc ∫⁻ ω, ∏ i, F i (ψ ω) ∂P = ∫⁻ ω, ∏ i, F' i (fun g => W g ω) ∂P :=
        lintegral_congr_ae (hall.mono fun ω hω => (Finset.prod_congr rfl fun i _ => hω i).symm)
    _ ≤ _ := key
    _ = _ := Finset.prod_congr rfl fun i _ => by
        rw [lintegral_congr_ae (g := fun ω => F i (ψ ω) ^ q)
          ((hae i).mono fun ω hω => by simp only [hω])]

private theorem summable_pow_natAbs {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun d : ℤ => r ^ d.natAbs :=
  Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one h0 h1)
    (by simpa using summable_geometric_of_lt_one h0 h1)

/-- Lemma 4.7(i). -/
theorem ProductAnnuli.proof_of (hP : ProductInequality.Stmt) (hD : DecayOfCorrelations.Stmt)
    (hI : IncrementEvents.Stmt) : ProductAnnuli.Stmt := by
  intro φ μ _ hφ hμ b hb a
  obtain ⟨C, hC, hdec⟩ := hD φ μ hφ hμ b hb
  set r : ℝ := (3 : ℝ) ^ (-(b / 2)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set M : ℝ := C * (r ^ a)⁻¹ + (r ^ (a + 3))⁻¹ with hM
  have hM0 : 0 < M := by positivity
  have hs := summable_pow_natAbs hr0.le hr1
  refine ⟨max 1 (M * ∑' d : ℤ, r ^ d.natAbs), le_max_left _ _, ?_⟩
  intro γ hγ Ω _ P _ ψ hψ z J F hF hdep
  set ξ := min γ (1 - γ) / 2 with hξ
  have hξb : b / 2 ≤ ξ := by
    have : b ≤ min γ (1 - γ) := le_min hγ.1 (by linarith [hγ.2])
    linarith
  let A : ℤ → Set Plane := fun j => {x | (3 : ℝ) ^ j ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ (3 : ℝ) ^ (j + a)}
  -- the bound for two annuli that are far apart
  have far : ∀ j j' : ℤ, j + a + 3 ≤ j' →
      HSLe (incSpace μ γ φ z (A j)) (incSpace μ γ φ z (A j')) (M * r ^ (j - j').natAbs) := by
    intro j j' hjj
    have h3 : (0 : ℝ) < 3 := by norm_num
    have h10 : 10 * (3 : ℝ) ^ (j + a) ≤ 3 ^ j' := by
      calc 10 * (3 : ℝ) ^ (j + a) ≤ 3 ^ (3 : ℤ) * 3 ^ (j + a) := by gcongr; norm_num
        _ = 3 ^ (j + a + 3) := by rw [← zpow_add₀ h3.ne']; ring_nf
        _ ≤ 3 ^ j' := zpow_le_zpow_right₀ (by norm_num) hjj
    have h := (hdec γ hγ z z _ _ (by positivity) h10).1 (by rw [sub_self, norm_zero]; positivity)
    refine h.mono (incSpace_mono fun x hx => ?_) (incSpace_mono fun x hx => ?_) (by positivity) ?_
    · simpa [dist_eq_norm] using hx.2
    · simpa [dist_eq_norm] using hx.1
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j' - j - a by omega)
      have hn : (j - j').natAbs = m + a := by omega
      have e1 : (3 : ℝ) ^ (j + a) / 3 ^ j' = 3 ^ (-(m : ℝ)) := by
        rw [← zpow_sub₀ h3.ne', show j + a - j' = -(m : ℤ) by omega, ← Real.rpow_intCast]
        push_cast; rfl
      have e2 : ((3 : ℝ) ^ (-(m : ℝ))) ^ ξ ≤ r ^ m := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul h3.le, ← Real.rpow_mul h3.le]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      rw [e1, hn]
      calc C * ((3 : ℝ) ^ (-(m : ℝ))) ^ ξ ≤ C * r ^ m := by gcongr
        _ = C * (r ^ a)⁻¹ * r ^ (m + a) := by rw [pow_add]; field_simp
        _ ≤ M * r ^ (m + a) := by gcongr; rw [hM]; linarith [inv_pos.2 (pow_pos hr0 (a + 3))]
  have near : ∀ j j' : ℤ, (j - j').natAbs < a + 3 → 1 ≤ M * r ^ (j - j').natAbs := by
    intro j j' h
    calc (1 : ℝ) = (r ^ (a + 3))⁻¹ * r ^ (a + 3) := by field_simp
      _ ≤ M * r ^ (j - j').natAbs := by
        refine mul_le_mul ?_ (pow_le_pow_of_le_one hr0.le hr1.le h.le) (by positivity) hM0.le
        rw [hM]; linarith [mul_pos hC (inv_pos.2 (pow_pos hr0 a))]
  have key := product_le_of_regions hP hI hψ (ι := J) (fun _ => z) (fun j => A j)
    (fun i j => M * r ^ ((i : ℤ) - j).natAbs) (q := max 1 (M * ∑' d : ℤ, r ^ d.natAbs))
    (le_max_left _ _) (fun i j => by rw [← Int.natAbs_neg, neg_sub]) (fun i j => by positivity)
    (fun i j => by
      by_cases h : ((i : ℤ) - j).natAbs < a + 3
      · exact .inl (near _ _ h)
      · refine .inr ?_
        rcases le_total (i : ℤ) j with h' | h'
        · exact far _ _ (by omega)
        · rw [← Int.natAbs_neg, neg_sub]
          exact (far _ _ (by omega)).symm)
    (fun i => by
      refine le_trans ?_ (le_max_right _ _)
      rw [← Finset.mul_sum]
      gcongr
      have hinj : Function.Injective fun j : J => (i : ℤ) - j := fun j j' h =>
        Subtype.ext (sub_right_injective h)
      have hnn : ∀ d : ℤ, 0 ≤ r ^ d.natAbs := fun d => pow_nonneg hr0.le _
      exact (Summable.sum_le_tsum Finset.univ (fun _ _ => hnn _)
        (hs.comp_injective hinj)).trans (tsum_comp_le_tsum_of_inj hs hnn hinj))
    (fun j => F j) (fun j => hF j j.2) (fun j => hdep j j.2)
  rw [Finset.prod_coe_sort J fun j => (∫⁻ ω, F j (ψ ω) ^ _ ∂P) ^ _] at key
  simp_rw [fun ω => Finset.prod_coe_sort J fun j => F j (ψ ω)] at key
  exact key

end PlanarASD
