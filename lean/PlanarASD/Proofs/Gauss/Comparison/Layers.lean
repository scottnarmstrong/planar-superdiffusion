module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # The layers of a decreasing sequence of closed subspaces

Tool for `Comparison` (Lemma 6.6), the choice of the orthonormal families: finitely many vectors of
the spaces `G a 0` are linear combinations of finitely many vectors of the layers
`G a i ⊓ (G a (i + 1))ᗮ`, which are orthonormal in each layer. -/

public section

open scoped InnerProductSpace

namespace PlanarASD.Comparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two different layers of one sequence are orthogonal. -/
theorem layers_orthogonal {G : ℕ → Submodule ℝ H} (hG : Antitone G) {i j : ℕ} (hij : i ≠ j)
    {x y : H} (hx : x ∈ G i ⊓ (G (i + 1))ᗮ) (hy : y ∈ G j ⊓ (G (j + 1))ᗮ) : ⟪x, y⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Submodule.inner_left_of_mem_orthogonal (hG (Nat.succ_le_of_lt h) hy.1) hx.2
  · exact Submodule.inner_right_of_mem_orthogonal (hG (Nat.succ_le_of_lt h) hx.1) hy.2

private theorem exists_partial_sum [CompleteSpace H] {G : ℕ → Submodule ℝ H}
    (hc : ∀ i, IsClosed (G i : Set H)) (hG : Antitone G) {h : H} (hh : h ∈ G 0) (n : ℕ) :
    ∃ v : ℕ → H, (∀ i, v i ∈ G i ⊓ (G (i + 1))ᗮ) ∧
      ∃ r ∈ G n, h = ∑ i ∈ Finset.range n, v i + r := by
  induction n with
  | zero => exact ⟨0, fun i => zero_mem _, h, hh, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, r, hr, e⟩ := ih
    have : CompleteSpace (G (n + 1)) := (hc (n + 1)).completeSpace_coe
    obtain ⟨y, hy, z, hz, hyz⟩ := (G (n + 1)).exists_add_mem_mem_orthogonal r
    have hzn : z ∈ G n := by
      have : z = r - y := by rw [hyz]; abel
      rw [this]; exact sub_mem hr (hG n.le_succ hy)
    refine ⟨Function.update v n z, fun i => ?_, y, hy, ?_⟩
    · by_cases hi : i = n
      · subst hi; simpa using ⟨hzn, hz⟩
      · rw [Function.update_of_ne hi]; exact hv i
    · rw [Finset.sum_range_succ, Function.update_self, Finset.sum_congr rfl fun i hi =>
        Function.update_of_ne (Finset.mem_range.1 hi).ne z v, e, hyz]
      abel

/-- Every vector of `G 0` is the sum of its components in the layers. -/
theorem exists_layer_sum [CompleteSpace H] {G : ℕ → Submodule ℝ H}
    (hc : ∀ i, IsClosed (G i : Set H)) (hG : Antitone G) {N : ℕ} (hN : G N = ⊥) {h : H}
    (hh : h ∈ G 0) :
    ∃ v : Fin N → H, (∀ i : Fin N, v i ∈ G (i : ℕ) ⊓ (G (i + 1))ᗮ) ∧ h = ∑ i, v i := by
  obtain ⟨v, hv, r, hr, e⟩ := exists_partial_sum hc hG hh N
  rw [hN, Submodule.mem_bot] at hr
  refine ⟨fun i : Fin N => v (i : ℕ), fun i => hv i, ?_⟩
  rw [e, hr, add_zero, Finset.sum_range]

/-- The choice of the families, proof of Lemma 6.6. -/
theorem exists_layer_families [CompleteSpace H] {k N : ℕ} {G : Fin k → ℕ → Submodule ℝ H}
    (hc : ∀ a i, IsClosed (G a i : Set H)) (hG : ∀ a, Antitone (G a)) (hN : ∀ a, G a N = ⊥)
    (J : Finset (Σ a, G a 0)) :
    ∃ (n : Fin k × Fin N → ℕ) (e : (Σ s, Fin (n s)) → H),
      (∀ i, e i ∈ G i.1.1 i.1.2 ⊓ (G i.1.1 (i.1.2 + 1))ᗮ) ∧
      (∀ s, Orthonormal ℝ fun m => e ⟨s, m⟩) ∧
      ∀ j ∈ J, ∃ c : (Σ s, Fin (n s)) → ℝ, (∀ i, i.1.1 ≠ j.1 → c i = 0) ∧
        (j.2 : H) = ∑ i, c i • e i := by
  classical
  choose v hv hsum using fun j : Σ a, G a 0 => exists_layer_sum (hc j.1) (hG j.1) (hN j.1) j.2.2
  let F : Fin k × Fin N → Submodule ℝ H := fun s =>
    Submodule.span ℝ ((J.filter fun j => j.1 = s.1).image fun j => v j s.2 : Finset H)
  have hF : ∀ s, F s ≤ G s.1 s.2 ⊓ (G s.1 (s.2 + 1))ᗮ := fun s => by
    refine Submodule.span_le.2 fun x hx => ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hx
    obtain ⟨j, ⟨-, hj⟩, rfl⟩ := hx
    rw [← hj]; exact hv j s.2
  have hfin : ∀ s, FiniteDimensional ℝ (F s) := fun s => by
    simp only [F]; infer_instance
  let b : ∀ s, OrthonormalBasis (Fin (Module.finrank ℝ (F s))) ℝ (F s) :=
    fun s => stdOrthonormalBasis ℝ (F s)
  refine ⟨fun s => Module.finrank ℝ (F s), fun i => (b i.1 i.2 : H), fun i => hF _ (b i.1 i.2).2,
    fun s => (b s).orthonormal.comp_linearIsometry (F s).subtypeₗᵢ, fun j hj => ?_⟩
  have hmem : ∀ i : Fin N, v j i ∈ F (j.1, i) := fun i => Submodule.subset_span (by
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    exact ⟨j, ⟨hj, rfl⟩, rfl⟩)
  have hrep : ∀ i : Fin N, v j i = ∑ m, (b (j.1, i)).repr ⟨v j i, hmem i⟩ m •
      (b (j.1, i) m : H) := fun i => by
    have := congrArg (Subtype.val : F (j.1, i) → H) ((b (j.1, i)).sum_repr ⟨v j i, hmem i⟩)
    simpa using this.symm
  refine ⟨fun i => if h : i.1.1 = j.1 then
    ⟪(b i.1 i.2 : H), v j i.1.2⟫_ℝ else 0, fun i hi => by simp [hi], ?_⟩
  rw [hsum j, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_eq_single j.1]
  · refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hrep i]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [OrthonormalBasis.repr_apply_apply]
  · intro a _ ha
    simp [ha]
  · simp

end PlanarASD.Comparison
