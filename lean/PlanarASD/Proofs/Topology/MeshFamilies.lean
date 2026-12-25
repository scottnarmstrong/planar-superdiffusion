module

public import PlanarASD.Statements.Background.Topology.Families
import PlanarASD.Proofs.Topology.LatticeAnimals
import Mathlib.Combinatorics.Pigeonhole

/-!
# Connected and separated families of mesh squares

Proofs of `ConnectedFamilies.Stmt` (proof of Lemma 10.4) and `SeparatedFamilies.Stmt` (§10.3).
-/

public section

open Set

namespace PlanarASD

/-- A mesh square touches at most `8` others. -/
private theorem neighborSet_touchGraph_subset (k : Fin 2 → ℤ) :
    touchGraph.neighborSet k ⊆
      ↑((Fintype.piFinset fun i => Finset.Icc (k i - 1) (k i + 1)).erase k) := by
  intro l hl
  refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hl.1.symm, Fintype.mem_piFinset.2 fun i => ?_⟩)
  have := abs_le.1 (hl.2 i)
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

private theorem card_erase_box (k : Fin 2 → ℤ) :
    ((Fintype.piFinset fun i => Finset.Icc (k i - 1) (k i + 1)).erase k).card = 8 := by
  have h : ∀ n : ℤ, (Finset.Icc (n - 1) (n + 1)).card = 3 := fun n => by
    rw [Int.card_Icc, show n + 1 + 1 - (n - 1) = 3 by ring]; rfl
  rw [Finset.card_erase_of_mem (Fintype.mem_piFinset.2 fun i =>
    Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
  simp [Fintype.card_piFinset, h]

/-- At most `64^{n-1}` connected families of `n` mesh squares contain a given square (proof of
Lemma 10.4). -/
theorem ConnectedFamilies.proof : ConnectedFamilies.Stmt := by
  classical
  intro k n
  let _ : touchGraph.LocallyFinite := fun v =>
    (((Finset.finite_toSet _).subset (neighborSet_touchGraph_subset v))).fintype
  have hdeg : ∀ v, touchGraph.degree v ≤ 8 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_erase_box v]
    refine Finset.card_le_card fun l hl => ?_
    exact neighborSet_touchGraph_subset v ((SimpleGraph.mem_neighborFinset _ _ _).1 hl)
  refine (encard_connected_induce_le touchGraph hdeg k n).trans (le_of_eq ?_)
  rw [pow_mul]
  norm_num

/-- Among `j` mesh squares there are at least `81^{-2} j` separated ones (§10.3): the indices are
coloured by their residues modulo `41`. -/
theorem SeparatedFamilies.proof : SeparatedFamilies.Stmt := by
  intro L hL S
  classical
  let col : (Fin 2 → ℤ) → ZMod 41 × ZMod 41 := fun k => ((k 0 : ZMod 41), (k 1 : ZMod 41))
  have hpig : ∃ y ∈ (Finset.univ : Finset (ZMod 41 × ZMod 41)),
      S.card ≤ 81 ^ 2 * (S.filter fun k => col k = y).card := by
    obtain ⟨y, -, hy⟩ := Finset.exists_max_image
      (Finset.univ : Finset (ZMod 41 × ZMod 41))
      (fun y => (S.filter fun k => col k = y).card) Finset.univ_nonempty
    refine ⟨y, Finset.mem_univ _, ?_⟩
    have h1 : S.card = ∑ z : ZMod 41 × ZMod 41, (S.filter fun k => col k = z).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    have h2 := Finset.sum_le_card_nsmul Finset.univ
      (fun z => (S.filter fun k => col k = z).card) _ fun z _ => hy z (Finset.mem_univ z)
    rw [← h1, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul] at h2
    exact h2.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨y, -, hy⟩ := hpig
  refine ⟨S.filter fun k => col k = y, Finset.filter_subset _ _, hy, ?_⟩
  intro k hk l hl hkl
  have hcol : col k = col l := by
    rw [(Finset.mem_filter.1 hk).2, (Finset.mem_filter.1 hl).2]
  have hfar : ∃ i : Fin 2, (41 : ℤ) ≤ |k i - l i| := by
    have hne : ∃ i, k i ≠ l i := Function.ne_iff.1 hkl
    obtain ⟨i, hi⟩ := hne
    have hmod : (k i : ZMod 41) = (l i : ZMod 41) := by
      fin_cases i
      · exact congrArg Prod.fst hcol
      · exact congrArg Prod.snd hcol
    have hdvd : (41 : ℤ) ∣ k i - l i := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub (l i) (k i) 41).1 hmod.symm
      exact_mod_cast this
    exact ⟨i, Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi)) ((dvd_abs _ _).2 hdvd)⟩
  obtain ⟨i, hi⟩ := hfar
  refine Set.disjoint_left.2 fun x hxk hxl => ?_
  have h1 := hxk i
  have h2 := hxl i
  have h3 : |meshCentre L k i - meshCentre L l i| ≤ 40 * L := by
    have := abs_sub_le (meshCentre L k i) (x i) (meshCentre L l i)
    rw [abs_sub_comm (meshCentre L k i) (x i)] at this
    linarith
  have h4 : meshCentre L k i - meshCentre L l i = L * ((k i - l i : ℤ) : ℝ) := by
    simp only [meshCentre, PiLp.toLp_apply]
    push_cast; ring
  rw [h4, abs_mul, abs_of_pos hL, ← Int.cast_abs] at h3
  have h5 : (41 : ℝ) ≤ ((|k i - l i| : ℤ) : ℝ) := by exact_mod_cast hi
  nlinarith

end PlanarASD
