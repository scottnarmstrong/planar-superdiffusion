module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dyadic grids on the closed unit cube

Tool for `FieldExists` and `GaussianChaining`.
Adapted from an unpublished Lean project of S. Armstrong. Changes: namespace and docstrings. -/

public section

namespace PlanarASD.Chaining

/-- The closed unit cube. -/
abbrev Cube (k : ℕ) := Set.Icc (0 : Fin k → ℝ) 1

/-- The indices of the dyadic grid of level `n`. -/
abbrev Grid (k n : ℕ) := Fin k → Fin (2 ^ n + 1)

@[expose] noncomputable def mesh (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

theorem mesh_succ (n : ℕ) : mesh (n + 1) = mesh n / 2 := by
  unfold mesh
  rw [pow_succ, div_eq_mul_inv]

noncomputable def gridPoint {k n : ℕ} (a : Grid k n) : Fin k → ℝ :=
  fun i => (a i).val * mesh n

theorem gridPoint_mem {k n : ℕ} (a : Grid k n) : gridPoint a ∈ Cube k := by
  constructor
  · intro i
    change 0 ≤ (a i).val * mesh n
    exact mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le
  · intro i
    change (a i).val * mesh n ≤ 1
    have ha : (a i).val ≤ 2 ^ n := Nat.le_of_lt_succ (a i).isLt
    calc
      (a i).val * mesh n ≤ ((2 : ℕ) ^ n : ℕ) * mesh n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (mesh_pos n).le
      _ = 1 := by
        simp [mesh]

noncomputable def roundGrid {k : ℕ} (n : ℕ) (t : Fin k → ℝ) (ht : t ∈ Cube k) : Grid k n :=
  fun i => ⟨⌊t i * (2 : ℝ) ^ n⌋₊, by
    apply Nat.lt_succ_of_le
    have hi : t i ≤ 1 := ht.2 i
    have h : t i * (2 : ℝ) ^ n ≤ ((2 : ℕ) ^ n : ℕ) := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) hi
    exact Nat.floor_le_of_le h⟩

theorem dist_roundGrid_le {k : ℕ} (n : ℕ) (t : Fin k → ℝ) (ht : t ∈ Cube k) :
    dist (gridPoint (roundGrid n t ht)) t ≤ mesh n := by
  apply (dist_pi_le_iff (mesh_pos n).le).2
  intro i
  have hti : 0 ≤ t i := ht.1 i
  have hm : (2 : ℝ) ^ n * mesh n = 1 := by simp [mesh]
  have hl := Nat.floor_le (show 0 ≤ t i * (2 : ℝ) ^ n by positivity)
  have hu := Nat.lt_floor_add_one (t i * (2 : ℝ) ^ n)
  have h1 := mul_le_mul_of_nonneg_right hl (mesh_pos n).le
  have h2 := mul_le_mul_of_nonneg_right hu.le (mesh_pos n).le
  rw [mul_assoc, hm, mul_one] at h1
  rw [mul_assoc, hm, mul_one, add_mul, one_mul] at h2
  change dist ((⌊t i * (2 : ℝ) ^ n⌋₊ : ℝ) * mesh n) (t i) ≤ mesh n
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

def refineGrid {k n : ℕ} (a : Grid k n) : Grid k (n + 1) :=
  fun i => ⟨2 * (a i).val, by
    have hi := (a i).isLt
    rw [pow_succ]
    omega⟩

theorem gridPoint_refineGrid {k n : ℕ} (a : Grid k n) :
    gridPoint (refineGrid a) = gridPoint a := by
  funext i
  simp only [gridPoint, refineGrid, Nat.cast_mul, Nat.cast_ofNat, mesh_succ]
  ring

/-- Pairs of grid points with coordinate offsets of at most three steps. -/
abbrev Nearby (k n : ℕ) :=
  {ab : Grid k n × Grid k n // ∀ i, (ab.1 i).val ≤ (ab.2 i).val + 3 ∧
    (ab.2 i).val ≤ (ab.1 i).val + 3}

theorem nearby_dist {k n : ℕ} (a : Nearby k n) :
    dist (gridPoint a.val.1) (gridPoint a.val.2) ≤ 3 * mesh n := by
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) (mesh_pos n).le : 0 ≤ 3 * mesh n)).2
  intro i
  obtain ⟨hl, hr⟩ := a.property i
  have hl' : ((a.val.1 i).val : ℝ) ≤ (a.val.2 i).val + 3 := by exact_mod_cast hl
  have hr' : ((a.val.2 i).val : ℝ) ≤ (a.val.1 i).val + 3 := by exact_mod_cast hr
  change dist ((a.val.1 i).val * mesh n) ((a.val.2 i).val * mesh n) ≤ _
  rw [Real.dist_eq, abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_right hr' (mesh_pos n).le
    rw [add_mul] at h
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_right hl' (mesh_pos n).le
    rw [add_mul] at h
    linarith only [h]

theorem nearby_of_dist {k n : ℕ} {a b : Grid k n}
    (h : dist (gridPoint a) (gridPoint b) ≤ 3 * mesh n) :
    ∀ i, (a i).val ≤ (b i).val + 3 ∧ (b i).val ≤ (a i).val + 3 := by
  intro i
  have hi := (dist_pi_le_iff (mul_nonneg (by norm_num) (mesh_pos n).le : 0 ≤ 3 * mesh n)).1 h i
  change dist ((a i).val * mesh n) ((b i).val * mesh n) ≤ _ at hi
  rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos (mesh_pos n)] at hi
  have h' := (abs_le.mp (le_of_mul_le_mul_right hi (mesh_pos n)))
  constructor
  · have h1 : ((a i).val : ℝ) ≤ (b i).val + 3 := by linarith only [h'.2]
    exact_mod_cast h1
  · have h2 : ((b i).val : ℝ) ≤ (a i).val + 3 := by linarith only [h'.1]
    exact_mod_cast h2

theorem card_nearby_le (k n : ℕ) [DecidablePred (fun ab : Grid k n × Grid k n =>
    ∀ i, (ab.1 i).val ≤ (ab.2 i).val + 3 ∧ (ab.2 i).val ≤ (ab.1 i).val + 3)] :
    Fintype.card (Nearby k n) ≤ ((2 ^ n + 1) * 7) ^ k := by
  let f : Nearby k n → Grid k n × (Fin k → Fin 7) := fun a =>
    (a.val.1, fun i => ⟨(a.val.2 i).val + 3 - (a.val.1 i).val, by
      have h := (a.property i).2
      omega⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := congrArg Prod.fst hab
    change a.val.1 = b.val.1 at h1
    apply Subtype.ext
    apply Prod.ext h1
    funext i
    apply Fin.ext
    have h2 := congrArg (fun x => (x i).val) (congrArg Prod.snd hab)
    change (a.val.2 i).val + 3 - (a.val.1 i).val =
      (b.val.2 i).val + 3 - (b.val.1 i).val at h2
    have h3 := (a.property i).1
    have h4 := (b.property i).1
    have h5 := congrArg (fun x : Grid k n => (x i).val) h1
    omega
  simpa [Fintype.card_prod, Fintype.card_pi_const, ← mul_pow] using
    Fintype.card_le_of_injective f hf

end PlanarASD.Chaining
