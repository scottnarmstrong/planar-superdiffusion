module

public import PlanarASD.Statements.Insertion.Squares
import PlanarASD.Proofs.Insertion.Stability.Squares
import PlanarASD.Proofs.Topology.Continua
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The mesh squares that meet a compact connected set

Proof of `MeetingSquares.Stmt`, a step of the proof of Proposition 10.1.
-/

public section

open MeasureTheory Set

namespace PlanarASD

open Stability

/-- The mesh squares of side `L` that meet a compact connected set form a connected family, and
there are at least `diam / (2 L)` of them; proof of Proposition 10.1. -/
theorem MeetingSquares.proof : MeetingSquares.Stmt := by
  intro Γ L hΓ hΓc hL
  obtain ⟨R, -, hΓR⟩ := exists_radius hΓ.isBounded
  have hfin : {k : Fin 2 → ℤ | (meshSquare L k ∩ Γ).Nonempty}.Finite := by
    refine (finite_Icc (fun _ : Fin 2 => -⌈R / L + 1⌉) fun _ => ⌈R / L + 1⌉).subset fun k hk => ?_
    have h : ∀ i, -⌈R / L + 1⌉ ≤ k i ∧ k i ≤ ⌈R / L + 1⌉ := fun i => by
      have h1 := abs_le.1 ((abs_index_le hL (hk.mono (inter_subset_inter_right _ hΓR)) i).trans
        (Int.le_ceil _))
      exact_mod_cast h1
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  set T := hfin.toFinset with hT
  have hmem : ∀ k, k ∈ T ↔ (meshSquare L k ∩ Γ).Nonempty := fun k => hfin.mem_toFinset
  -- every point of `Γ` lies in one of the squares
  have hcov : Γ ⊆ ⋃ k ∈ T, meshSquare L k := by
    intro x hx
    have h : x ∈ meshSquare L fun i => ⌊x i / L⌋ := by
      refine mem_meshSquare.2 fun i => ⟨?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (x i / L)) hL.le
        rwa [mul_div_cancel₀ _ hL.ne'] at h1
      · have h1 := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (x i / L)).le hL.le
        rwa [mul_div_cancel₀ _ hL.ne'] at h1
    exact mem_biUnion ((hmem _).2 ⟨x, h, hx⟩) h
  have hne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hΓc.nonempty
    obtain ⟨k, hk, -⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨k, hk⟩
  refine ⟨T, hmem, ?_, ?_⟩
  · have key := reflTransGen_of_closed_cover hΓc.isPreconnected T (meshSquare L)
      (fun k _ => isClosed_closedSquare _ _) hcov
      (fun k hk => by rw [inter_comm]; exact (hmem k).1 hk)
    have hreach : ∀ i j : Fin 2 → ℤ, ∀ hi : i ∈ (T : Set (Fin 2 → ℤ)),
        Relation.ReflTransGen (fun i j => i ∈ T ∧ j ∈ T ∧
          (Γ ∩ meshSquare L i ∩ meshSquare L j).Nonempty) i j →
        ∀ hj : j ∈ (T : Set (Fin 2 → ℤ)),
          (touchGraph.induce (T : Set (Fin 2 → ℤ))).Reachable ⟨i, hi⟩ ⟨j, hj⟩ := by
      intro i j hi h
      induction h with
      | refl => exact fun _ => .rfl
      | @tail b c _ hbc ih =>
        intro hc
        obtain ⟨hb, -, x, ⟨-, hxb⟩, hxc⟩ := hbc
        refine (ih hb).trans ?_
        by_cases hbceq : b = c
        · subst hbceq; exact .rfl
        refine SimpleGraph.Adj.reachable ⟨hbceq, fun i => ?_⟩
        have h1 := (mem_meshSquare.1 hxb) i
        have h2 := (mem_meshSquare.1 hxc) i
        have h3 : (b i : ℝ) ≤ c i + 1 :=
          le_of_mul_le_mul_left (h1.1.trans h2.2) hL
        have h4 : (c i : ℝ) ≤ b i + 1 :=
          le_of_mul_le_mul_left (h2.1.trans h1.2) hL
        have h5 : b i ≤ c i + 1 := by exact_mod_cast h3
        have h6 : c i ≤ b i + 1 := by exact_mod_cast h4
        change |b i - c i| ≤ 1
        rw [abs_le]
        omega
    have : Nonempty (T : Set (Fin 2 → ℤ)) := hne.to_subtype
    refine ⟨fun u v => ?_⟩
    exact hreach u.1 v.1 u.2 (key u.1 u.2 v.1 v.2) v.2
  · have hn : 0 ≤ L * T.card := mul_nonneg hL.le (Nat.cast_nonneg _)
    -- the projections of `Γ` are intervals covered by those of the squares
    have hproj : ∀ i, ∀ x ∈ Γ, ∀ y ∈ Γ, x i - y i ≤ L * T.card := by
      intro i x hx y hy
      have hc : Continuous fun p : Plane => p i := PiLp.continuous_apply 2 _ i
      have hI : Icc (y i) (x i) ⊆ ⋃ k ∈ T, Icc (L * k i) (L * (k i + 1)) := by
        refine (hΓc.isPreconnected.intermediate_value hy hx hc.continuousOn).trans ?_
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 (hcov hp)
        exact mem_biUnion hk ((mem_meshSquare.1 hpk) i)
      have h1 := (measure_mono hI).trans (measure_biUnion_finset_le (μ := volume) T _)
      have h2 : ∀ k : Fin 2 → ℤ, volume (Icc (L * (k i : ℝ)) (L * (k i + 1))) =
          ENNReal.ofReal L := fun k => by
        rw [Real.volume_Icc]; congr 1; ring
      rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_const, nsmul_eq_mul, Real.volume_Icc,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (by rwa [mul_comm])] at h1
      rwa [mul_comm]
    have hdiam : Metric.diam Γ ≤ 2 * L * T.card := by
      refine Metric.diam_le_of_forall_dist_le (by rw [mul_assoc]; positivity) fun x hx y hy => ?_
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      refine Real.sqrt_le_iff.2 ⟨by rw [mul_assoc]; positivity, ?_⟩
      have h : ∀ i, |x i - y i| ^ 2 ≤ (L * T.card) ^ 2 := fun i => by
        refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, hproj i x hx y hy⟩) 2
        linarith [hproj i y hy x hx]
      nlinarith [h 0, h 1]
    rw [div_le_iff₀ (by positivity)]
    linarith

end PlanarASD
