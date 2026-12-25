module

public import PlanarASD.Statements.Crossings.Compare
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.AssemblyRatio
import PlanarASD.Proofs.Crossings.Compare.Concentric
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The field near the end of a crossing

Proof of `EndField.Stmt`, Lemma 6.10: the crossing of the shorter annulus
`K(3^{-m}, 3^{-s})` is compared with the field outside `B_{1/3}`. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarASD

namespace Compare

/-- The number `s = g + 1` of factors of `3` that separate the two regions, proof of Lemma 6.10. -/
private theorem exists_end_separation {ξ c : ℝ} (hξ : 0 < ξ) (hc : 0 < c) (A : ℝ) :
    ∃ g : ℕ, 3 ≤ g ∧ A * ((g : ℝ) + 3) * (3 : ℝ) ^ (-(ξ * g)) ≤ c := by
  set ρ : ℝ := (3 : ℝ) ^ (-ξ) with hρ
  have h1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h0 : 0 ≤ ρ := by positivity
  have h2 : Tendsto (fun g : ℕ => A * ((g : ℝ) * ρ ^ g) + A * 3 * ρ ^ g) atTop
      (𝓝 (A * 0 + A * 3 * 0)) :=
    ((tendsto_self_mul_const_pow_of_lt_one h0 h1).const_mul A).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (A * 3))
  simp only [mul_zero, add_zero] at h2
  obtain ⟨g, hg, hg'⟩ := ((h2.eventually (ge_mem_nhds hc)).and (eventually_ge_atTop 3)).exists
  refine ⟨g, hg', le_of_eq_of_le ?_ hg⟩
  rw [← neg_mul, Real.rpow_mul zero_le_three, Real.rpow_natCast, ← hρ]
  ring

/-- The empty regions carry the sure event. -/
theorem isLayered_univ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → C(Plane, ℝ))
    (z : Plane) (A : ℝ) : IsLayered P ψ z (fun _ => ∅) A univ where
  antitone := fun _ _ _ => le_rfl
  eventually_empty := ⟨0, rfl⟩
  measurableSet := MeasurableSet.univ
  depends := fun _ _ _ => rfl
  ratio := fun _ h => absurd h not_nonempty_empty

end Compare

open Compare

/-- **Lemma 6.10**. -/
theorem EndField.proof : EndField.Stmt := by
  intro φ μ _ hφ hμ a b ha hb A hA
  obtain ⟨ξ, c, C, hξ, hc, hC, hcomp⟩ := ConcentricComparison.proof φ μ hφ hμ a b ha hb
  obtain ⟨g, hg, hgc⟩ := exists_end_separation hξ hc A
  set D : ℝ := Real.exp (A * (1 + (g + 1 : ℕ))) with hD
  have hD1 : 1 ≤ D := Real.one_le_exp (by positivity)
  refine ⟨max C 1 * D, mul_pos (lt_max_of_lt_left hC) (Real.exp_pos _), ?_⟩
  intro γ hγ Ω _ P _ ψ hψ m hm hR B hB hBd
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hγ.1, hγ.2.trans_lt hb⟩
  have hp := crossProb_nonneg P ψ m 0
  have hsqrt : 0 ≤ √(P.real {ω | ψ ω ∈ B}) := Real.sqrt_nonneg _
  rcases le_or_gt m (g + 1) with hmg | hmg
  · have h1 := hR m le_rfl
    rw [Nat.sub_self, crossProb_zero] at h1
    have h2 : 1 ≤ max C 1 * D * crossProb P ψ m 0 := by
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hp)
      refine le_trans (Real.exp_le_exp.2 ?_)
        (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right _ _))
      have : (m : ℝ) ≤ (g + 1 : ℕ) := by exact_mod_cast hmg
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : P.real {ω | ψ ω ∈ B ∩ crossingAt 0 (3 ^ m)⁻¹ 1 0} ≤ √(P.real {ω | ψ ω ∈ B}) := by
      refine (measureReal_mono fun ω hω => by exact hω.1).trans ?_
      refine (Real.le_sqrt measureReal_nonneg measureReal_nonneg).2 ?_
      rw [sq]
      exact mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
    refine h3.trans ((le_mul_of_one_le_left hsqrt h2).trans (le_of_eq ?_))
    ring
  set n : ℕ := m - (g + 1) with hn
  have hn1 : 1 ≤ n := by lia
  have hmn : n + (g + 1) = m := by lia
  set r : ℝ := ((3 : ℝ) ^ m)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hrt : IsTriadic r := ⟨-(m : ℤ), by rw [zpow_neg, zpow_natCast]⟩
  have h3r : (3 : ℝ) ^ g * (3 ^ n * r) = 1 / 3 := by
    rw [hr, ← hmn, pow_add, pow_add]
    field_simp
  have h3n : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  have hRr : 3 ^ n * r ≤ 1 := by
    have : (1 : ℝ) ≤ 3 ^ g := one_le_pow₀ (by norm_num)
    have h0 : (0 : ℝ) ≤ 3 ^ n * r := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this h0]
  have hrR : r ≤ 3 ^ n * r := le_mul_of_one_le_left hr0.le h3n
  have hpn : crossProb P ψ n 0 ≤ D * crossProb P ψ m 0 := by
    have := hR (g + 1) (by lia)
    rwa [← hn] at this
  have hanti : crossProb P ψ m 0 ≤ crossProb P ψ n 0 :=
    crossProb_anti CrossingEvents.proof P ψ (by lia) le_rfl
  set A' : ℝ := A * ((g : ℝ) + 3) with hA'
  have hlay : IsLayered P ψ 0 (annulusLayers 0 r n 0 1) A' (crossingAt 0 r (3 ^ n * r) 0) := by
    have h := CrossLayered.proof φ μ hφ hμ γ hγ' Ω P ψ hψ 0 r n 0 1 0 A' hrt hn1 le_rfl
      fun i hi => by
        rw [mul_zero]
        simp only [zero_add, one_mul]
        have hsub : n - (i + 1) = m - (g + 1 + (i + 1)) := by lia
        rw [hsub]
        refine (hR (g + 1 + (i + 1)) (by lia)).trans
          (mul_le_mul (Real.exp_le_exp.2 ?_) hanti hp (Real.exp_pos _).le)
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
        rw [hA']
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ A) hi0)
          (by linarith : (0 : ℝ) ≤ (g : ℝ) + 2)]
    rwa [mul_zero] at h
  have hsep : ∀ (i : ℕ), ∀ x ∈ annulusLayers 0 r n 0 1 i, ∀ y ∈ {x : Plane | 1 / 3 ≤ ‖x‖},
      (3 : ℝ) ^ (g + i) * ‖x - 0‖ ≤ ‖y - 0‖ := by
    intro i x hx y hy
    have hx2 := hx.2.1
    rw [one_mul] at hx2
    rw [pow_add, mul_assoc, sub_zero y]
    refine (mul_le_mul_of_nonneg_left hx2 (by positivity)).trans ?_
    rw [h3r]
    exact hy
  have h4 := (hcomp γ hγ Ω P ψ hψ A' g (one_le_mul_of_one_le_of_one_le hA (by
      have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      linarith)) hg hgc 0 _ (fun _ => ∅) {x : Plane | 1 / 3 ≤ ‖x‖}
    (fun _ _ _ _ y hy => absurd hy (notMem_empty y)) hsep
    (fun _ _ _ y hy => absurd hy (notMem_empty y)) _ _ B hlay (isLayered_univ P ψ 0 A') hB hBd).2
  have hs := CrossScaling.proof φ μ hφ hμ γ hγ' Ω P ψ hψ 0 r n 0 hrt hn1
  rw [mul_zero] at hs
  have hu : P.real {ω | ψ ω ∈ (univ : Set C(Plane, ℝ))} = 1 := by simp
  rw [hs, hu, mul_one] at h4
  have h5 : P.real {ω | ψ ω ∈ B ∩ crossingAt 0 r 1 0} ≤
      C * crossProb P ψ n 0 * √(P.real {ω | ψ ω ∈ B}) := by
    refine le_trans (measureReal_mono fun ω hω => ?_) h4
    exact ⟨⟨(CrossingEvents.proof 0 r 1 0 hr0 (hrR.trans hRr)).2.2.2 r (3 ^ n * r) 0 le_rfl hrR
      hRr le_rfl hω.2, mem_univ _⟩, hω.1⟩
  refine h5.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ hsqrt)
    (show max C 1 * D * crossProb P ψ m 0 * √(P.real {ω | ψ ω ∈ B}) = _ by ring))
  rw [mul_assoc]
  exact mul_le_mul (le_max_left _ _) hpn (crossProb_nonneg P ψ n 0)
    (zero_le_one.trans (le_max_right _ _))

end PlanarASD
