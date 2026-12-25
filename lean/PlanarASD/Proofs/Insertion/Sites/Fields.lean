module

public import PlanarASD.Statements.Insertion.Typical
public import PlanarASD.Statements.Field.Shells
import PlanarASD.Proofs.Field.AssemblyBasic

/-! # Two facts on fields of one noise

A field of a sum of two kernels is the sum of the two fields, at all points at once; and the
exponential moment bounds the moments. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Sites

variable {μ : Measure ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : NoiseSpace μ → Ω → ℝ}

/-- A field of `k₁ + k₂` is the sum of the fields of `k₁` and `k₂`. -/
theorem field_add (hW : IsIsonormal W P) {k k₁ k₂ : Plane → NoisePoint → ℝ}
    {ψ ψ₁ ψ₂ : Ω → C(Plane, ℝ)} (h : IsFieldOf k W P ψ) (h₁ : IsFieldOf k₁ W P ψ₁)
    (h₂ : IsFieldOf k₂ W P ψ₂) (hk : ∀ x p, k x p = k₁ x p + k₂ x p) :
    ∀ᵐ ω ∂P, ∀ x, ψ ω x = ψ₁ ω x + ψ₂ ω x := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense Plane
  have hD' : ∀ x ∈ D, ∀ᵐ ω ∂P, ψ ω x = ψ₁ ω x + ψ₂ ω x := by
    intro x _
    obtain ⟨g, hg, he⟩ := h.eval x
    obtain ⟨g₁, hg₁, he₁⟩ := h₁.eval x
    obtain ⟨g₂, hg₂, he₂⟩ := h₂.eval x
    have e : g - g₂ = g₁ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub g g₂, hg, hg₁, hg₂] with p a b c d
      rw [a, Pi.sub_apply, b, c, d, hk]
      ring
    have hs := hW.sub_ae g g₂
    rw [e] at hs
    filter_upwards [hs, he, he₁, he₂] with ω a b c d
    rw [b, c, d, a]
    ring
  filter_upwards [(ae_ball_iff hDc).2 hD'] with ω hω x
  have : EqOn (fun z => ψ ω z) (fun z => ψ₁ ω z + ψ₂ ω z) univ := by
    rw [← hD.closure_eq]
    exact (show EqOn (fun z => ψ ω z) (fun z => ψ₁ ω z + ψ₂ ω z) D from hω).closure
      (ψ ω).continuous ((ψ₁ ω).continuous.add (ψ₂ ω).continuous)
  exact this (mem_univ x)

/-- `|a| ^ p ≤ (1 + p! / c ^ p) exp (c a²)`. -/
theorem abs_pow_le_exp {c : ℝ} (hc : 0 < c) (a : ℝ) (p : ℕ) :
    |a| ^ p ≤ (1 + p.factorial / c ^ p) * Real.exp (c * a ^ 2) := by
  have h1 : (c * a ^ 2) ^ p / p.factorial ≤ Real.exp (c * a ^ 2) :=
    Real.pow_div_factorial_le_exp (c * a ^ 2) (by positivity) p
  have h2 : 1 ≤ Real.exp (c * a ^ 2) := Real.one_le_exp (by positivity)
  have h3 : |a| ^ p ≤ 1 + (a ^ 2) ^ p := by
    rcases le_total |a| 1 with h | h
    · have := pow_le_one₀ (abs_nonneg a) h (n := p)
      have h4 : (0 : ℝ) ≤ (a ^ 2) ^ p := by positivity
      linarith
    · have h4 : |a| ^ p ≤ (|a| ^ p) ^ 2 := le_self_pow₀ (one_le_pow₀ h) two_ne_zero
      rw [← pow_mul, mul_comm, pow_mul, sq_abs] at h4
      linarith
  have h4 : (a ^ 2) ^ p ≤ p.factorial / c ^ p * Real.exp (c * a ^ 2) := by
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_pow, mul_comm (a ^ 2),
      mul_comm (p.factorial : ℝ)]
    exact h1
  calc |a| ^ p ≤ 1 + (a ^ 2) ^ p := h3
    _ ≤ Real.exp (c * a ^ 2) + p.factorial / c ^ p * Real.exp (c * a ^ 2) := add_le_add h2 h4
    _ = _ := by ring

end PlanarASD.Sites
