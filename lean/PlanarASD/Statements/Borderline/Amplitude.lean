module

public import PlanarASD.Defs.CellsRing

/-! Section 11.3, changing the stream in a ring: Lemma 11.4 for one stream `f`, and the
expansion in the amplitude, which is the first half of its proof. No constant depends on `ν`, on the
cell, on its depth or on the stream. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- Steps `u.wm.bounds`, `u.wm.radius`, proof of Lemma 11.4, around one amplitude: `f` stands for
the `ψ₀ = ψ + t₀ H_Q` of the paper, `t` for `ζ`, and `r m` for `∇w_m`. The function `w_m` is bounded
by the energy of `u[f]` in `V_Q`, and `u[f + t H_Q]` is the sum of the series `∑ t^m w_m` if
`|t| C₁ K M² ≤ 1/2`; the convergence is stated for the partial sums, as `∑_{m ≥ n} x^m ≤ 2 x^n`.
Real `t` suffice.
Inputs: `RoughSource`, `CellNormSkew`, `DirichletProblem`, `RingSolution`, `H10Extend`. -/
def AmplitudeExpansion.Stmt : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ (χ : C(Plane, ℝ)) (N : ℕ) (b : Fin N → Plane), IsRingShape χ b →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ K M : ℝ, 1 ≤ K → 1 ≤ M → ∀ (j : ℕ) (k : Fin 2 → ℤ), IsRingCell j k →
    ∀ ν : ℝ, 0 < ν → ∀ f : C(Plane, ℝ), HasCellBounds γ b M ν j k f →
    ∀ u p, IsRingSolution ν f u p → ∃ r : ℕ → Plane → Plane, r 0 = p ∧
      (∀ m, MemLp (r m) 2 (volume.restrict ringDomain)) ∧
      (∀ m, 1 ≤ m → √(ν * ∫ x in ringDomain, ‖r m x‖ ^ 2) ≤
        (C₁ * K * M ^ 2) ^ m * √(ν * ∫ x in coverSet b j k, ‖p x‖ ^ 2)) ∧
      ∀ t : ℝ, |t| * (C₁ * K * M ^ 2) ≤ 1 / 2 →
        ∀ u' p', IsRingSolution ν ⇑(f + t • ringBump γ χ K j k) u' p' → ∀ n : ℕ, 1 ≤ n →
          √(ν * ∫ x in ringDomain, ‖p' x - ∑ m ∈ Finset.range n, t ^ m • r m x‖ ^ 2) ≤
            2 * (|t| * (C₁ * K * M ^ 2)) ^ n * √(ν * ∫ x in coverSet b j k, ‖p x‖ ^ 2)

/-- **Lemma 11.4**, the energy that is retained. Order: `C₁`, then `K`, `M` (and with them `δ`),
then `τ`, then `c`, and then the cell, `ν`, the stream and `E`. The set `E` need not lie
in `Λ`, since `ringMass` counts only `E ∩ Λ`. The integrands are continuous in `t`. Inputs:
`AmplitudeExpansion`, `AnalyticLowerBound` (instead of Montel's theorem), `RingSolution`. -/
def EnergyRetained.Stmt : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ (χ : C(Plane, ℝ)) (N : ℕ) (b : Fin N → Plane), IsRingShape χ b →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ K M : ℝ, 1 ≤ K → 1 ≤ M → ∀ τ ∈ Ioc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
    ∀ (j : ℕ) (k : Fin 2 → ℤ), IsRingCell j k → ∀ ν : ℝ, 0 < ν → ∀ f : C(Plane, ℝ),
      HasGridBounds γ χ b C₁ K M ν j k f → ∀ E : Set Plane, MeasurableSet E →
      ENNReal.ofReal τ * ringMass ν f (coverSet b j k) ≤ ringMass ν f E →
      ENNReal.ofReal c * ringMass ν f E ≤
          ∫⁻ t in Icc (1 : ℝ) 2, ringMass ν ⇑(f + t • ringBump γ χ K j k) E ∧
        ENNReal.ofReal c * ringMass ν f E ≤
          ∫⁻ t in Icc (1 : ℝ) 2, ringMass ν ⇑(f - t • ringBump γ χ K j k) E

end PlanarASD
