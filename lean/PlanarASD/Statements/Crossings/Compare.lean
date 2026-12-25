module

public import PlanarASD.Defs.Layers
public import PlanarASD.Defs.Square

/-! Rare events in distant annuli, §6.4, Lemma 6.10 and its proof, §6.7: the comparison lemma for
concentric regions, crossings and their layers, and the field near the end of a crossing. The
constants are uniform for `γ` in a compact interval `[a,b] ⊂ (0,1)` (§6). -/

@[expose] public section

open MeasureTheory Set

namespace PlanarASD

/-- Steps `u.layers`, `u.choiceg`: Lemma 6.6 for concentric regions, §6.4. An event `E` of an
inner region from which layers are removed at the outer end, an event `E'` of an outer region from
which layers are removed at the inner end, and an event `B` of a region `M` between them, which is
not divided. They are separated by `g` factors of `3`. A region may be empty, and then its event may
be `univ` (proof of Proposition 6.1, "an annulus is omitted"); `M` may be a disk or the complement
of a disk if the region on that side is empty. The constants come before `A`, `g` and the regions.
Used in the proofs of Lemma 6.10, Proposition 6.1 and Lemma 7.3. Inputs: `FieldComparison` with
`k = 3`, `DecayOfCorrelations`. -/
def ConcentricComparison.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∃ ξ c C : ℝ, 0 < ξ ∧ 0 < c ∧ 0 < C ∧ ∀ γ ∈ Icc a b,
      EveryStream φ μ γ fun P ψ => ∀ (A : ℝ) (g : ℕ), 1 ≤ A → 3 ≤ g →
        A * (3 : ℝ) ^ (-(ξ * g)) ≤ c → ∀ (z : Plane) (K K' : ℕ → Set Plane) (M : Set Plane),
        (∀ i j, ∀ x ∈ K i, ∀ y ∈ K' j, 3 ^ (g + i + j) * ‖x - z‖ ≤ ‖y - z‖) →
        (∀ i, ∀ x ∈ K i, ∀ y ∈ M, 3 ^ (g + i) * ‖x - z‖ ≤ ‖y - z‖) →
        (∀ j, ∀ x ∈ M, ∀ y ∈ K' j, 3 ^ (g + j) * ‖x - z‖ ≤ ‖y - z‖) →
        ∀ E E' B : Set C(Plane, ℝ), IsLayered P ψ z K A E → IsLayered P ψ z K' A E' →
        MeasurableSet B → DependsOnInc z M (· ∈ B) →
          P.real {ω | ψ ω ∈ E} * P.real {ω | ψ ω ∈ E'} ≤ C * P.real {ω | ψ ω ∈ E ∩ E'} ∧
          P.real {ω | ψ ω ∈ E ∩ E' ∩ B} ≤
            C * P.real {ω | ψ ω ∈ E} * P.real {ω | ψ ω ∈ E'} * √(P.real {ω | ψ ω ∈ B})

/-- Step `u.densityratio`, §6.4: a crossing event satisfies the hypothesis of the comparison
in its layers, if the ratios of the probabilities of the shorter crossings and of the crossing are
bounded. The height is `h` in units of the inner circle; if `p` layers are removed at the inner end,
the unit changes. If nothing is left, then the subtraction gives `0`, and `p_0 = 1`. Inputs:
`CrossingEvents`, `CrossScaling`. -/
def CrossLayered.Stmt : Prop :=
  ForModels fun φ μ γ => EveryStream φ μ γ fun P ψ =>
    ∀ (z : Plane) (r : ℝ) (n p q : ℕ) (h A : ℝ), IsTriadic r → 1 ≤ n → 1 ≤ p + q →
      (∀ i : ℕ, (p + q) * i < n →
        crossProb P ψ (n - (p + q) * (i + 1)) ((3 : ℝ) ^ (-(γ * (p * (i + 1)))) * h) ≤
          Real.exp (A * (1 + i)) * crossProb P ψ n h) →
      IsLayered P ψ z (annulusLayers z r n p q) A (crossingAt z r (3 ^ n * r) (r ^ γ * h))

/-- **Lemma 6.10**, the field near the end of a crossing. The hypothesis is (6.13) for one `m`;
`C` depends on `A` and not on `m`. The conclusion is multiplied by `p_m`. Inputs:
`ConcentricComparison` with `M = {|x| ≥ 1/3}`, `CrossLayered`, `CrossScaling`, `CrossingEvents`. -/
def EndField.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc a b,
      EveryStream φ μ γ fun P ψ => ∀ m : ℕ, 1 ≤ m →
        (∀ j ≤ m, crossProb P ψ (m - j) 0 ≤ Real.exp (A * (1 + j)) * crossProb P ψ m 0) →
        ∀ B : Set C(Plane, ℝ), MeasurableSet B → DependsOnInc 0 {x | 1 / 3 ≤ ‖x‖} (· ∈ B) →
          P.real {ω | ψ ω ∈ B ∩ crossingAt 0 ((3 : ℝ) ^ m)⁻¹ 1 0} ≤
            C * √(P.real {ω | ψ ω ∈ B}) * crossProb P ψ m 0

end PlanarASD
