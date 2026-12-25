module

public import PlanarASD.Defs.Field

/-! Crossings of annuli and the exponent of Theorem A, §1.2, and the form "for all parameters
and the exponent `α`" of the other theorems. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarASD

/-- A path in `U` crosses the annulus `{r ≤ |x| ≤ R}` from the inner to the outer circle. -/
def CrossesAnnulus (U : Set Plane) (r R : ℝ) : Prop :=
  ∃ c : C(unitInterval, Plane), ‖c 0‖ = r ∧ ‖c 1‖ = R ∧ ∀ t, r ≤ ‖c t‖ ∧ ‖c t‖ ≤ R ∧ c t ∈ U

/-- The event of `p_n`: a crossing of `{1 ≤ |x| ≤ 3^n}` in `{ψ > 0}` and one in `{ψ < 0}`. -/
def crossing (n : ℕ) : Set C(Plane, ℝ) :=
  {f | CrossesAnnulus {x | 0 < f x} 1 (3 ^ n) ∧ CrossesAnnulus {x | f x < 0} 1 (3 ^ n)}

/-- Crossings of an open condition on the values of `f` form an open set: a path is compact. -/
theorem isOpen_crossesAnnulus {V : Set ℝ} (hV : IsOpen V) (r R : ℝ) :
    IsOpen {f : C(Plane, ℝ) | CrossesAnnulus {x | f x ∈ V} r R} := by
  have h : {f : C(Plane, ℝ) | CrossesAnnulus {x | f x ∈ V} r R} =
      ⋃ c ∈ {c : C(unitInterval, Plane) | ‖c 0‖ = r ∧ ‖c 1‖ = R ∧ ∀ t, r ≤ ‖c t‖ ∧ ‖c t‖ ≤ R},
        {f : C(Plane, ℝ) | MapsTo f (range c) V} := by
    ext f
    simp only [CrossesAnnulus, mem_ofPred_eq, mem_iUnion, exists_prop, mapsTo_range_iff]
    exact ⟨fun ⟨c, h0, h1, h⟩ => ⟨c, ⟨h0, h1, fun t => ⟨(h t).1, (h t).2.1⟩⟩, fun t => (h t).2.2⟩,
      fun ⟨c, ⟨h0, h1, h⟩, h'⟩ => ⟨c, h0, h1, fun t => ⟨(h t).1, (h t).2, h' t⟩⟩⟩
  rw [h]
  exact isOpen_biUnion fun c _ =>
    ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_range c.continuous) hV

/-- The event of `p_n` is open, and therefore measurable. -/
theorem isOpen_crossing (n : ℕ) : IsOpen (crossing n) :=
  (isOpen_crossesAnnulus isOpen_Ioi 1 (3 ^ n)).inter (isOpen_crossesAnnulus isOpen_Iio 1 (3 ^ n))

/-- `C⁻¹ 3^{-αn} ≤ p_n ≤ C 3^{-αn}` for `n ≥ 1`, (1.6); `C` depends on the parameters only.
This property determines `α`, since a stream exists (Theorem A). The event is measurable by
`isOpen_crossing`. -/
def IsCrossingExponent (φ : Plane → ℝ) (μ : Measure ℝ) (γ α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun P ψ => ∀ n : ℕ, 1 ≤ n →
    ENNReal.ofReal (C⁻¹ * (3 : ℝ) ^ (-(α * n))) ≤ P {ω | ψ ω ∈ crossing n} ∧
    P {ω | ψ ω ∈ crossing n} ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(α * n)))

/-- `F = 3γ + α - 2`, (1.7). -/
def excess (γ α : ℝ) : ℝ := 3 * γ + α - 2

/-- `S φ μ γ α` holds for all parameters of the model, where `α` is the exponent of Theorem A. -/
def ForExponents (S : (Plane → ℝ) → Measure ℝ → ℝ → ℝ → Prop) : Prop :=
  ForModels fun φ μ γ => ∀ α : ℝ, IsCrossingExponent φ μ γ α → S φ μ γ α

end PlanarASD
