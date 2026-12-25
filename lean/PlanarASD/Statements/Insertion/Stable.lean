module

public import PlanarASD.Defs.Counting
public import PlanarASD.Defs.Scales

/-! The scales of Section 10 (§10.1) and a change of the stream in a stable square (§10.3,
Lemma 10.3). Everything is deterministic. "Accessible" (`x.accessible`) is `IsAccessible` of
`Defs/Counting.lean`. -/

@[expose] public section

open Set

namespace PlanarASD

/-- `x.scales`, (10.2), §10.1: `a ≪ R ≪ L` and `w ≪ R^γ ≪ τ ≪ L^γ`, uniformly in
`R ∈ Θ_L`. The threshold `a₀` depends on `K`. -/
def ScalesOrder.Stmt : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ ω ∈ Ioo (0 : ℝ) 1, ∀ c₁ K : ℝ, 0 < c₁ → 0 < K →
    ∃ a₀ ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Ioc 0 a₀,
      a ≤ (3 * siteScale ω a) ^ 4 ∧ siteScale ω a < 1 ∧
      ∀ R ∈ siteRadii (siteScale ω a), K * a ≤ R ∧ K * R ≤ siteScale ω a ∧
        K * (c₁ * a ^ γ) ≤ R ^ γ ∧ K * R ^ γ ≤ saddleGap γ (siteScale ω a) ∧
        K * saddleGap γ (siteScale ω a) ≤ siteScale ω a ^ γ

/-- **Lemma 10.3**, a change that is not noticed far away. `S = closedSquare z L`, and `Λ` is the
net `Λ_S`. `F` stands for the path `σ`: with `F = range σ` the new path lies in `σ ∪ 20S`, as in the
paper. The four clauses are the two directions for `{> b + w}` and for `{< b - w}`; all four are
used (proof of Lemma 10.8). Inputs: `RegionSpaces`, `EntranceCut`, `Thresholds`; the assembly is in
`Proofs/Insertion/AssemblyStable.lean`. -/
def ChangeOutside.Stmt : Prop :=
  ∀ (B : Set Plane) (Λ : Set Plane) (z y : Plane) (L R τ b w : ℝ) (f f' : Plane → ℝ),
    closedSquare z (20 * L) ⊆ B → IsStableAt Λ z L τ b f →
    y ∈ closedSquare z L → 2 * R ≤ L → ContinuousOn f B → ContinuousOn f' B →
    (∀ x ∈ B, x ∉ Metric.closedBall y (2 * R) → f' x = f x) →
    (∀ x ∈ Metric.closedBall y (2 * R), |f x - b| ≤ τ / 4 ∧ |f' x - b| ≤ τ / 4) →
    0 ≤ w → w ≤ τ / 4 →
    ∀ p ∈ B \ closedSquare z (20 * L), ∀ p' ∈ B \ closedSquare z (20 * L), ∀ F ⊆ B,
      (JoinedIn (F ∩ {x | b + w < f x}) p p' →
        JoinedIn ((F ∪ closedSquare z (20 * L)) ∩ {x | b + w < f' x}) p p') ∧
      (JoinedIn (F ∩ {x | b + w < f' x}) p p' →
        JoinedIn ((F ∪ closedSquare z (20 * L)) ∩ {x | b + w < f x}) p p') ∧
      (JoinedIn (F ∩ {x | f x < b - w}) p p' →
        JoinedIn ((F ∪ closedSquare z (20 * L)) ∩ {x | f' x < b - w}) p p') ∧
      (JoinedIn (F ∩ {x | f' x < b - w}) p p' →
        JoinedIn ((F ∪ closedSquare z (20 * L)) ∩ {x | f x < b - w}) p p')

end PlanarASD
