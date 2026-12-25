module

public import PlanarASD.Defs.Sites
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Section 10.6, counting the sites, and Proposition 10.1. The stream is `ψ̃`, except in
`RareHeights`.

Measurability. Only the event `𝒪_i` must be measurable; it is a countable combination of
the events "the square is accessible", which are open in the stream (`PathEventsOpen`,
`measurableSet_showsSites`). For `ℐ_i` it is enough that the conditional probability of `𝒪_i` for
the new stream, a measurable function of the old noise, is at least `c₂^k` on `ℐ_i`. So the bounds
below are for the outer measure, and "stable", "typical" and "ready" need not be measurable. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- Step `u.number.sites`, (10.13), §10.6: the number of the sites. That `Θ_L` is finite and not
empty for small `L` is used in the proof of Proposition 10.1. -/
def SiteNumber.Stmt : Prop :=
  ∀ V : Set Plane, Bornology.IsBounded V → ∃ L₀ ∈ Ioo (0 : ℝ) 1, ∀ L : ℝ, IsTriadic L → L ≤ L₀ →
    (siteRadii L).Finite ∧ (siteRadii L).Nonempty ∧
    (∀ k : Fin 2 → ℤ, ({i ∈ sites V L | i.1 = k}.encard : ℝ≥0∞) ≤
      ENNReal.ofReal (L ^ (-(7 / 10) : ℝ))) ∧
    ((sites V L).encard : ℝ≥0∞) ≤ ENNReal.ofReal (L ^ (-3 : ℝ))

/-- Step `u.new.law`, proof of Lemma 10.8: replace the noise in the disjoint sets `S j`, which
contain only shells `l ≤ 1`, by the noise of an independent copy. The new stream is
`ψ + ∑ (Y'_j - Y_j)`, where `Y_j` is the contribution of `S j`, and it has the law of `ψ`. The pair
of the two noises is the point `(ω, ω')` of the product space. Inputs: `NoiseCombine`,
`FieldLaw`. -/
def NewLaw.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (γ : ℝ) (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ) (ψ : Ω → C(Plane, ℝ)),
    IsIsonormal W P → IsFieldOf (tildeKernel γ φ) W P ψ →
    ∀ (k : ℕ) (S : Fin k → Set NoisePoint) (Y : Fin k → Ω → C(Plane, ℝ)),
      (∀ j, MeasurableSet (S j) ∧ S j ⊆ shells (Iic 0)) →
      (Pairwise fun j l => Disjoint (S j) (S l)) →
      (∀ j, IsFieldOf (partKernel (S j) (shellKernel γ φ)) W P (Y j)) →
      (P.prod P).map (fun x => ψ x.1 + ∑ j, (Y j x.2 - Y j x.1)) = P.map ψ

/-- Step `u.new.paths`, (10.15), proof of Lemma 10.8, with the two paragraphs that follow it: the
deterministic part of (10.14). The sites of the list `i` are ready for `f`, and `N(b) < m/2`. The
functions `Y j` and `Y' j` vanish outside the disks, (10.8), and the new local functions `ĝ_j` have
the properties of Lemma 10.7 with `r_j = 27 a / R_j` and the points `q₊`, `q₋` of the site. Then the
new stream shows the sites. `a₁` does not depend on `b`, `k`, or the functions. The hypothesis
`α < 1 - γ` is `DimensionGtOne`. Inputs: `ChangeOutside`, `ScalesOrder`. -/
def NewPaths.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ α c₁ : ℝ, 0 ≤ α → α < 1 - γ → 0 < c₁ →
    ∀ d : SiteData, d.Valid φ μ γ → ∀ D : RareData, D.Valid → ∀ ω ∈ Ioo (0 : ℝ) 1,
    ∀ κ₂ M₃ : ℝ, 0 < κ₂ → ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ a : ℝ, IsTriadic a → a ≤ a₁ →
      ∀ (Λ : Set Plane) (b : ℝ) (k : ℕ) (i : Fin k → Site) (q q' : Fin k → Plane)
        (f : C(Plane, ℝ)) (Y Y' : Fin k → C(Plane, ℝ)),
        let L := siteScale ω a
        let w := c₁ * a ^ γ
        let m := siteCount c₁ γ α L a
        (∀ j, i j ∈ sites D.V L) → IsSeparatedList L i →
        (∀ j, IsReady d D Λ γ w L b f (Y j) (i j) ∧
          HasAccess d D γ w b (i j).2.1 (i j).2.2 f (q j) (q' j)) →
        (∀ j x, (2 - d.ρ₀ / 8) * (i j).2.2 ≤ dist x (i j).2.1 → Y j x = 0 ∧ Y' j x = 0) →
        (∀ j, HasInsertion κ₂ M₃ c₁ γ α (27 * a / (i j).2.2) (q j) (q' j)
          (newLocal γ b (i j).2.1 (i j).2.2 f (Y j) (Y' j))) →
        ((accessibleIn D f w a b D.Vp).encard : ℝ≥0∞) < ENNReal.ofReal (m / 2) →
        ShowsSites D w a L m b i (f + ∑ j, (Y' j - Y j))

/-- Step `u.in.out`, (10.14), proof of Lemma 10.8, with `x.lists` and `x.new.stream`. The number
`c₂` depends on the law and on `d` only, and `a₁` does not depend on `b`, `k` or the list. The first
probability is that of `ℐ_i`, an outer measure; the second is that of `𝒪_i`. Inputs: `OneDisk`,
`NewLaw`, `NewPaths`, `IndependentParts`, `ShellRestriction`, `ScalesOrder`, `DimensionGtOne`,
`PathEventsOpen`. -/
def InOut.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ c₁ : ℝ, IsCountConstant φ μ γ α c₁ →
    ∀ d : SiteData, d.Valid φ μ γ → ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ D : RareData, D.Valid →
    ∀ ω ∈ Ioo (0 : ℝ) 1, ∃ a₁ : ℝ, 0 < a₁ ∧
      EverySiteModel φ μ γ d.lam d.ρ₀ fun P ψ Y => ∀ a : ℝ, IsTriadic a → a ≤ a₁ →
        ∀ (Λ : Set Plane) (b : ℝ) (k : ℕ) (i : Fin k → Site),
          let L := siteScale ω a
          let w := c₁ * a ^ γ
          let m := siteCount c₁ γ α L a
          (∀ j, i j ∈ sites D.V L) → IsSeparatedList L i →
          ENNReal.ofReal c₂ ^ k * P {ω' |
              ((accessibleIn D (ψ ω') w a b D.Vp).encard : ℝ≥0∞) < ENNReal.ofReal (m / 2) ∧
              ∀ j, IsReady d D Λ γ w L b (ψ ω') (Y (i j).2.1 (i j).2.2 ω') (i j)} ≤
            P {ω' | ShowsSites D w a L m b i (ψ ω')}

/-- **Lemma 10.8**, with step `u.fit`. The constants do not depend on `b`. The family of the
separated squares is the finite set `T`. The bound is for the outer measure. Inputs: `InOut`,
`SiteNumber`, `PathEventsOpen`. -/
def FewSites.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ c₁ : ℝ, IsCountConstant φ μ γ α c₁ →
    ∀ d : SiteData, d.Valid φ μ γ → ∀ D : RareData, D.Valid → ∀ ω ∈ Ioo (0 : ℝ) 1,
    ∀ (c₄ : ℝ) (k : ℕ), 0 < c₄ → ∃ C a₁ : ℝ, 0 < C ∧ 0 < a₁ ∧
      EverySiteModel φ μ γ d.lam d.ρ₀ fun P ψ Y => ∀ a : ℝ, IsTriadic a → a ≤ a₁ →
        ∀ (Λ : Set Plane) (b : ℝ),
          let L := siteScale ω a
          let w := c₁ * a ^ γ
          P {ω' | ((accessibleIn D (ψ ω') w a b D.Vp).encard : ℝ≥0∞) <
                ENNReal.ofReal (siteCount c₁ γ α L a / 2) ∧
              ∃ T : Finset (Fin 2 → ℤ), IsSeparatedFamily L (T : Set (Fin 2 → ℤ)) ∧
                c₄ / L ≤ T.card ∧ ∀ s ∈ T, ∃ i ∈ sites D.V L, i.1 = s ∧
                  IsReady d D Λ γ w L b (ψ ω') (Y i.2.1 i.2.2 ω') i} ≤
            ENNReal.ofReal (C * L ^ (3 * k / 10 : ℝ))

/-- `Γ` is a contour as in Proposition 10.1 at the height `h`: compact and connected, `f = h`
on `Γ`, and every neighbourhood of every point of `Γ` contains a point that is joined to `p₊` in
`B ∩ {f > h}` and a point that is joined to `p₋` in `B ∩ {f < h}`. -/
structure IsAccessibleContour (D : RareData) (f : Plane → ℝ) (h : ℝ) (Γ : Set Plane) : Prop where
  isCompact : IsCompact Γ
  isConnected : IsConnected Γ
  subset : Γ ⊆ D.V
  eq : ∀ x ∈ Γ, f x = h
  access : ∀ x ∈ Γ, ∀ Δ ∈ nhds x, (∃ y ∈ Δ, JoinedIn (D.B ∩ {z | h < f z}) y D.p) ∧
    ∃ y ∈ Δ, JoinedIn (D.B ∩ {z | f z < h}) y D.q

/-- Steps `u.ready.site` and `x.exceptional`, proof of Proposition 10.1. Deterministic, for a stream
`f` with the Hölder constant `H` for an exponent `β` with `13 β / 10 > 6 γ / 5`. The height `h` is
not exceptional: it is not within `4w` of one of the numbers `T₊`, `T₋` of a site. If the square `S`
meets `Γ` and is stable, and if every lattice point in `S` has a typical radius, then `S` has a
ready site. The function `Y y R` is the part that belongs to `(y, R)`. Inputs: `Thresholds`,
`ScalesOrder`, `RegionSpaces`. -/
def ReadySite.Stmt : Prop :=
  ForModels fun φ μ γ => ∀ c₁ : ℝ, 0 < c₁ → ∀ d : SiteData, d.Valid φ μ γ →
    ∀ D : RareData, D.Valid → ∀ ω ∈ Ioo (0 : ℝ) 1, ∀ β H : ℝ, 6 / 5 * γ < 13 / 10 * β → β ≤ 1 →
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ a : ℝ, IsTriadic a → a ≤ a₂ →
      ∀ (Λ : Set Plane) (f : C(Plane, ℝ)) (Y : Plane → ℝ → C(Plane, ℝ)) (h b : ℝ) (Γ : Set Plane)
        (k : Fin 2 → ℤ),
        let L := siteScale ω a
        let w := c₁ * a ^ γ
        (∀ x ∈ D.B, ∀ y ∈ D.B, |f x - f y| ≤ H * ‖x - y‖ ^ β) →
        IsAccessibleContour D f h Γ → |b - h| ≤ w / 2 →
        (∀ i ∈ sites D.V L,
          4 * w < |h - threshold D.B {D.p} (Metric.closedBall i.2.1 i.2.2) f| ∧
          4 * w < |h - thresholdBelow D.B {D.q} (Metric.closedBall i.2.1 i.2.2) f|) →
        (meshSquare L k ∩ Γ).Nonempty → IsStableSquare Λ γ L b f k →
        (∀ y ∈ meshSquare L k ∩ siteLattice L, ∃ R ∈ siteRadii L,
          IsTypical d γ (rebase γ y R f) (zoom γ y R (Y y R))) →
        ∃ i ∈ sites D.V L, i.1 = k ∧ IsReady d D Λ γ w L b f (Y i.2.1 i.2.2) i

/-- **Proposition 10.1**, for the stream (1.4). The finite set `E` contains the centres of the
exceptional intervals `[t - 4w, t + 4w]`, and it is given before `h` and `Γ`. The null set
may depend on the data. Inputs: `TypicalRadius`, `StableSquares`, `FewSites`, `SiteNumber`,
`ReadySite`, `MeetingSquares`, `SeparatedFamilies`, `PathNets`, `StreamHolder`,
`PartFieldExists`. -/
def RareHeights.Stmt : Prop :=
  ForExponents fun φ μ γ α => ∀ c₁ : ℝ, IsCountConstant φ μ γ α c₁ →
    ∀ D : RareData, D.Valid → ∀ d₀ ∈ Ioo (0 : ℝ) 1, ∀ ω ∈ Ioo (0 : ℝ) 1, ∀ M : ℝ,
    EveryStream φ μ γ fun P ψ => ∀ᵐ ω' ∂P, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, IsTriadic a → a ≤ a₀ →
      ∃ E : Finset ℝ, (E.card : ℝ) ≤ a ^ (-ω) ∧ ∀ h : ℝ, |h| ≤ M →
        (∀ t ∈ E, 4 * (c₁ * a ^ γ) < |h - t|) →
        (∃ Γ : Set Plane, IsAccessibleContour D (ψ ω') h Γ ∧ d₀ ≤ Metric.diam Γ) →
        ∃ b : ℝ, |b - h| ≤ c₁ * a ^ γ / 2 ∧ ENNReal.ofReal (a ^ (-(2 - γ - α) + ω)) ≤
          ((accessibleIn D (ψ ω') (c₁ * a ^ γ) a b D.Vp).encard : ℝ≥0∞)

end PlanarASD
