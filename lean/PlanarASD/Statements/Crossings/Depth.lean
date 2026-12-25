module

public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.Shallow
public import PlanarASD.Defs.Shells
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Section 6.2, "long excursions are deep": Proposition 6.2 (`LongExcursions.Stmt`) and the steps
of its proof. The constants are uniform for `γ` in a compact interval `[a,b] ⊂ (0,1)` (§6). In the
paper `ε = 1/16` and `θ_j = δ^(2^j)`. A function on `B` is a function on the space `↥B`.

The assembly `LongExcursions.proof_of` is in `Proofs/Crossings/AssemblyDepth.lean`. Two choices
make the proof shorter than in the paper. The upper bound in (6.2) is asked on the whole strip
`middleStrip` of width `θ^ε`, which contains the `2n` thin strips; so `n` occurs only in the
probability. And no field `ψ̃` is needed, since "shallow" does not change if a constant is added
to the function. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- **Lemma 6.3**. The strips are `S_i = {lo i < x_k < hi i}`, `i < 2n`, ordered along the axis `k`,
and `ℓ_i = {x_k = mid i}`; the paper has `k = 1` and uses both axes (proof of Proposition 6.2). At
most `2 M^n` points of `Λ_1 × ⋯ × Λ_{2n}` are shallow. Input: `RegionSpaces`. -/
def ShallowCount.Stmt : Prop :=
  ∀ (B : Set Plane), IsRegion B → ∀ (k : Fin 2) (n M : ℕ) (lo mid hi : Fin (2 * n) → ℝ) (u v : B)
    (f : Fin (2 * n) → B → ℝ) (g : B → ℝ) (θ : ℝ) (Λ : Fin (2 * n) → Finset ℝ),
    (∀ i, lo i < mid i ∧ mid i < hi i) → (∀ i j, i < j → hi i ≤ lo j) →
    (∀ i, u.1 k ≤ lo i ∧ hi i ≤ v.1 k) →
    (∀ i, Continuous (f i) ∧ (∀ x, f i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x : B, f i x ≠ 0 → x.1 k ∈ Ioo (lo i) (hi i)) ∧ ∀ x : B, x.1 k = mid i → f i x = 1) →
    0 < θ → Continuous g →
    (∀ i, (Λ i).card ≤ M ∧ (Λ i : Set ℝ).Pairwise fun s t => 2 * θ ≤ |s - t|) →
    {t : Fin (2 * n) → ℝ | (∀ i, t i ∈ Λ i) ∧ IsShallow {x : B | ∃ i, x.1 k ∈ Ioo (lo i) (hi i)}
      u v θ fun x => g x + ∑ i, t i * f i x}.encard ≤ (2 * M ^ n : ℕ)

/-- Step `u.shallowborel`, proof of Proposition 6.2: the shallow functions form a Borel set. Inputs:
`RegionSpaces`, `PathEventsOpen`. -/
def ShallowMeasurable.Stmt : Prop :=
  ∀ (B : Set Plane), IsRegion B → ∀ (V : Set B) (u v : B) (θ : ℝ), IsOpen V →
    MeasurableSet {f : C(Plane, ℝ) | IsShallow V u v θ fun x => f x.1}

/-- The integration over translates of a lattice, proof of Proposition 6.2. Let `t_1, …, t_m` be
independent normal variables with variance `s²`, and let a Borel set `A` contain at most `K` points
of every translate of `h ℤ^m` in the cube `{|t_i| ≤ Λ}`. Then the probability of `A` is at most the
sum of `(h/s)^m K` and of the probability that some `|t_i|` exceeds `Λ`. -/
def LatticeGauss.Stmt : Prop :=
  ∀ (m K : ℕ) (s : ℝ≥0) (h Λ : ℝ) (A : Set (Fin m → ℝ)), 0 < s → 0 < h → 0 ≤ Λ → MeasurableSet A →
    (∀ a : Fin m → ℝ, {j : Fin m → ℤ | (fun i => a i + h * j i) ∈ A ∧
      ∀ i, |a i + h * j i| ≤ Λ}.encard ≤ K) →
    Measure.pi (fun _ : Fin m => gaussianReal 0 (s ^ 2)) A ≤
      ENNReal.ofReal ((h / s) ^ m * K + 2 * m * Real.exp (-(Λ / s) ^ 2 / 2))

/-- Step `u.shallowprob`, proof of Proposition 6.2. For two points with `v_k - u_k ≥ 3 θ^ε` the
probability that the stream is shallow between them, in the strip of width `θ^ε` in the middle, is
at most `C θ^{n/2}`. `C` does not depend on `θ`, `u`, `v`. The event is measurable by
`ShallowMeasurable`. Inputs: `ShallowCount`, `LatticeGauss`, `ShallowMeasurable`, Lemma 4.4(iii) for
`ψ`, and the norms in the proof of Proposition 6.2. -/
def ShallowProbability.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∀ (B : Set Plane), IsRegion B → ∀ n : ℕ, 1 ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc a b, EveryStream φ μ γ fun P ψ =>
      ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ (k : Fin 2) (u v : B),
        3 * θ ^ (1 / 16 : ℝ) ≤ v.1 k - u.1 k →
        P {ω | IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1 (θ ^ (1 / 16 : ℝ))) u v θ
          fun x => ψ ω x.1} ≤ ENNReal.ofReal (C * θ ^ (n / 2 : ℝ))

/-- Step `u.twopoints`, (6.3), proof of Proposition 6.2. Deterministic. Let `b < f ≤ b + δ` on `G`,
and let the projection of `G` to the axis `k` contain an interval of length `d/2`. If `δ` is small
in terms of `d`, then at one of the depths `θ = δ^(2^j)` there are `u, v ∈ G` as in (6.3). -/
def TwoPoints.Stmt : Prop :=
  ∀ d : ℝ, 0 < d → ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioc 0 δ₀,
    ∀ (G : Set Plane) (f : Plane → ℝ) (b : ℝ) (k : Fin 2) (s : ℝ),
      (∀ x ∈ G, b < f x ∧ f x ≤ b + δ) → Icc s (s + d / 2) ⊆ (fun x : Plane => x k) '' G →
      ∃ j : ℕ, ∃ u ∈ G, ∃ v ∈ G, 4 * (δ ^ 2 ^ j) ^ (1 / 16 : ℝ) ≤ v k - u k ∧
        b + (δ ^ 2 ^ j) ^ 2 < f u ∧ b + (δ ^ 2 ^ j) ^ 2 < f v ∧
        ∀ x ∈ G, u k ≤ x k → x k ≤ v k → f x ≤ b + δ ^ 2 ^ j

/-- "A finite list", proof of Proposition 6.2. Deterministic. There are finite nets `N θ ⊆ B` with
at most `C θ^{-q}` points such that a function with the Hölder constant `δ⁻¹` and with a long
component of `{f > b}` on which `f ≤ b + δ` is shallow, at one of the depths `θ = δ^(2^j)`,
between two points of `N θ`. The nets do not depend on `f`, `δ` and the exponent `β ≥ β₀`. Inputs:
`ProjectionInterval`, `TwoPoints`, `PathNets`. -/
def ShallowList.Stmt : Prop :=
  ∀ (B : Set Plane), IsRegion B → ∀ d β₀ : ℝ, 0 < d → 0 < β₀ →
    ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ (C : ℝ) (q : ℕ) (N : ℝ → Finset B), 0 < C ∧
      (∀ θ ∈ Ioc (0 : ℝ) 1, ((N θ).card : ℝ) ≤ C * θ⁻¹ ^ q) ∧
      ∀ δ ∈ Ioc 0 δ₀, ∀ β ∈ Icc β₀ 1, ∀ f : B → ℝ,
        (∀ x y, |f x - f y| ≤ δ⁻¹ * dist x y ^ β) → ∀ (b : ℝ) (x : B),
        d ≤ Metric.diam (connectedComponentIn {y | b < f y} x) →
        (∀ y ∈ connectedComponentIn {y | b < f y} x, f y ≤ b + δ) →
        ∃ (j : ℕ) (k : Fin 2), ∃ u ∈ N (δ ^ 2 ^ j), ∃ v ∈ N (δ ^ 2 ^ j),
          3 * (δ ^ 2 ^ j) ^ (1 / 16 : ℝ) ≤ v.1 k - u.1 k ∧
          IsShallow (Subtype.val ⁻¹' middleStrip k u.1 v.1 ((δ ^ 2 ^ j) ^ (1 / 16 : ℝ)))
            u v (δ ^ 2 ^ j) f

/-- **Proposition 6.2**, long excursions are deep. The exceptional event is contained in `{ψ ∈ T}`,
where `T` is a Borel set that depends only on the increments in `B` (used in §6.3 and in the proof
of Lemma 10.5). `T` is chosen before the probability space, and `C` before `γ` and `δ`. `N` is an
integer; a larger `N` gives a stronger bound. -/
def LongExcursions.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ a b : ℝ, 0 < a → b < 1 → ∀ (B : Set Plane), IsRegion B → ∀ (d : ℝ) (N : ℕ), 0 < d →
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Icc a b, ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ T : Set C(Plane, ℝ),
      MeasurableSet T ∧ (∀ z, DependsOnInc z B (· ∈ T)) ∧
      (∀ f ∉ T, HasDeepComponents (fun x : B => f x.1) d δ) ∧
      EveryStream φ μ γ fun P ψ => P {ω | ψ ω ∈ T} ≤ ENNReal.ofReal (C * δ ^ N)

end PlanarASD
