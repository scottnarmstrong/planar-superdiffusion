module

public import PlanarASD.Defs.Separation
public import PlanarASD.Defs.Shallow
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-! Short paths and nets, Lipschitz paths, projections and thresholds. -/

@[expose] public section

open Set Filter Topology

namespace PlanarASD

/-- Proof of Proposition 6.2: two points of `B` at the distance `s` are joined in `B` by a path that
stays within the distance `C s` of the first one. -/
def ShortPaths.Stmt : Prop :=
  ∀ B : Set Plane, IsRegion B → ∃ C : ℝ, 0 < C ∧ ∀ x ∈ B, ∀ y ∈ B,
    JoinedIn (B ∩ Metric.closedBall x (C * dist x y)) x y

/-- Finite nets reached by short paths (proof of Proposition 6.2, proof of Lemma 6.5, §10.3, proof
of Lemma 10.5). Every point `x` of `B` is joined in `B` to a point of the net by a path that stays
within the distance `ρ` of `x`. For the net `Λ_S` of §10.3 take the annulus `{3 ≤ |x| ≤ 5}`,
`ρ = L^{γ/200}`, and scale by `L`: at most `C L^{-γ/100}` points. The paper
speaks of the length of the path; only its diameter is used (proof of Lemma 10.4). -/
def PathNets.Stmt : Prop :=
  ∀ B : Set Plane, IsRegion B → ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1, ∃ N : Finset Plane,
    (N : Set Plane) ⊆ B ∧ (N.card : ℝ) ≤ C * ρ⁻¹ ^ 2 ∧
    ∀ x ∈ B, ∃ y ∈ N, JoinedIn (B ∩ Metric.closedBall x ρ) x y

/-- Proof of Proposition 7.1: a compact connected set that meets at most `M / r` mesh squares of
side `r`, for a sequence `r → 0`, contains a Lipschitz path between any two of its points. The
sets of squares are finite, because `Γ` is compact. -/
def LipschitzPaths.Stmt : Prop :=
  ∀ (Γ : Set Plane), IsCompact Γ → IsPreconnected Γ → ∀ (M : ℝ) (r : ℕ → ℝ), (∀ n, 0 < r n) →
    Tendsto r atTop (𝓝 0) →
    (∀ n, ({k | (Γ ∩ meshSquare (r n) k).Nonempty}.ncard : ℝ) ≤ M / r n) →
    ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ (g : ℝ → Plane) (L : NNReal), LipschitzWith L g ∧ g 0 = x ∧ g 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Γ

/-- Proofs of Propositions 6.2 and 9.2: one of the two projections of a connected set of diameter at
least `d` contains an interval of length `d / 2`. For an unbounded set `Metric.diam` is `0`, and
nothing is said. -/
def ProjectionInterval.Stmt : Prop :=
  ∀ (G : Set Plane) (d : ℝ), IsPreconnected G → 0 < d → d ≤ Metric.diam G →
    ∃ (k : Fin 2) (s : ℝ), Icc s (s + d / 2) ⊆ (fun x : Plane => x k) '' G

/-- Thresholds, §6.3: `T(g;E,E') > a` if and only if there is a path from `E` to `E'`
in `K ∩ {g > a}`; `T(g + a) = T(g) + a`; and `|T(g) - T(g')| ≤ sup_K |g - g'|`. That there is a
path in `K` at all is a hypothesis: without it the supremum is over the empty set. -/
def Thresholds.Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (K E E' : Set X) (g : X → ℝ), IsCompact K → ContinuousOn g K →
    (∃ x ∈ E, ∃ y ∈ E', JoinedIn K x y) →
    (∀ a : ℝ, a < threshold K E E' g ↔
      ∃ x ∈ E, ∃ y ∈ E', JoinedIn (K ∩ {z | a < g z}) x y) ∧
    (∀ a : ℝ, threshold K E E' (fun x => g x + a) = threshold K E E' g + a) ∧
    ∀ (g' : X → ℝ) (ε : ℝ), ContinuousOn g' K → (∀ x ∈ K, |g x - g' x| ≤ ε) →
      |threshold K E E' g - threshold K E E' g'| ≤ ε

/-- Path events are open, jointly in the stream and the height: §6.1, proof of Proposition 6.2,
§7.1, §10.6. -/
def PathEventsOpen.Stmt : Prop :=
  ∀ K E E' : Set Plane, IsOpen {p : C(Plane, ℝ) × ℝ |
    ∃ x ∈ E, ∃ y ∈ E', JoinedIn (K ∩ {z | p.2 < p.1 z}) x y}

end PlanarASD
