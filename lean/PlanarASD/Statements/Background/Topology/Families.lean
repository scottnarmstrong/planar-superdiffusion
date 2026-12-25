module

public import PlanarASD.Defs.Scales
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-! Connected and separated families of mesh squares, the weak maximum principle and the exterior of
a disk. -/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace PlanarASD

/-- Proof of Lemma 10.4: at most `64^{n-1}` connected families of `n` mesh squares contain a given
square. -/
def ConnectedFamilies.Stmt : Prop :=
  ∀ (k : Fin 2 → ℤ) (n : ℕ),
    {S : Finset (Fin 2 → ℤ) | k ∈ S ∧ S.card = n ∧
      (touchGraph.induce (S : Set (Fin 2 → ℤ))).Connected}.encard ≤ (64 ^ (n - 1) : ℕ)

/-- §10.3: among `j` mesh squares there are at least `81^{-2} j` separated ones. -/
def SeparatedFamilies.Stmt : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ S : Finset (Fin 2 → ℤ), ∃ T ⊆ S, S.card ≤ 81 ^ 2 * T.card ∧
    IsSeparatedFamily L (T : Set (Fin 2 → ℤ))

/-- Proof of Proposition 9.2: the weak maximum principle for `ν Δu + b·∇u = 0` in a bounded
open set. -/
def WeakMaximumPrinciple.Stmt : Prop :=
  ∀ (W : Set Plane) (u : Plane → ℝ) (ν : ℝ) (b : Plane → Plane), IsOpen W →
    Bornology.IsBounded W → ContDiffOn ℝ 2 u W → ContinuousOn u (closure W) → 0 < ν →
    ContinuousOn b (closure W) →
    (∀ z ∈ W, ν * Laplacian.laplacian u z + ⟪b z, gradient u z⟫ = 0) →
    ∀ z ∈ W, (∃ w ∈ frontier W, u w ≤ u z) ∧ ∃ w ∈ frontier W, u z ≤ u w

/-- Proof of Lemma 8.3: the closed exterior of a disk is connected. -/
def ExteriorConnected.Stmt : Prop :=
  ∀ r : ℝ, 0 < r → IsConnected {z : Plane | r ≤ ‖z‖}

end PlanarASD
