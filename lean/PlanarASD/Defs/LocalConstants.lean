module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.Exit
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Setup of §12.2: the hypothesis of Proposition 12.6, the random constants of Lemma
12.5, the energy `E(ρ)`, the exit event, and probabilities that are averaged over the stream. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Gradient

namespace PlanarASD

/-- The event `sup_{s ≤ T} |X_s - y| ≥ ρ` (Proposition 12.6, Lemma 13.1). The supremum is attained,
because paths
are continuous; the event is closed. -/
def reaches (y : Plane) (ρ : ℝ) (T : ℝ≥0) : Set Path := {x | ∃ s ≤ T, ρ ≤ ‖x s - y‖}

/-- `E 𝐏^{ψ,y}[E_ω] ≤ b`, where the event `E_ω` may depend on the stream: for every family of laws
which is almost surely the diffusion of the stream, the probability is measurable in `ω` up to a
null set, and its mean is at most `b`. Such families exist by Proposition 12.4, and two of them
agree almost surely. -/
def MeanProbLE {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) (ν : ℝ) (ψ : Ω → C(Plane, ℝ))
    (y : Plane) (E : Ω → Set Path) (b : ℝ≥0∞) : Prop :=
  ∀ Q : Ω → Kernel Plane Path, (∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (Q ω)) →
    AEMeasurable (fun ω => Q ω y (E ω)) Pr ∧ ∫⁻ ω, Q ω y (E ω) ∂Pr ≤ b

/-- The hypothesis of Proposition 12.6 on the moments, with the constants `C_q = K q`:
`E[|C_ν(S)|^q]^{1/q} ≤ C_q H l^{-σ}` for every triadic square `S` of side `l ≤ 1`, at any position.
The bound contains that `|C_ν(S)|` is measurable, see `Moments.Stmt`. -/
def HasInverseMoments {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → C(Plane, ℝ))
    (ν H σ : ℝ) (K : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → ∀ (z : Plane) (l : ℝ), IsTriadic l → l ≤ 1 →
    eLpNorm (fun ω => coarseNorm (openSquare z l) ν (ψ ω)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (K q * H * l ^ (-σ))

/-- `ζ = ⅛ min(γ, 1 - γ)`, Lemma 12.5. -/
noncomputable def localGap (γ : ℝ) : ℝ := min γ (1 - γ) / 8

/-- The number `A_P` of (12.14), Lemma 12.5, for the square `P` with centre `z` and side one: the
smallest `A ≥ 1` with `K_ν(S) ≤ A H^{1/2} l^{-σ/2-ζ}` for all `S ∈ 𝒟_j(P)`, `l = 3^{-j}`. It is a
supremum in `[0,∞]`, finite for every continuous stream. -/
noncomputable def localBound (ν H σ ζ : ℝ) (z : Plane) (f : Plane → ℝ) : ℝ≥0∞ :=
  max 1 (⨆ (j : ℕ) (k : Fin 2 → Fin (3 ^ j)), ENNReal.ofReal
    (cellSumK (subCentre z 1 (3 ^ j) k) (1 / 3 ^ j) ν f / (√H * ((3 : ℝ) ^ j) ^ (σ / 2 + ζ))))

/-- (12.15), Lemma 12.5, for the square with centre `z` and side one: `f = Y_j + (f - Y_j)` with a
small
part `Y_j`, `|Y_j| ≤ M l^{γ-ζ}`, and a smooth part with the gradient bound `M l^{γ-1-ζ}`,
`l = 3^{-j}`. In the paper `Y_j = ψ_{≤ l}` is the sum of the shells up to `l`. -/
structure IsSplitBound (γ ζ M : ℝ) (z : Plane) (f : Plane → ℝ) (Y : ℕ → Plane → ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ 1 fun x => f x - Y j x
  small : ∀ j, ∀ x ∈ closedSquare z 1, |Y j x| ≤ M * ((3 : ℝ) ^ j) ^ (-(γ - ζ))
  smooth : ∀ j, ∀ x ∈ closedSquare z 1,
    ‖∇ (fun y => f y - Y j y) x‖ ≤ M * ((3 : ℝ) ^ j) ^ (1 - γ + ζ)

/-- The hypothesis of Lemma 12.7 on the random constant `A`, §12.2, in the square
`(-m, m)²`: it bounds the numbers `A_P` and `M_P` of all squares `P = k + [0,1]²` in `[-m, m]²`. -/
def IsLocalConstant (γ σ ν H : ℝ) (m : ℕ) (f : Plane → ℝ) (Y : ℕ → Plane → ℝ) (A : ℝ) : Prop :=
  1 ≤ A ∧ ∀ k : Fin 2 → ℤ, meshSquare 1 k ⊆ closedSquare 0 (2 * m) →
    localBound ν H σ (localGap γ) (meshCentre 1 k) f ≤ ENNReal.ofReal A ∧
    IsSplitBound γ (localGap γ) A (meshCentre 1 k) f Y

/-- `∫_A (λ w² + ν |∇w|²)`, the numbers `E(ρ)` of §12.2 and `𝒲(A)` of (13.11), §13.2; `p` is the
gradient of `w`. -/
noncomputable def exitEnergy (lam ν : ℝ) (w : Plane → ℝ) (p : Plane → Plane) (A : Set Plane) : ℝ :=
  ∫ x in A, (lam * w x ^ 2 + ν * ‖p x‖ ^ 2)

end PlanarASD
