module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.Cost

/-! Section 11: the ring `Λ`, its solution `u[ψ]` and the energy (§11.1), the sets `T_n`,
the seminorm of cell means (§11.2), cells and the added function `H_Q` (§11.3), the local
bounds and good cells (§11.4). Everything is for one stream `f`. -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal Gradient

namespace PlanarASD

/-- The ring `Λ`: the interior of `3Q₀` without the closed square `Q₀`, §11.1. -/
def ringDomain : Set Plane := openSquare 0 3 \ closedSquare 0 1

/-- `u = u[f]` with the gradient `p`, §11.1: `u ∈ H¹(Λ)` has the boundary values `1` on `∂Q₀` and
`0` on `∂(3Q₀)`, and it is a solution for the stream `-f`, (11.1). The boundary values are those
of a smooth function that is `1` near `Q₀` and has compact support in the interior of `3Q₀`. Two
such functions differ by a test function in `Λ`, so it does not matter which one is taken. -/
structure IsRingSolution (ν : ℝ) (f : Plane → ℝ) (u : Plane → ℝ) (p : Plane → Plane) : Prop where
  boundary : ∃ V, IsTest (openSquare 0 3) V ∧ (∀ᶠ x in 𝓝ˢ (closedSquare 0 1), V x = 1) ∧
    IsH10 ringDomain (u - V) (p - ∇ V)
  isWeakSolution : IsWeakSolution ringDomain ν (fun x => -f x) 0 u p

/-- `‖w‖²_E = ν ∫_E |∇w|²` of §11.1, where `p` is the gradient of `w`. -/
noncomputable def energyOn (ν : ℝ) (p : Plane → Plane) (E : Set Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ν * ∫⁻ x in E, ‖p x‖ₑ ^ 2

/-- `‖u[f]‖²_{E ∩ Λ}`, §11.1; `κ[f]` is `ringEnergy ν f univ`. The supremum is over one number: the
solution exists, and its gradient is unique almost everywhere (`RingSolution.Stmt`). -/
noncomputable def ringEnergy (ν : ℝ) (f : Plane → ℝ) (E : Set Plane) : ℝ≥0∞ :=
  ⨆ (u : Plane → ℝ) (p : Plane → Plane) (_ : IsRingSolution ν f u p), energyOn ν p (E ∩ ringDomain)

/-- The normalized energy measure `𝔪[f](E)`, §11.1. Here `0 < κ[f] < ∞` (`RingSolution.Stmt`). -/
noncomputable def ringMass (ν : ℝ) (f : Plane → ℝ) (E : Set Plane) : ℝ≥0∞ :=
  ringEnergy ν f E / ringEnergy ν f univ

/-- The annulus `W = {0.74 ≤ |x| ≤ 1.26}`, §11.1. -/
def ringCore : Set Plane := {x | 0.74 ≤ ‖x‖ ∧ ‖x‖ ≤ 1.26}

/-- The length `l = 3^{-j}` of the depth `j`, §11.1. -/
noncomputable def depthLen (j : ℕ) : ℝ := (3 : ℝ)⁻¹ ^ j

/-- `x` is separated at the depth `j`, §11.1. -/
def IsSeparatedAt (f : Plane → ℝ) (j : ℕ) (x : Plane) : Prop :=
  Disjoint (f '' Metric.sphere x (2 * depthLen j)) (f '' Metric.sphere x (4 * depthLen j))

/-- `T_n[f]`, §11.1: the points of `W` that are not separated at any depth `j` with `5 ≤ j < n`. -/
def unseparated (f : Plane → ℝ) (n : ℕ) : Set Plane :=
  {x ∈ ringCore | ∀ j, 5 ≤ j → j < n → ¬ IsSeparatedAt f j x}

/-- The exponent `σ = (1 + γ)/4`, §11.2. -/
noncomputable def cellExponent (γ : ℝ) : ℝ := (1 + γ) / 4

/-- The seminorm `[w]_B` of (11.5), §11.2, where `B` is the square with centre `z` and
side `s`, and `p` is the gradient of `w`. For `p ∈ L²(B)` and `σ ≥ 0` the numbers are bounded by the
norm of `p`. -/
noncomputable def cellNorm (σ : ℝ) (z : Plane) (s : ℝ) (p : Plane → Plane) : ℝ :=
  ⨆ i : ℕ, (3 : ℝ) ^ (-(σ * i)) * √(∫ x in openSquare z s, ‖cellMean z s i p x‖ ^ 2)

/-- The centre `z_Q` of the mesh square of side `3^{-j-3}` with the index `k`, §11.3. -/
noncomputable def ringCentre (j : ℕ) (k : Fin 2 → ℤ) : Plane := meshCentre (depthLen (j + 3)) k

/-- The mesh square `Q` of side `3^{-j-3}` with the index `k`, §11.3. -/
noncomputable def ringCell (j : ℕ) (k : Fin 2 → ℤ) : Set Plane := meshSquare (depthLen (j + 3)) k

/-- `Q` is a cell of depth `j`, §11.3. -/
def IsRingCell (j : ℕ) (k : Fin 2 → ℤ) : Prop := 5 ≤ j ∧ (ringCell j k ∩ ringCore).Nonempty

/-- The function `χ` of §11.3 and the squares `B_1, …, B_N` of side `1/3` with the centres `b i`.
The paper fixes them; here they are arguments. They exist: `exists_ringShape`. -/
structure IsRingShape (χ : C(Plane, ℝ)) {N : ℕ} (b : Fin N → Plane) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) χ
  radial : ∀ x y : Plane, ‖x‖ = ‖y‖ → χ x = χ y
  mem_Icc : ∀ y, χ y ∈ Icc (0 : ℝ) 1
  eq_one : ∀ y : Plane, |‖y‖ - 2| ≤ 1 / 4 → χ y = 1
  eq_zero : ∀ y : Plane, ¬ (3 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 2) → χ y = 0
  square_subset : ∀ i, closedSquare (b i) (1 / 3) ⊆ {y | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 3}
  cover : tsupport χ ⊆ ⋃ i, openSquare (b i) (1 / 3)

/-- The added function `H_Q(x) = K l^γ χ((x - z_Q)/l)`, `l = 3^{-j}`, §11.3. -/
noncomputable def ringBump (γ : ℝ) (χ : C(Plane, ℝ)) (K : ℝ) (j : ℕ) (k : Fin 2 → ℤ) :
    C(Plane, ℝ) :=
  ⟨fun x => K * depthLen j ^ γ * χ ((depthLen j)⁻¹ • (x - ringCentre j k)), by fun_prop⟩

/-- The centre of the square `B_{Q,i} = z_Q + l B_i`, whose side is `l/3`, §11.3. -/
noncomputable def coverCentre {N : ℕ} (b : Fin N → Plane) (j : ℕ) (k : Fin 2 → ℤ) (i : Fin N) :
    Plane := ringCentre j k + depthLen j • b i

/-- `V_Q`, the union of the squares `B_{Q,i}`, §11.3. -/
def coverSet {N : ℕ} (b : Fin N → Plane) (j : ℕ) (k : Fin 2 → ℤ) : Set Plane :=
  ⋃ i, closedSquare (coverCentre b j k i) (depthLen j / 3)

/-- The local bounds (11.10), §11.3, for the stream `f`. -/
def HasCellBounds (γ : ℝ) {N : ℕ} (b : Fin N → Plane) (M ν : ℝ) (j : ℕ) (k : Fin 2 → ℤ)
    (f : Plane → ℝ) : Prop :=
  ∀ (i : Fin N) (m : ℕ) (k' : Fin 2 → Fin (3 ^ m)),
    coarseNorm (cell (coverCentre b j k i) (depthLen j / 3) m k') ν f ≤
      M ^ 2 * depthLen j ^ (-γ) * (3 : ℝ) ^ (2 * cellExponent γ * m)

/-- `δ`, Lemma 11.4: the largest number with `1/δ ∈ ℕ` and `δ ≤ (2 C₁ K M²)⁻¹`, for positive `C₁`,
`K`, `M`. The constant `C₁` of Lemma 11.4 is an argument (`docs/constants.md`, point 7). -/
noncomputable def ampStep (C₁ K M : ℝ) : ℝ := (⌈2 * C₁ * K * M ^ 2⌉₊ : ℝ)⁻¹

/-- (11.10) holds for all streams `f + t H_Q`, `t ∈ δℤ ∩ [-2,2]`, Lemma 11.4, §11.4. -/
def HasGridBounds (γ : ℝ) (χ : C(Plane, ℝ)) {N : ℕ} (b : Fin N → Plane) (C₁ K M ν : ℝ) (j : ℕ)
    (k : Fin 2 → ℤ) (f : C(Plane, ℝ)) : Prop :=
  ∀ m : ℤ, |m * ampStep C₁ K M| ≤ 2 →
    HasCellBounds γ b M ν j k ⇑(f + (m * ampStep C₁ K M) • ringBump γ χ K j k)

/-- The ring `{l ≤ |x - z_Q| ≤ 5l}` of (11.19). -/
def goodRing (j : ℕ) (k : Fin 2 → ℤ) : Set Plane :=
  {x | depthLen j ≤ ‖x - ringCentre j k‖ ∧ ‖x - ringCentre j k‖ ≤ 5 * depthLen j}

/-- The cell with the index `k` of depth `j` is good for the stream `f`, §11.4. -/
def IsGoodCell (γ : ℝ) (χ : C(Plane, ℝ)) {N : ℕ} (b : Fin N → Plane) (C₁ K M ν : ℝ) (j : ℕ)
    (k : Fin 2 → ℤ) (f : C(Plane, ℝ)) : Prop :=
  osc f (goodRing j k) < K * depthLen j ^ γ ∧ HasGridBounds γ χ b C₁ K M ν j k f

end PlanarASD
