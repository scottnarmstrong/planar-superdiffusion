module

public import PlanarASD.Defs.Shells

/-! Section 4.1: the shells and parts of the noise (Lemma 4.1), and the change of one shell by a
shift (proof of Lemma 4.4, Lemma 4.8). The long shells are `LongShells`, the sum over the shells is
`ShellSum`. The shell `ψ_l`, `l = 3 ^ n`, is the field of
`partKernel (shells {n}) (shellKernel γ φ)`, and the shift by `h` adds `x ↦ ∫ k x * h` to the field
of the kernel `k`. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

/-- §1.1: streams exist for every `γ ∈ (0,1)`, and their law on `C(ℝ², ℝ)` is determined by `φ`,
`μ` and `γ`. Inputs: `IsonormalExists`, `PartFieldExists`, `FieldLaw`. -/
def StreamExists.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ γ ∈ Ioo (0 : ℝ) 1,
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ψ : Ω → C(Plane, ℝ)),
        IsProbabilityMeasure P ∧ IsStream φ μ γ P ψ) ∧
      ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
        [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (ψ : Ω → C(Plane, ℝ))
        (ψ' : Ω' → C(Plane, ℝ)), IsStream φ μ γ P ψ → IsStream φ μ γ P' ψ' → P.map ψ = P'.map ψ'

/-- Lemma 4.1, first sentence: stationarity and scaling, for the sum `Ψ` of the shells in `J`.
`J = {n}` is the statement of the paper, `J = Iic n` is used in the proofs of Lemmas 10.5 and 10.6.
The sum need not converge for every `J`; that it does is part of `IsFieldOf`. The independence is
`IndependentParts`. Input: `FieldLaw`. -/
def ShellsLaw.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ (γ : ℝ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
      (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
      (W : NoiseSpace μ → Ω → ℝ) (W' : NoiseSpace μ → Ω' → ℝ), IsIsonormal W P →
      IsIsonormal W' P' → ∀ (J : Set ℤ) (n : ℤ) (z : Plane) (Ψ : Ω → C(Plane, ℝ))
      (Ψ' : Ω' → C(Plane, ℝ)), IsFieldOf (partKernel (shells J) (shellKernel γ φ)) W P Ψ →
      IsFieldOf (partKernel (shells {j | j + n ∈ J}) (shellKernel γ φ)) W' P' Ψ' →
      P.map (fun ω => (3 : ℝ) ^ (-(γ * n)) •
        (Ψ ω).comp ⟨fun x : Plane => z + (3 : ℝ) ^ n • x, by fun_prop⟩) = P'.map Ψ'

/-- Lemma 4.1: the fields that depend on disjoint parts of the noise are independent. The parts are
different shells; or different regions of the noise (proofs of Lemmas 4.6 and 10.7); or the sets
`Ω_j` of the proof of Lemma 10.8 and their complement. -/
def IndependentParts.Stmt : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P →
    ∀ (ι : Type) (S : ι → Set NoisePoint) (k : ι → Plane → NoisePoint → ℝ)
      (X : ι → Ω → C(Plane, ℝ)), Pairwise (fun i j => Disjoint (S i) (S j)) →
      (∀ i, IsFieldOf (partKernel (S i) (k i)) W P (X i)) → iIndepFun X P

/-- Lemma 4.1, second sentence: the shell `3 ^ n` at `x` uses only the noise at physical points
within the distance `A₀ 3 ^ n` of `x`. The scale `u = p.2.1` lies in `[1/3, 1]` for almost every
noise point. -/
def ShellLocality.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (γ A₀ : ℝ), (∀ x, A₀ ≤ ‖x‖ → φ x = 0) → ∀ (x : Plane) (p : NoisePoint),
    p.2.1 ∈ Icc (1 / 3 : ℝ) 1 → shellKernel γ φ x p ≠ 0 →
      ‖x - physicalPoint p‖ < A₀ * (3 : ℝ) ^ p.1

/-- Lemma 4.1, second sentence, for fields (used in the proof of Lemma 4.6, in (10.8) and in the
proof of Lemma 12.5). `Ψ` is the sum of the shells in `J`, and `Y` is the part of `Ψ` from the noise
in `S`. If `S` contains the noise of these shells near `K`, then `Ψ = Y` on `K`; and `Y = 0` at the
points that are far from `S`. The kernel form is `ShellLocality`. -/
def ShellRestriction.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsScaleMeasure μ → ∀ γ A₀ : ℝ,
    (∀ x, A₀ ≤ ‖x‖ → φ x = 0) → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P →
      ∀ (J : Set ℤ) (S : Set NoisePoint) (Ψ Y : Ω → C(Plane, ℝ)),
      IsFieldOf (partKernel (shells J) (shellKernel γ φ)) W P Ψ →
      IsFieldOf (partKernel (shells J ∩ S) (shellKernel γ φ)) W P Y →
      (∀ K : Set Plane, (∀ p : NoisePoint, p.1 ∈ J →
          (∃ x ∈ K, ‖x - physicalPoint p‖ < A₀ * (3 : ℝ) ^ p.1) → p ∈ S) →
        ∀ᵐ ω ∂P, ∀ x ∈ K, Ψ ω x = Y ω x) ∧
      ∀ K : Set Plane, (∀ p ∈ S, p.1 ∈ J → ∀ x ∈ K, A₀ * (3 : ℝ) ^ p.1 ≤ ‖x - physicalPoint p‖) →
        ∀ᵐ ω ∂P, ∀ x ∈ K, Y ω x = 0

/-- Proof of Lemma 4.1: one shell is smooth, and its derivatives on a disk of radius `l = 3 ^ n`
have moments of all orders, of the size `l ^ (γ - j)`. Used in the proofs of (4.4) and
Lemma 12.5. -/
def ShellSmooth.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∀ m q : ℕ, ∃ C : ℝ, ∀ γ ∈ Icc b (1 - b),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P → ∀ (n : ℤ) (X : Ω → C(Plane, ℝ)),
        IsFieldOf (partKernel (shells {n}) (shellKernel γ φ)) W P X →
        (∀ᵐ ω ∂P, ContDiff ℝ m (X ω)) ∧ ∀ z : Plane, ∃ N : Ω → ℝ, Measurable N ∧
          (∀ᵐ ω ∂P, ∀ j ≤ m, ∀ x ∈ Metric.closedBall z ((3 : ℝ) ^ n),
            ‖iteratedFDeriv ℝ j (X ω) x‖ ≤ N ω * (3 : ℝ) ^ ((γ - j) * n)) ∧
          ∫⁻ ω, ‖N ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal C

/-- Step `u.shiftshell` of the proof of Lemma 4.4, and the shells in Lemma 4.8. If `h` vanishes on
all shells except `3 ^ n`, then the shift by `h` adds a smooth function `F` to this shell, `F - F 0`
to `ψ`, and `F` or `F - F 0` to `ψ̃`. The last clause is the bound of the paper for an increment in
a disk of radius `R`; the bounds of the derivatives are used in the proof of Lemma 10.5. For the
part of a shell in a set of the noise apply it to `S.indicator h`. -/
def ShellShift.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∀ m : ℕ, ∃ C : ℝ, ∀ γ ∈ Icc b (1 - b), ∀ (n : ℤ) (h : NoiseSpace μ),
      (∀ᵐ p ∂noiseMeasure μ, p.1 ≠ n → h p = 0) →
      ∃ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
        (∀ x, ∫ p, shellKernel γ φ x p * h p ∂noiseMeasure μ = F x) ∧
        (∀ x, ∫ p, streamKernel γ φ x p * h p ∂noiseMeasure μ = F x - F 0) ∧
        (∀ x, ∫ p, tildeKernel γ φ x p * h p ∂noiseMeasure μ = F x - if 0 < n then F 0 else 0) ∧
        (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ C * (3 : ℝ) ^ ((γ - j) * n) * ‖h‖) ∧
        ∀ R : ℝ, 0 < R → ∀ x y : Plane, ‖x - y‖ ≤ 2 * R →
          |F x - F y| ≤ C * ‖h‖ * R ^ γ * min (((3 : ℝ) ^ n / R) ^ γ) ((R / (3 : ℝ) ^ n) ^ (1 - γ))

end PlanarASD
