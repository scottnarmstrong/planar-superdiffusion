module

public import PlanarASD.Defs.Shells

/-! Background statements on the fields: existence, laws, tails (Lemmas 4.1 and 4.2, §1.1). A field
is `IsFieldOf k W P ψ`, so `ψ` is a measurable map into `C(ℝ², ℝ)` and every `k x` is square
integrable. All fields of the paper have this form: `ψ`, `ψ̃`, one shell, sums of shells, and the
noise of some shells in some disk. The constants are uniform for `γ ∈ [b, 1 - b]` (§4); one fixed
`γ` is the case `b = min(γ, 1 - γ)`. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace PlanarASD

/-- Steps `u.shellinc` and `u.increment`, proof of Lemma 4.2: the variance of one shell, (4.6), and
the variance of an increment, (4.7), as statements on integrals. -/
def KernelIncrement.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ γ ∈ Icc b (1 - b), ∀ x y : Plane,
      (∀ n : ℤ, MemLp (partKernel (shells {n}) (shellKernel γ φ) x) 2 (noiseMeasure μ) ∧
        ∫ p, partKernel (shells {n}) (shellKernel γ φ) x p ^ 2 ∂noiseMeasure μ ≤
          C * (3 : ℝ) ^ (2 * γ * n) ∧
        ∫ p, (partKernel (shells {n}) (shellKernel γ φ) x p -
            partKernel (shells {n}) (shellKernel γ φ) y p) ^ 2 ∂noiseMeasure μ ≤
          C * (3 : ℝ) ^ (2 * γ * n) * min 1 ((3 : ℝ) ^ (-(2 * n)) * ‖x - y‖ ^ 2)) ∧
      MemLp (streamKernel γ φ x) 2 (noiseMeasure μ) ∧
      ∫ p, (streamKernel γ φ x p - streamKernel γ φ y p) ^ 2 ∂noiseMeasure μ ≤
        C * ‖x - y‖ ^ (2 * γ)

/-- Existence of the field of a kernel whose increments have a local Hölder bound. -/
def FieldExists.Stmt : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P →
    ∀ k : Plane → NoisePoint → ℝ, (∀ x, MemLp (k x) 2 (noiseMeasure μ)) → ∀ β : ℝ, 0 < β →
    (∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : Plane) R,
      ∀ y ∈ Metric.closedBall (0 : Plane) R,
        ∫ p, (k x p - k y p) ^ 2 ∂noiseMeasure μ ≤ C * ‖x - y‖ ^ (2 * β)) →
    ∃ ψ : Ω → C(Plane, ℝ), IsFieldOf k W P ψ

/-- Step `u.converge`, proof of Lemma 4.2: for every noise the fields `ψ` and `ψ̃` exist, for all
`γ` on the same space, and also the fields of their parts in a set `S` of the noise and of the sums
of shells `l ≤ 3 ^ n` without a centre. `S = univ` gives `ψ` and `ψ̃`. -/
def PartFieldExists.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P → ∀ γ ∈ Ioo (0 : ℝ) 1,
      ∀ S : Set NoisePoint, MeasurableSet S →
        (∃ ψ : Ω → C(Plane, ℝ), IsFieldOf (partKernel S (streamKernel γ φ)) W P ψ) ∧
        (∃ ψ : Ω → C(Plane, ℝ), IsFieldOf (partKernel S (tildeKernel γ φ)) W P ψ) ∧
        ∀ n : ℤ, S ⊆ shells (Iic n) →
          ∃ ψ : Ω → C(Plane, ℝ), IsFieldOf (partKernel S (shellKernel γ φ)) W P ψ

/-- Step `u.converge`, (1.4): the value of a field at `x` is the sum over the shells of
its parts, in `L²(P)`. -/
def ShellSum.Stmt : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P →
    ∀ (k : Plane → NoisePoint → ℝ) (ψ : Ω → C(Plane, ℝ)), IsFieldOf k W P ψ →
    ∀ (x : Plane) (g : ℤ → NoiseSpace μ),
      (∀ n, g n =ᵐ[noiseMeasure μ] partKernel (shells {n}) k x) →
      Tendsto (fun s : Finset ℤ => eLpNorm (fun ω => ψ ω x - ∑ n ∈ s, W (g n) ω) 2 P)
        atTop (𝓝 0)

/-- Continuity in `γ`, for one noise, locally uniformly in probability. It is used for
`p_n(γ)` in the proof of Proposition 6.1, in place of the weak convergence there. -/
def StreamGammaLimit.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P →
    ∀ (γ : ℕ → ℝ) (γ₀ : ℝ), (∀ n, γ n ∈ Ioo (0 : ℝ) 1) → γ₀ ∈ Ioo (0 : ℝ) 1 →
      Tendsto γ atTop (𝓝 γ₀) → ∀ (ψ : ℕ → Ω → C(Plane, ℝ)) (ψ₀ : Ω → C(Plane, ℝ)),
      (∀ n, IsFieldOf (streamKernel (γ n) φ) W P (ψ n)) → IsFieldOf (streamKernel γ₀ φ) W P ψ₀ →
      ∀ R δ : ℝ, 0 < δ →
        Tendsto (fun n => P {ω | ∃ x ∈ Metric.closedBall (0 : Plane) R, δ < |ψ n ω x - ψ₀ ω x|})
          atTop (𝓝 0)

/-- The law of a field on `C(ℝ², ℝ)` depends only on the covariance (§4.1, proof of Lemma 4.4). -/
def FieldLaw.Stmt : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (W : NoiseSpace μ → Ω → ℝ) (W' : NoiseSpace μ → Ω' → ℝ), IsIsonormal W P → IsIsonormal W' P' →
    ∀ (k k' : Plane → NoisePoint → ℝ) (ψ : Ω → C(Plane, ℝ)) (ψ' : Ω' → C(Plane, ℝ)),
      IsFieldOf k W P ψ → IsFieldOf k' W' P' ψ' →
      (∀ x y, ∫ p, k x p * k y p ∂noiseMeasure μ = ∫ p, k' x p * k' y p ∂noiseMeasure μ) →
      P.map ψ = P'.map ψ'

/-- Step `u.law`, §1.1: stationary increments together with triadic scaling, reflection, rotations.
Step `u.ergodic`, proof of Corollary 1.1: an event that is invariant under the triadic scaling has
probability zero or one. -/
def StreamInvariance.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ →
      (∀ (z : Plane) (n : ℤ), P.map (fun ω => rebase γ z ((3 : ℝ) ^ n) (ψ ω)) = P.map ψ) ∧
      P.map (fun ω => -ψ ω) = P.map ψ ∧
      (∀ U : Plane ≃ₗᵢ[ℝ] Plane,
        P.map (fun ω => (ψ ω).comp (U.toContinuousLinearEquiv : C(Plane, Plane))) = P.map ψ) ∧
      ∀ S : Set C(Plane, ℝ), MeasurableSet S → (∀ f, rebase γ 0 3 f ∈ S ↔ f ∈ S) →
        P {ω | ψ ω ∈ S} = 0 ∨ P {ω | ψ ω ∈ S} = 1

/-- Step `u.chaining`, (4.5), proof of Lemma 4.2, for an arbitrary continuous centred Gaussian field
on the square `[-1,1]²`. The constants are uniform if `β` and `β' - β` are at least `b`. The
event need not be measurable; the bound is for the outer measure. -/
def GaussianChaining.Stmt : Prop :=
  ∀ b : ℝ, 0 < b → ∃ c C : ℝ, 0 < c ∧ ∀ β β' : ℝ, b ≤ β → β + b ≤ β' → β' ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (G : Plane → Ω → ℝ),
      IsGaussianProcess G P → (∀ x, ∫ ω, G x ω ∂P = 0) → (∀ ω, Continuous fun x => G x ω) →
      ∀ a : ℝ, 0 < a →
        (∀ x y : Plane, (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
          ∫ ω, (G x ω - G y ω) ^ 2 ∂P ≤ a ^ 2 * ‖x - y‖ ^ (2 * β')) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | ∃ x y : Plane, (∀ i, |x i| ≤ 1) ∧ (∀ i, |y i| ≤ 1) ∧
            a * t * ‖x - y‖ ^ β < |G x ω - G y ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ 2))

/-- Lemma 4.2: the Hölder norm on the unit disk, for `ψ` and `ψ̃` and, with the same constants, for
the part of these fields that comes from an arbitrary set `S` of the noise (`S = univ` is the
paper's statement; `S = shells (Iic 0)` with `ψ̃` is the field `Ψ` of the proof of Lemma 10.5). The
norm is replaced by a measurable upper bound `N`, which is what the uses need; so nothing has to be
said about the measurability of a supremum. Uniform in `β`, `γ` as in §4; `β = γ / 2` is allowed
(§6). -/
def FieldHolderTail.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∃ c C : ℝ, 0 < c ∧ ∀ β γ : ℝ, b ≤ β → β + b ≤ γ → γ ≤ 1 - b →
      ∀ k ∈ ({streamKernel γ φ, tildeKernel γ φ} : Set (Plane → NoisePoint → ℝ)),
      ∀ S : Set NoisePoint, MeasurableSet S →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : NoiseSpace μ → Ω → ℝ) (ψ : Ω → C(Plane, ℝ)), IsIsonormal W P →
        IsFieldOf (partKernel S k) W P ψ →
        ∃ N : Ω → ℝ, Measurable N ∧
          (∀ᵐ ω ∂P, ∀ x ∈ Metric.closedBall (0 : Plane) 1, ∀ y ∈ Metric.closedBall (0 : Plane) 1,
            |ψ ω x| ≤ N ω ∧ |ψ ω x - ψ ω y| ≤ N ω * ‖x - y‖ ^ β) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (c * N ω ^ 2)) ∂P ≤ ENNReal.ofReal C

/-- Lemma 4.2, the growth of the stream: almost surely `|ψ(x)| ≤ A (1 + |x|)^{γ+ε}` for all `x`,
where `A` has moments of all orders. The null set and `A` depend on `ε`. -/
def StreamGrowth.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ → ∀ ε : ℝ, 0 < ε →
      ∃ A : Ω → ℝ, Measurable A ∧ (∀ p : ℕ, ∫⁻ ω, ‖A ω‖ₑ ^ p ∂P < ∞) ∧
        ∀ᵐ ω ∂P, ∀ x, |ψ ω x| ≤ A ω * (1 + ‖x‖) ^ (γ + ε)

/-- Lemma 4.1, (4.4): the sum of the shells `l > 3 ^ n`, with `m` derivatives, on the disk of radius
`R` around `z`, centred at `z` (the paper has `z = 0`). The paper has `n ≥ 0`; the proofs of
Lemmas 4.6, 10.5 and 10.6 also need finitely many shorter shells, so `n ≥ -n₁` and `C` depends on
`n₁`. Moments of every order `q`; the paper states `q = 2`. -/
def LongShells.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ b : ℝ, 0 < b → ∀ (m q n₁ : ℕ) (R : ℝ), ∃ C : ℝ, ∀ γ ∈ Icc b (1 - b),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : NoiseSpace μ → Ω → ℝ), IsIsonormal W P → ∀ (n : ℤ) (Z : Ω → C(Plane, ℝ)), -n₁ ≤ n →
        IsFieldOf (partKernel (shells (Ioi n)) (streamKernel γ φ)) W P Z →
        (∀ᵐ ω ∂P, ContDiff ℝ m (Z ω)) ∧ ∀ z : Plane, ∃ N : Ω → ℝ, Measurable N ∧
          (∀ᵐ ω ∂P, ∀ j ≤ m, ∀ x ∈ Metric.closedBall z R,
            ‖iteratedFDeriv ℝ j (fun y => Z ω y - Z ω z) x‖ ≤ N ω) ∧
          ∫⁻ ω, ‖N ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - γ) * q * n)))

end PlanarASD
