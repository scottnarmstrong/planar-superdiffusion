module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Superdiffusion and contour lines in planar random flows: Theorems A, B, C, D and Corollary 1.1

The main theorems of the paper *Superdiffusion and contour lines in planar random flows*.

* **Theorem A**, the crossing exponent (§1.2): `TheoremA`, copied from
  `PlanarASD.TheoremA.Stmt`.
* **Corollary 1.1**, the dimension of the contours (§1.2): `ContourDimension`, copied from
  `PlanarASD.ContourDimension.Stmt`.
* **Theorem B**, the effective diffusivity (§1.3): `TheoremB`, copied from
  `PlanarASD.TheoremB.Stmt`.
* **Theorem C**, the motion of the particle (§1.4): `TheoremC`, copied from
  `PlanarASD.TheoremC.Stmt`.
* **Theorem D**, the regime `F < 0` (§1.4): `TheoremD`, copied from `PlanarASD.TheoremD.Stmt`.

This file defines the white noise on scales and places, the stream function `ψ`, the crossing
exponent `α`, contours and box dimensions, the coarse-grained inverse and its mean `c(ν)`, and the
diffusion with generator `∇·((νI + ψJ)∇)`.
Every definition is copied word for word from the library, without the declarations that the
theorems do not use. The docstrings are copied too, except that of `meanInv`.
`isOpen_crossing` is a proof, not a definition: it shows that the crossing event is
measurable, so that its measure is a probability. The module is named above each part. Places such
as §1.1 or (1.4) are those of the paper. The last theorem states the results; its proof is in
`Solution.lean`.

Notes.
* Integrals, limits and suprema are numbers in Lean even where they do not converge. A statement
  that reads one asserts the condition that makes it the paper's object, for example `Integrable` in
  Theorem B.
* `ForExponents` quantifies over all kernels, scale measures, `γ ∈ (0,1)` and the crossing exponent
  `α`, whose existence is part of Theorem A.
* `EveryStream` quantifies over all realizations of the stream function; Theorem A says that one
  exists.
* The diffusion is a Markov family of laws on continuous paths with the given generator, started at
  its starting point. Theorems C and D assert that it exists and is unique.
-/

@[expose] public section

namespace PlanarASDComparator.Main

/-! ## The plane

Copied from `PlanarASD.Defs.Basic`. -/

section

/-- The plane with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The rotation `J (x₁, x₂) = (-x₂, x₁)`, §1.1. -/
noncomputable def rot (x : Plane) : Plane := WithLp.toLp 2 ![-x 1, x 0]

/-- The open square with centre `z` and side `l`, sides parallel to the axes (§3). -/
def openSquare (z : Plane) (l : ℝ) : Set Plane := {x | ∀ i, |x i - z i| < l / 2}

end

/-! ## The white noise and the stream function

Copied from `PlanarASD.Defs.Field`. -/

section

open MeasureTheory Set ProbabilityTheory
open scoped RealInnerProductSpace

/-- The point `(k, u, y)`: shell `l = 3 ^ k`, scale `u`, position `y`. -/
abbrev NoisePoint := ℤ × ℝ × Plane

/-- Counting measure in the shell, `μ` in `u`, Lebesgue measure in `y`. -/
noncomputable def noiseMeasure (μ : Measure ℝ) : Measure NoisePoint :=
  (Measure.count : Measure ℤ).prod (μ.prod (volume : Measure Plane))

/-- The Hilbert space `ℋ` of §4.1. -/
noncomputable abbrev NoiseSpace (μ : Measure ℝ) := Lp ℝ 2 (noiseMeasure μ)

/-- The hypotheses on `φ` in §1.1. -/
structure IsKernel (φ : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  radial : ∀ x y : Plane, ‖x‖ = ‖y‖ → φ x = φ y
  hasCompactSupport : HasCompactSupport φ
  integral_ne_zero : (∫ x, φ x) ≠ 0

/-- The hypotheses on `μ` in §1.1; finiteness is the instance `IsFiniteMeasure μ`. -/
structure IsScaleMeasure (μ : Measure ℝ) : Prop where
  ne_zero : μ ≠ 0
  concentrated : μ (Icc (1 / 3) 1)ᶜ = 0

/-- `W` is a centred Gaussian family on `H` with covariance the inner product. -/
structure IsIsonormal {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (W : H → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ h, Measurable (W h)
  isGaussianProcess : IsGaussianProcess W P
  integral_eq_zero : ∀ h, ∫ ω, W h ω ∂P = 0
  integral_mul : ∀ g h, ∫ ω, W g ω * W h ω ∂P = ⟪g, h⟫

/-- `λ = l u`. -/
noncomputable def scale (p : NoisePoint) : ℝ := (3 : ℝ) ^ p.1 * p.2.1

/-- The integrand of all shells at the point `x`, (4.1). -/
noncomputable def shellKernel (γ : ℝ) (φ : Plane → ℝ) (x : Plane) (p : NoisePoint) : ℝ :=
  scale p ^ γ * φ ((scale p)⁻¹ • x - p.2.2)

/-- The integrand of `ψ x`, (1.4). -/
noncomputable def streamKernel (γ : ℝ) (φ : Plane → ℝ) (x : Plane) (p : NoisePoint) : ℝ :=
  shellKernel γ φ x p - shellKernel γ φ 0 p

/-- `ψ` is a continuous random field whose value at `x` is almost surely `∫ k x dW`. The function
`k x` must be square integrable: the class `g` is part of the statement. -/
structure IsFieldOf {μ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] (k : Plane → NoisePoint → ℝ)
    (W : NoiseSpace μ → Ω → ℝ) (P : Measure Ω) (ψ : Ω → C(Plane, ℝ)) : Prop where
  measurable : Measurable ψ
  eval : ∀ x, ∃ g : NoiseSpace μ, g =ᵐ[noiseMeasure μ] k x ∧ (fun ω => ψ ω x) =ᵐ[P] W g

/-- `ψ` is the stream function (1.4) for the function `φ`, the measure `μ` and the exponent `γ`,
on the probability space `(Ω, P)`: a continuous function whose values are the integrals in (1.4)
for one noise. -/
def IsStream (φ : Plane → ℝ) (μ : Measure ℝ) (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : Ω → C(Plane, ℝ)) : Prop :=
  ∃ W : NoiseSpace μ → Ω → ℝ, IsIsonormal W P ∧ IsFieldOf (streamKernel γ φ) W P ψ

/-- `S φ μ γ` holds for all parameters of the model, §1.1 and §3. -/
def ForModels (S : (Plane → ℝ) → Measure ℝ → ℝ → Prop) : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    ∀ γ ∈ Ioo (0 : ℝ) 1, S φ μ γ

/-- `S` holds for every stream with the parameters `φ`, `μ`, `γ`, on every probability space. A
constant that stands before `EveryStream` depends on the parameters only (§3). -/
def EveryStream (φ : Plane → ℝ) (μ : Measure ℝ) (γ : ℝ)
    (S : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω → (Ω → C(Plane, ℝ)) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ψ : Ω → C(Plane, ℝ)),
    IsStream φ μ γ P ψ → S P ψ

end

/-! ## Crossings and the exponent

Copied from `PlanarASD.Defs.Crossing`. -/

section

open MeasureTheory Set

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

end

/-! ## Contours and box dimensions

Copied from `PlanarASD.Defs.Contour`. -/

section

open Filter Set Topology
open scoped ENNReal NNReal

/-- `K` is a contour of `f`: a connected component of a level set. -/
def IsContour (f : Plane → ℝ) (K : Set Plane) : Prop :=
  ∃ x, K = connectedComponentIn {y | f y = f x} x

/-- The upper box dimension of `K` is at most `D`; `coveringNumber` is the least number of disks of
radius `r`. -/
def UpperBoxDimLE (K : Set Plane) (D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ≥0 in 𝓝[>] 0,
    (Metric.coveringNumber r K : ℝ≥0∞) ≤ ENNReal.ofReal ((r : ℝ) ^ (-(D + ε)))

/-- The lower box dimension of `K` is at least `D`. -/
def LowerBoxDimGE (K : Set Plane) (D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ≥0 in 𝓝[>] 0,
    ENNReal.ofReal ((r : ℝ) ^ (-(D - ε))) ≤ (Metric.coveringNumber r K : ℝ≥0∞)

end

/-! ## Weak solutions

Copied from `PlanarASD.Defs.Sobolev`. -/

section

open MeasureTheory Filter Topology
open scoped Gradient RealInnerProductSpace

/-- Smooth test functions with compact support in `U`. -/
structure IsTest (U : Set Plane) (φ : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ U

/-- `u ∈ H¹(U)` with the gradient `p`. -/
structure IsH1 (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) : Prop where
  memLp : MemLp u 2 (volume.restrict U)
  gradMemLp : MemLp p 2 (volume.restrict U)
  weakGrad : ∀ φ, IsTest U φ → ∀ i : Fin 2,
    ∫ x in U, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x in U, p x i * φ x

/-- `u ∈ H¹₀(U)` with the gradient `p`: a limit in `H¹(U)` of test functions. -/
structure IsH10 (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) : Prop extends IsH1 U u p where
  approx : ∃ φ : ℕ → Plane → ℝ, (∀ n, IsTest U (φ n)) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict U)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - p x) 2 (volume.restrict U)) atTop (𝓝 0)

/-- The flux `(ν I + ψ J) p` of §1.1. -/
noncomputable def flux (ν : ℝ) (ψ : Plane → ℝ) (p : Plane → Plane) (x : Plane) : Plane :=
  ν • p x + ψ x • rot (p x)

/-- `-∇·((ν I + ψ J) ∇u) = f` in `U`, `u ∈ H¹(U)` (§5.1, §5.3). -/
structure IsWeakSolution (U : Set Plane) (ν : ℝ) (ψ f : Plane → ℝ) (u : Plane → ℝ)
    (p : Plane → Plane) : Prop extends IsH1 U u p where
  eqn : ∀ w r, IsH10 U w r → ∫ x in U, ⟪flux ν ψ p x, r x⟫ = ∫ x in U, f x * w x

end

/-! ## The coarse-grained inverse

Copied from `PlanarASD.Defs.Inverse`. -/

section

open MeasureTheory Set
open scoped RealInnerProductSpace

/-- The numbers `2 e·⨍∇u - ν ⨍|∇u|²` of (1.9), §1.3. -/
def responseValues (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) (e : Plane) : Set ℝ :=
  {m | ∃ u p, IsWeakSolution U ν ψ 0 u p ∧
    m = 2 * ⟪e, ⨍ x in U, p x⟫ - ν * ⨍ x in U, ‖p x‖ ^ 2}

/-- The number `e · C_ν(U) e`. -/
noncomputable def responseForm (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) (e : Plane) : ℝ :=
  sSup (responseValues U ν ψ e)

/-- The matrix `C_ν(U)`, by polarization of the form. -/
noncomputable def coarseInv (U : Set Plane) (ν : ℝ) (ψ : Plane → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (responseForm U ν ψ (EuclideanSpace.single i 1 + EuclideanSpace.single j 1) -
    responseForm U ν ψ (EuclideanSpace.single i 1) -
    responseForm U ν ψ (EuclideanSpace.single j 1)) / 2

/-- `c(ν) = ½ E[tr C_ν(Q)]` with the unit square `Q` centred at the origin, §1.3. For
a stream and `ν > 0` the integrand is integrable; this is part of `TheoremB`. -/
noncomputable def meanInv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → Plane → ℝ)
    (ν : ℝ) : ℝ :=
  2⁻¹ * ∫ o, (coarseInv (openSquare 0 1) ν (ψ o)).trace ∂P

end

/-! ## The diffusion

Copied from `PlanarASD.Defs.Particle`. -/

section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal Gradient RealInnerProductSpace

/-- Continuous paths `[0,∞) → ℝ²` with the compact-open topology. Mathlib gives it the Borel
σ-algebra (`ContinuousMap.measurableSpace`), which is the one generated by the evaluations
(`ContinuousMap.borel_eq_iSup_comap_eval`). -/
abbrev Path : Type := C(ℝ≥0, Plane)

/-- The σ-algebra of the path up to time `s`. -/
noncomputable def pathFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Path) :=
  Filtration.natural (fun t (ω : Path) => ω t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)

/-- The path after time `s`. -/
def shift (s : ℝ≥0) (ω : Path) : Path := ω.comp ⟨fun t => s + t, by fun_prop⟩

/-- `{t < τ_U}`: the path stays in `U` up to time `t` (§12.1, proof of Proposition 12.4). -/
def stays (U : Set Plane) (t : ℝ≥0) : Set Path := {ω | ∀ s ≤ t, ω s ∈ U}

/-- `u ∈ H¹₀(U)` is the weak solution of `λ u - 𝓛_ν u = f` in `U`. Only the values in `U` matter. -/
def IsDirichletSolution (ν : ℝ) (ψ : Plane → ℝ) (U : Set Plane) (lam : ℝ)
    (f u : Plane → ℝ) : Prop :=
  ∃ p : Plane → Plane, IsH10 U u p ∧ ∀ φ, IsTest U φ →
    lam * (∫ x in U, u x * φ x) + ∫ x in U, ⟪flux ν ψ p x, ∇ φ x⟫ = ∫ x in U, f x * φ x

/-- `𝐄^x[f(X_t) 1_{t < τ_U}]`, the left side of (12.4), Definition 12.1. -/
noncomputable def killedExpect (P : Kernel Plane Path) (U : Set Plane) (t : ℝ≥0)
    (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ ω in stays U t, f (ω t) ∂(P x)

/-- `∫₀^∞ e^{-λt} 𝐄^x[f(X_t) 1_{t < τ_U}] dt`. -/
noncomputable def killedResolvent (P : Kernel Plane Path) (U : Set Plane) (lam : ℝ)
    (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * killedExpect P U t.toNNReal f x

/-- Definition 12.1 in Laplace form: in every open square the resolvent of the
killed particle is the continuous version of the solution of the Dirichlet problem. -/
def HasGenerator (ν : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ lam : ℝ, 0 < lam → ∀ f : Plane → ℝ,
    Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
    ContinuousOn (killedResolvent P (openSquare z l) lam f) (openSquare z l) ∧
    IsDirichletSolution ν ψ (openSquare z l) lam f (killedResolvent P (openSquare z l) lam f)

/-- The laws `P x`, `x ∈ ℝ²`, are the laws `𝐏^{ψ,x}` of the diffusion with generator `𝓛_ν = ∇·((νI +
ψJ)∇)`: continuous paths which do not explode (the path space), start at `x`, the Markov property,
and the generator. -/
structure IsDiffusion (ν : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) : Prop where
  isMarkovKernel : IsMarkovKernel P
  start : ∀ x, ∀ᵐ ω ∂(P x), ω 0 = x
  markov : ∀ (x : Plane) (s : ℝ≥0) (A B : Set Path),
    MeasurableSet[pathFiltration s] A → MeasurableSet B →
    P x (A ∩ shift s ⁻¹' B) = ∫⁻ ω in A, P (ω s) B ∂(P x)
  generator : HasGenerator ν ψ P

end

/-! ## The motion

Copied from `PlanarASD.Defs.Motion`. -/

section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

/-- `m(t) = t^{e + o(1)}` as `t → ∞`, with values in `[0,∞]`: `m(t)` is finite and positive for
large `t`. -/
def IsPowerAt (e : ℝ) (m : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
    ENNReal.ofReal ((t : ℝ) ^ (e - ε)) ≤ m t ∧ m t ≤ ENNReal.ofReal ((t : ℝ) ^ (e + ε))

/-- `𝐄[|X_t|^p]^{1/p}`. -/
noncomputable def displacement (P : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  eLpNorm (fun ω : Path => ω t) (ENNReal.ofReal p) (P 0)

/-- `inf_y 𝐄[|X_t - y|^p]^{1/p}`. -/
noncomputable def spread (P : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨅ y : Plane, eLpNorm (fun ω : Path => ω t - y) (ENNReal.ofReal p) (P 0)

/-- `𝐄[|X_t - X'_t|^p]^{1/p}` for two particles which are independent given the stream. -/
noncomputable def separation (P : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  eLpNorm (fun q : Path × Path => q.1 t - q.2 t) (ENNReal.ofReal p) ((P 0).prod (P 0))

/-- `𝐄[sup_{s ≤ t} |X_s|^p]^{1/p}`. The supremum is that of a continuous function on `[0,t]`. -/
noncomputable def maximal (P : Kernel Plane Path) (p : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  eLpNorm (fun ω : Path => ⨆ s : Iic t, ‖ω s‖) (ENNReal.ofReal p) (P 0)

/-- The conclusion of Theorem C for one stream, (1.14) and (1.15). -/
def QuenchedMotion (z : ℝ) (P : Kernel Plane Path) : Prop :=
  (∀ x, ∀ᵐ ω ∂(P x), Tendsto (fun t : ℝ≥0 => Real.log ‖ω t - x‖ / Real.log t) atTop (𝓝 (1 / z))) ∧
  ∀ p : ℝ, 0 < p → IsPowerAt (1 / z) (displacement P p) ∧ IsPowerAt (1 / z) (spread P p) ∧
    IsPowerAt (1 / z) (separation P p) ∧ IsPowerAt (1 / z) (maximal P p)

end

/-! ## The theorems

Copied from `PlanarASD.Statements.Main`. -/

section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

/-- **Theorem A**. The first line says that streams exist; `D = 2 - γ - α` lies in `(1, 2
- γ)` because `0 < α < 1 - γ`. -/
def TheoremA : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ], IsKernel φ → IsScaleMeasure μ →
    (∀ γ ∈ Ioo (0 : ℝ) 1, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ψ : Ω → C(Plane, ℝ)),
      IsProbabilityMeasure P ∧ IsStream φ μ γ P ψ) ∧
    ∃ α : ℝ → ℝ, ContinuousOn α (Ioo 0 1) ∧
      (∀ γ ∈ Ioo (0 : ℝ) 1, 0 < α γ ∧ α γ < 1 - γ ∧ IsCrossingExponent φ μ γ (α γ) ∧
        (γ ≤ 1 / 2 → excess γ (α γ) < 0) ∧ (2 / 3 ≤ γ → 0 < excess γ (α γ))) ∧
      ∃ γc ∈ Ioo (1 / 2 : ℝ) (2 / 3), excess γc (α γc) = 0 ∧ ∀ γ ∈ Ioo 0 γc, excess γ (α γ) < 0

/-- **Corollary 1.1**, the box dimension of the contours, with `D = 2 - γ - α`. -/
def ContourDimension : Prop :=
  ForExponents fun φ μ γ α => EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P,
    (∀ K, IsContour (ψ ω) K → Bornology.IsBounded K ∧ UpperBoxDimLE K (2 - γ - α)) ∧
      ∃ K, IsContour (ψ ω) K ∧ UpperBoxDimLE K (2 - γ - α) ∧ LowerBoxDimGE K (2 - γ - α)

/-- **Theorem B**, with `c(ν) = meanInv P ψ ν` and `F = excess γ α`. The constant `c₀`
does not depend on the stream. The second clause says that the expectation in `c(ν)` is meaningful
for every `ν > 0`. -/
def TheoremB : Prop :=
  ForExponents fun φ μ γ α =>
    (∃ c₀ : ℝ, 0 < c₀ ∧ EveryStream φ μ γ fun P ψ => ∀ ν ∈ Ioc (0 : ℝ) 1,
      c₀ * ν ^ (-(excess γ α / γ)) ≤ meanInv P (fun ω => ψ ω) ν) ∧
    EveryStream φ μ γ fun P ψ =>
      (∀ ν : ℝ, 0 < ν → Integrable (fun ω => (coarseInv (openSquare 0 1) ν (ψ ω)).trace) P) ∧
      Tendsto (fun ν : ℝ => Real.log (meanInv P (fun ω => ψ ω) ν) / Real.log (1 / ν)) (𝓝[>] 0)
        (𝓝 (max (excess γ α) 0 / γ)) ∧
      ((∃ M : ℝ, ∀ ν ∈ Ioc (0 : ℝ) 1, meanInv P (fun ω => ψ ω) ν ≤ M) ↔ excess γ α < 0)

/-- Theorem C for one stream `ψ : Plane → ℝ`: there is exactly one family of laws which
is the diffusion (§1.1), and it moves as stated. -/
def TheoremCQuenched (z ν : ℝ) (ψ : Plane → ℝ) : Prop :=
  ∃ P, IsDiffusion ν ψ P ∧ (∀ P', IsDiffusion ν ψ P' → P' = P) ∧ QuenchedMotion z P

/-- **Theorem C**, with `z = 2 - γ + F₊`. The null set depends on `ν`, and not on the
starting point or on the power `p`. -/
def TheoremC : Prop :=
  ForExponents fun φ μ γ α => EveryStream φ μ γ fun Pr ψ =>
    ∀ ν : ℝ, 0 < ν → ∀ᵐ ω ∂Pr, TheoremCQuenched (2 - γ + max (excess γ α) 0) ν (ψ ω)

/-- **Theorem D**. The first clause says that the diffusion exists and is unique, for
almost every stream and all `ν` (§1.1, Proposition 12.4). The constants come before the stream, `ν`
and `t`.
In the last clause, on the averaged second moment, measurability is asserted. -/
def TheoremD : Prop :=
  ForExponents fun φ μ γ α => excess γ α < 0 →
    (EveryStream φ μ γ fun Pr ψ => ∀ᵐ ω ∂Pr, ∀ ν : ℝ, 0 < ν → ∃! P, IsDiffusion ν (ψ ω) P) ∧
    (∀ p q : ℝ, 0 < p → 0 < q → ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ =>
      ∀ (ν : ℝ) (t : ℝ≥0), 0 < ν → ν ^ ((2 - γ) / γ) ≤ t →
        ∃ A : Ω → ℝ, Measurable A ∧ (∀ ω, 1 ≤ A ω) ∧
          ∫⁻ ω, ENNReal.ofReal (A ω ^ q) ∂Pr ≤ ENNReal.ofReal C ∧
          ∀ᵐ ω ∂Pr, ∀ P, IsDiffusion ν (ψ ω) P →
            ENNReal.ofReal ((A ω)⁻¹ * (t : ℝ) ^ (1 / (2 - γ))) ≤ spread P p t ∧
            spread P p t ≤ maximal P p t ∧
            maximal P p t ≤ ENNReal.ofReal (A ω * (t : ℝ) ^ (1 / (2 - γ)))) ∧
    ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun {Ω} _ Pr ψ =>
      ∀ (ν : ℝ) (t : ℝ≥0), 0 < ν → ν ^ ((2 - γ) / γ) ≤ t →
        ∀ P : Ω → Kernel Plane Path, (∀ᵐ ω ∂Pr, IsDiffusion ν (ψ ω) (P ω)) →
          AEMeasurable (fun ω => ∫⁻ path, ‖path t‖ₑ ^ 2 ∂(P ω 0)) Pr ∧
          ENNReal.ofReal (C⁻¹ * (t : ℝ) ^ (2 / (2 - γ))) ≤
            ∫⁻ ω, ∫⁻ path, ‖path t‖ₑ ^ 2 ∂(P ω 0) ∂Pr ∧
          ∫⁻ ω, ∫⁻ path, ‖path t‖ₑ ^ 2 ∂(P ω 0) ∂Pr ≤
            ENNReal.ofReal (C * (t : ℝ) ^ (2 / (2 - γ)))

end

/-- Theorem A, Corollary 1.1 and Theorems B, C and D, in that order. -/
theorem main : TheoremA ∧ ContourDimension ∧ TheoremB ∧ TheoremC ∧ TheoremD := sorry

end PlanarASDComparator.Main
