module

public import PlanarASD.Defs.Evolution
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Process.Stopping

/-! Exit times and their Laplace transforms, the strong Markov property, transition densities, the
image of a family of laws under scaling and translation, and the stream seen from a point:
§12.1, Proposition 12.4. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

/-- The exit time `τ_U = inf {t ≥ 0: X_t ∉ U}` (§12.1), `⊤` if the path stays in `U`. If `U` is
open then `t < τ_U` is the event `stays U t`. -/
noncomputable def exitTime (U : Set Plane) (ω : Path) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : ω t ∉ U), (t : ℝ≥0∞)

/-- `𝐄^x[e^{-λ τ_U}]`, (12.6) §12.1, with `e^{-λ ∞} = 0`. The integrand lies in `[0,1]` for
`λ ≥ 0`; for open `U` it is measurable. -/
noncomputable def exitLaplace (P : Kernel Plane Path) (U : Set Plane) (lam : ℝ) (x : Plane) : ℝ :=
  open scoped Classical in
  ∫ ω, (if exitTime U ω = ⊤ then 0 else Real.exp (-lam * (exitTime U ω).toReal)) ∂(P x)

/-- The strong Markov property, at every stopping time, which may be infinite (Proposition 12.4). -/
def IsStrongMarkov (P : Kernel Plane Path) : Prop :=
  ∀ (x : Plane) (τ : Path → WithTop ℝ≥0) (hτ : IsStoppingTime pathFiltration τ) (A B : Set Path),
    MeasurableSet[hτ.measurableSpace] A → MeasurableSet B →
    P x (A ∩ {ω | τ ω < ⊤} ∩ {ω | shift ((τ ω).untopD 0) ω ∈ B}) =
      ∫⁻ ω in A ∩ {ω | τ ω < ⊤}, P (ω ((τ ω).untopD 0)) B ∂(P x)

/-- `p t x y = p_t(x, y)` is the continuous transition density of the family `P` (Proposition 12.4).
It is unique for `t > 0`. Values at `t ≤ 0` do not matter. -/
structure IsTransitionDensity (P : Kernel Plane Path) (p : ℝ → Plane → Plane → ℝ) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × Plane × Plane => p q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  nonneg : ∀ t, 0 < t → ∀ x y, 0 ≤ p t x y
  law : ∀ t : ℝ≥0, 0 < t → ∀ x, (P x).map (fun ω => ω t) =
    volume.withDensity (fun y => ENNReal.ofReal (p t x y))

/-- `q t y = p_t^U(x, y)`, the density of `X_t` on `{t < τ_U}` under `𝐏^x` (Proposition 12.4):
continuous in `U` and zero outside, and `∂_t q = ∇·((νI - ψJ)∇q)` with `q(t) ∈ H¹₀(U)`, from every
time `s > 0` on. The evolution contains `q ∈ L²_loc((0,∞); H¹₀(U))`, and `q ∈ C((0,∞); L²(U))` by
`EvolutionContinuous.Stmt`. -/
structure IsKilledDensity (ν : ℝ) (ψ : Plane → ℝ) (P : Kernel Plane Path) (U : Set Plane)
    (x : Plane) (q : ℝ → Plane → ℝ) : Prop where
  continuousOn : ContinuousOn (Function.uncurry q) (Ioi 0 ×ˢ U)
  eq_zero : ∀ t, ∀ y ∉ U, q t y = 0
  nonneg : ∀ t, 0 < t → ∀ y, 0 ≤ q t y
  law : ∀ t : ℝ≥0, 0 < t → ((P x).restrict (stays U t)).map (fun ω => ω t) =
    volume.withDensity (fun y => ENNReal.ofReal (q t y))
  evolution : ∀ s, 0 < s → IsDirichletEvolution ν (fun y => -ψ y) U (q s) (fun t => q (s + t))

/-- The family of laws that a kernel with the stream as a parameter gives for the stream `ψ`. -/
noncomputable def streamLaw (Q : Kernel (C(Plane, ℝ) × Plane) Path) (ψ : C(Plane, ℝ)) :
    Kernel Plane Path :=
  Q.comap (fun x : Plane => (ψ, x)) (by fun_prop)

/-- `Q(ψ, x) = 𝐏^{ψ,x}` for every stream of the class `𝒮`: one kernel that depends measurably on the
stream and on the starting point (Proposition 12.4). -/
structure IsStreamKernel (ν : ℝ) (Q : Kernel (C(Plane, ℝ) × Plane) Path) : Prop where
  isMarkovKernel : IsMarkovKernel Q
  isDiffusion : ∀ ψ : C(Plane, ℝ), IsSublinear ψ → IsDiffusion ν ψ (streamLaw Q ψ)

/-- The path `t ↦ R⁻¹ ω(c t)`, Proposition 12.4. -/
noncomputable def scalePath (R : ℝ) (c : ℝ≥0) (ω : Path) : Path :=
  ⟨fun t => R⁻¹ • ω (c * t), by fun_prop⟩

/-- The path `t ↦ ω(t) - a`, Proposition 12.4. -/
def translatePath (a : Plane) (ω : Path) : Path := ω - ContinuousMap.const _ a

theorem measurable_scalePath (R : ℝ) (c : ℝ≥0) : Measurable (scalePath R c) := by
  have h : Continuous (scalePath R c) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : Path × ℝ≥0 => R⁻¹ • q.1 (c * q.2)
    fun_prop
  exact h.measurable

theorem measurable_translatePath (a : Plane) : Measurable (translatePath a) := by
  have h : Continuous (translatePath a) := by
    unfold translatePath
    fun_prop
  exact h.measurable

/-- The laws of `R⁻¹ X_{c t}` under `𝐏^{R x}`, as a family in `x` (Proposition 12.4). -/
noncomputable def scaleLaw (P : Kernel Plane Path) (R : ℝ) (c : ℝ≥0) : Kernel Plane Path :=
  (P.comap (fun x : Plane => R • x) (by fun_prop)).map (scalePath R c)

/-- The laws of `X - a` under `𝐏^{a + x}`, as a family in `x` (Proposition 12.4). -/
noncomputable def translateLaw (P : Kernel Plane Path) (a : Plane) : Kernel Plane Path :=
  (P.comap (fun x : Plane => a + x) (by fun_prop)).map (translatePath a)

/-- `ψ_x = ψ(x + ·) - ψ(x)`, the stream seen from `x` (Proposition 12.4). -/
def recentre (x : Plane) (ψ : C(Plane, ℝ)) : C(Plane, ℝ) :=
  ⟨fun y => ψ (x + y) - ψ x, by fun_prop⟩

/-- `(x, ψ) ↦ ψ_x` is continuous for the locally uniform convergence, hence measurable. -/
theorem continuous_recentre : Continuous fun q : Plane × C(Plane, ℝ) => recentre q.1 q.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : (Plane × C(Plane, ℝ)) × Plane =>
    q.1.2 (q.1.1 + q.2) - q.1.2 q.1.1
  fun_prop

end PlanarASD
