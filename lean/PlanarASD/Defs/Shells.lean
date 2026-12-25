module

public import PlanarASD.Defs.Noise
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp

/-! The shells, the field `ψ̃`, parts of the noise, the rescaled increments (10.7), and the spaces
`𝒢_z(K)`: §4.1, §4.3, §10.4. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarASD

/-- The physical point `l u y` of the noise point `(l, u, y)`, §4.1. -/
noncomputable def physicalPoint (p : NoisePoint) : Plane := scale p • p.2.2

/-- The integrand of `ψ̃ x`, (4.2): only the shells `l > 1` are centred. -/
noncomputable def tildeKernel (γ : ℝ) (φ : Plane → ℝ) (x : Plane) (p : NoisePoint) : ℝ :=
  shellKernel γ φ x p - if 0 < p.1 then shellKernel γ φ 0 p else 0

/-- The part of a kernel in a set `S` of the noise: some shells, or the noise in some disk. -/
noncomputable def partKernel (S : Set NoisePoint) (k : Plane → NoisePoint → ℝ) (x : Plane) :
    NoisePoint → ℝ := S.indicator (k x)

/-- The noise of the shells `l = 3 ^ n` with `n ∈ J`. The shell `ψ_l` of (4.1) is the field of
the kernel `partKernel (shells {n}) (shellKernel γ φ)`. -/
def shells (J : Set ℤ) : Set NoisePoint := {p | p.1 ∈ J}

/-- `x ↦ r ^ (-γ) (f (z + r x) - f z)`, the operation in (10.7). -/
noncomputable def rebase (γ : ℝ) (z : Plane) (r : ℝ) (f : C(Plane, ℝ)) : C(Plane, ℝ) :=
  ⟨fun x => r ^ (-γ) * (f (z + r • x) - f z), by fun_prop⟩

/-- `𝒢_z(K)` of §4.3, as a closed subspace of `ℋ`: the closed span of the variables
`ψ x - ψ z`, `x ∈ K`. The point `z` need not lie in `K`. -/
noncomputable def incSpace (μ : Measure ℝ) (γ : ℝ) (φ : Plane → ℝ) (z : Plane) (K : Set Plane) :
    Submodule ℝ (NoiseSpace μ) :=
  (Submodule.span ℝ {g : NoiseSpace μ | ∃ x ∈ K, g =ᵐ[noiseMeasure μ]
    fun p => streamKernel γ φ x p - streamKernel γ φ z p}).topologicalClosure

/-- `F f` depends only on the increments `f x - f z`, `x ∈ K`. For a Borel function `F` this is
"measurable with respect to `𝒢_z(K)`" of §4.3, in terms of the values of the field; the
connection with `pathSigma (incSpace μ γ φ z K)` is the statement `IncrementEvents`. A set `E` is
the function `(· ∈ E)`. -/
def DependsOnInc {β : Sort*} (z : Plane) (K : Set Plane) (F : C(Plane, ℝ) → β) : Prop :=
  ∀ f g : C(Plane, ℝ), (∀ x ∈ K, f x - f z = g x - g z) → F f = F g

theorem DependsOnInc.mono {β : Sort*} {z : Plane} {K K' : Set Plane} {F : C(Plane, ℝ) → β}
    (h : DependsOnInc z K F) (hK : K ⊆ K') : DependsOnInc z K' F :=
  fun f g hfg => h f g fun x hx => hfg x (hK hx)

/-- The centre may be moved to any point of the set. -/
theorem DependsOnInc.recentre {β : Sort*} {z y : Plane} {K : Set Plane} {F : C(Plane, ℝ) → β}
    (h : DependsOnInc z K F) (hz : z ∈ K) : DependsOnInc y K F :=
  fun f g hfg => h f g fun x hx => by linarith [hfg x hx, hfg z hz]

theorem incSpace_mono {μ : Measure ℝ} {γ : ℝ} {φ : Plane → ℝ} {z : Plane} {K K' : Set Plane}
    (h : K ⊆ K') : incSpace μ γ φ z K ≤ incSpace μ γ φ z K' :=
  Submodule.topologicalClosure_mono
    (Submodule.span_mono fun _ ⟨x, hx, hg⟩ => ⟨x, h hx, hg⟩)

end PlanarASD
