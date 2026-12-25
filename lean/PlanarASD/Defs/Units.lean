module

public import PlanarASD.Defs.Cost
public import PlanarASD.Defs.LocalConstants
public import PlanarASD.Defs.Scales
public import PlanarASD.Defs.Shells

/-! The units of §13.1, and the conclusions of Lemmas 13.2 and 13.6 as properties of one stream. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD

/-- `σ = γ - F₊`, §13.1, so that `walkExponent γ α = 2 - σ`. -/
def timeGap (γ α : ℝ) : ℝ := γ - max (excess γ α) 0

/-- `H = r^{-F₊}`, (13.2). -/
noncomputable def unitTime (γ α r : ℝ) : ℝ := r ^ (-max (excess γ α) 0)

/-- `T_l = l² min(r^{-γ}, H l^{-σ})`, (13.2), §13.1. -/
noncomputable def relaxTime (γ α r l : ℝ) : ℝ :=
  l ^ 2 * min (r ^ (-γ)) (unitTime γ α r * l ^ (-timeGap γ α))

/-- The triadic length `r_*` with `r_*^γ ≤ ν < (3 r_*)^γ`, §13.1. -/
noncomputable def physicalScale (γ ν : ℝ) : ℝ := triadicFloor (ν ^ (1 / γ))

/-- `r_n = 3^{-n} r_*`, §13.1. -/
noncomputable def unitScale (γ ν : ℝ) (n : ℕ) : ℝ := ((3 : ℝ) ^ n)⁻¹ * physicalScale γ ν

/-- `ν_n = 3^{-γn} ν`, §13.1. The stream `ψ^{(n)}` is `rebase γ 0 (3^n) ψ`, because `ψ(0) = 0`. -/
noncomputable def unitVisc (γ ν : ℝ) (n : ℕ) : ℝ := ν * ((3 : ℝ) ^ n) ^ (-γ)

/-- The laws of `R⁻¹ (X_{R^{2-γ} t} - z)` under `𝐏^{z + R x}`, as a family in `x`: the particle in
the stream `rebase γ z R ψ` with the diffusivity `ν R^{-γ}` (§13.1). For `R = 3^n` and `z = 0`
these are the units of scale `n`. -/
noncomputable def rebaseLaw (γ : ℝ) (z : Plane) (R : ℝ) (P : Kernel Plane Path) :
    Kernel Plane Path :=
  scaleLaw (translateLaw P z) R (R ^ (2 - γ)).toNNReal

/-- The conclusion of Lemma 13.2, (13.7), for one stream `f`: on every mesh square of
side `l ≤ 1` in `[-r^{-2}, r^{-2}]²` the fluctuations of a solution of `𝓛_ν w = -g` are bounded. -/
def RelaxesAt (γ α ξ r ν : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ (l : ℝ) (k : Fin 2 → ℤ), IsTriadic l → l ≤ 1 →
    meshSquare l k ⊆ closedSquare 0 (2 * (r ^ 2)⁻¹) →
    ∀ (g w : Plane → ℝ) (p : Plane → Plane),
      MemLp g 2 (volume.restrict (openSquare (meshCentre l k) l)) →
      IsWeakSolution (openSquare (meshCentre l k) l) ν f g w p →
      ∫ x in openSquare (meshCentre l k) l,
          (w x - ⨍ y in openSquare (meshCentre l k) l, w y) ^ 2 ≤
        r ^ (-ξ) * (relaxTime γ α r l * (ν * ∫ x in openSquare (meshCentre l k) l, ‖p x‖ ^ 2) +
          relaxTime γ α r l ^ 2 * ∫ x in openSquare (meshCentre l k) l, g x ^ 2)

/-- The conclusion of Lemma 13.6, for one stream `f` and the mesh squares whose side `l`
lies in `I`: in every such square of `[-r^{-2}, r^{-2}]²` there is a test pair `(V,q)`, smooth and
bounded with compact support in the interior, `∇·q = 0`, with (13.22). -/
def TestsAt (γ α ξ r ν : ℝ) (I : Set ℝ) (f : Plane → ℝ) : Prop :=
  ∀ (l : ℝ) (k : Fin 2 → ℤ), IsTriadic l → l ≤ 1 → l ∈ I →
    meshSquare l k ⊆ closedSquare 0 (2 * (r ^ 2)⁻¹) →
    ∃ (V : Plane → ℝ) (q : Plane → Plane), IsTest (openSquare (meshCentre l k) l) V ∧
      Measurable q ∧ (∃ C, ∀ x, ‖q x‖ ≤ C) ∧ tsupport q ⊆ openSquare (meshCentre l k) l ∧
      (∀ φ, IsTest univ φ → ∫ x, ⟪q x, ∇ φ x⟫ = 0) ∧ (∀ x, V x ∈ Icc (0 : ℝ) 1) ∧
      r ^ ξ * l ^ 2 ≤ ∫ x in openSquare (meshCentre l k) l, V x ∧
      ∫ x in openSquare (meshCentre l k) l, costDensity ν f (∇ V) q x ≤
        r ^ (-ξ) * (l ^ 2 / relaxTime γ α r l)

/-- The square `Λ = (-r^{-2}, r^{-2})²` of Proposition 13.7. -/
def bigSquare (r : ℝ) : Set Plane := openSquare 0 (2 * (r ^ 2)⁻¹)

/-- `A_h u(s) = h⁻¹ ∫_s^{s+h} u`, proof of Proposition 13.7. -/
noncomputable def timeMean (h : ℝ) (u : ℝ → Plane → ℝ) (s : ℝ) (y : Plane) : ℝ :=
  h⁻¹ * ∫ τ in Ioc s (s + h), u τ y

end PlanarASD
