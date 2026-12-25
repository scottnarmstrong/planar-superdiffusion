module

public import PlanarASD.Defs.Counting
public import PlanarASD.Defs.Shells
public import PlanarASD.Defs.Trial

/-! Sections 8.2 and 8.3: the bounds for the explicit pair `(V,q)` of `PlanarASD.Defs.Trial`,
proof of Proposition 3.3. Everything is deterministic. In the paper the constants depend on the
mollifier `η`, which is fixed there; here `η` is any mollifier and stands before the constants. The
function `P` is `floodHeight (f - m)`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD

/-- Step `u.costP`, (8.4), proof of Proposition 3.3: `ℰ_ν(V,q) = (ν + ν⁻¹|P_r - (f - m)|²)|∇P_r|²`.
It is an identity, since `∇V = -∇P_r` and `q - f J∇V = (P_r - (f - m)) J∇V`. -/
def TrialCost.Stmt : Prop :=
  ∀ η, IsMollifier η → ∀ r : ℝ, 0 < r → ∀ ν : ℝ, 0 < ν → ∀ f ∈ ringEvent, ∀ x : Plane,
    costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x =
      (ν + ν⁻¹ * (trialHeight η r f x - (f x - ringLevel f)) ^ 2) *
        ‖∇ (trialHeight η r f) x‖ ^ 2

/-- Step `u.pointwise`, (8.5), proof of Proposition 3.3, for the points `x` of the mesh square with
index `k`. `C` depends on `η` only. Inputs: `FloodHeightCross`, `FloodHeightOsc`,
`FloodHeightValues`. -/
def TrialPointwise.Stmt : Prop :=
  ∀ η, IsMollifier η → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 27 → ∀ f ∈ ringEvent,
    ∀ (k : Fin 2 → ℤ), ∀ x ∈ meshSquare r k,
      ‖∇ (trialHeight η r f) x‖ ≤ C * r⁻¹ *
        osc (floodHeight fun y => f y - ringLevel f) (Metric.ball (meshCentre r k) (2 * r)) ∧
      (∇ (trialHeight η r f) x ≠ 0 →
        |trialHeight η r f x - (f x - ringLevel f)| ≤
          2 * osc f (Metric.ball (meshCentre r k) (2 * r)))

/-- Step `u.costQ`, (8.6), proof of Proposition 3.3, for all `ν` in the closed band. The integral of
the indicator of `I_Q(h)` over all heights is the measure of the set of these `h`, which is open;
the shift by `m` does not change it. `C` depends on `η` only. Inputs: `TrialCost`, `TrialPointwise`,
`FloodHeightOsc`, `FloodArms`. -/
def TrialMeshCost.Stmt : Prop :=
  ∀ η, IsMollifier η → ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ r : ℝ, 0 < r → r ≤ 1 / 27 →
    ∀ ν ∈ Icc (r ^ γ) ((3 * r) ^ γ), ∀ f ∈ ringEvent, ∀ k : Fin 2 → ℤ,
      ∫⁻ x in meshSquare r k, ENNReal.ofReal
        (costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x) ≤
      ENNReal.ofReal (C * r ^ (2 * γ) * roughness γ f r k ^ 3) *
        volume {h : ℝ | HasArms f r (3 / 4) k h h}

/-- The deterministic part of Proposition 3.3(ii). Let `f` be Hölder continuous on
`{1/2 ≤ |x| ≤ 3/2}`, with the exponent `β < γ` and the constant `M` (the event `ℛ_M`). Then `V` has
the same regularity, the cost density is bounded by a power of `r`, and its integral over a mesh
square of side `l` with index `j` is bounded by the count `N_r(S,h)`. Instead of the field `ℰ` the
statement has all `ν` in the closed band; `ℰ` is at most the sum of the cost densities at the two
ends. Inputs: `TrialCost`, `TrialPointwise`, `FloodHeightOsc`, `FloodHeightCross`,
`FloodHeightValues`, `FloodArms`. -/
def TrialLocal.Stmt : Prop :=
  ∀ η, IsMollifier η → ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ β ∈ Ioo 0 γ, ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧
    ∀ f ∈ ringEvent, (∀ x ∈ {x : Plane | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2},
      ∀ y ∈ {x : Plane | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2}, |f x - f y| ≤ M * ‖x - y‖ ^ β) →
    ∀ r : ℝ, IsTriadic r → r ≤ 1 / 27 →
      (∀ x y, |trialV η r f x - trialV η r f y| ≤ C * ‖x - y‖ ^ β) ∧
      ∀ ν ∈ Icc (r ^ γ) ((3 * r) ^ γ),
        (∀ x, costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x ≤ C * r ^ (4 * β - γ - 2)) ∧
        ∀ l : ℝ, IsTriadic l → r ≤ l → l ≤ 1 → ∀ j : Fin 2 → ℤ,
          ∫⁻ x in meshSquare l j, ENNReal.ofReal
            (costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x) ≤
          ENNReal.ofReal (C * r ^ (3 * β - γ) * l ^ (β / 2)) *
            (∫⁻ h : ℝ, (armCount f r (3 / 4) (meshSquare l j) h h : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ)

/-- How `V` and `q` depend on the stream, proof of Proposition 3.3: continuously on the closed set
`ℛ`, jointly with the point, together with `∇V`; and `V` and the cost density are functions of the
increments of the stream in `{1/2 ≤ |x| ≤ 3/2}` (`q` is not). The centre `z` of the increments is
any point. So the integrals of the cost over fixed sets are measurable on `ℛ`. Inputs:
`FloodHeightStable`, `FloodHeightValues`, `FloodHeightOsc`. -/
def TrialStream.Stmt : Prop :=
  ∀ η, IsMollifier η → ∀ r : ℝ, 0 < r → r ≤ 1 / 27 →
    (ContinuousOn (fun p : C(Plane, ℝ) × Plane => trialV η r p.1 p.2) (ringEvent ×ˢ univ) ∧
      ContinuousOn (fun p : C(Plane, ℝ) × Plane => ∇ (trialV η r p.1) p.2) (ringEvent ×ˢ univ) ∧
      ContinuousOn (fun p : C(Plane, ℝ) × Plane => trialQ η r p.1 p.2) (ringEvent ×ˢ univ)) ∧
    ∀ f ∈ ringEvent, ∀ (g : C(Plane, ℝ)) (z : Plane),
      (∀ x ∈ {x : Plane | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2}, f x - f z = g x - g z) →
      trialV η r f = trialV η r g ∧ ∀ ν : ℝ, 0 < ν → ∀ x : Plane,
        costDensity ν f (∇ (trialV η r f)) (trialQ η r f) x =
          costDensity ν g (∇ (trialV η r g)) (trialQ η r g) x

end PlanarASD
