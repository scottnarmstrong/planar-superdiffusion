module

public import PlanarASD.Defs.Counting
public import PlanarASD.Defs.Crossing
public import PlanarASD.Defs.Scales
public import PlanarASD.Defs.Shells
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-! The insertion, §§10.3–10.6: the noise that is replaced, typical radii (§10.4), patterns (§10.5),
sites and ready sites (§10.6).

In §10.3 and §10.4 the letter `ψ` of the paper is the field `ψ̃` of
`tildeKernel`. "Typical" and "ready" depend on the noise and not only on the stream; here they are
properties of two functions, the stream `f` and the part `Y` that is replaced. -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

/-- `x ↦ R^(-γ) f (y + R x)`, without a centre: §10.4, Lemma 10.7, proof of Lemma 10.8. With the
centre it is `rebase`. -/
noncomputable def zoom (γ : ℝ) (y : Plane) (R : ℝ) (f : C(Plane, ℝ)) : C(Plane, ℝ) :=
  ⟨fun x => R ^ (-γ) * f (y + R • x), by fun_prop⟩

/-- `g` is smooth in a neighbourhood of `K`. -/
def SmoothNear (K : Set Plane) (g : Plane → ℝ) : Prop :=
  ∃ U : Set Plane, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) g U

/-! ## The noise that is replaced -/

/-- The noise of the shells `l ≤ λ R` at the physical points in `B_{(2-ρ₀/4)R}(y)`, §10.4. This is
the set `Ω_j` of the proof of Lemma 10.8. -/
def replacedNoise (lam ρ₀ : ℝ) (y : Plane) (R : ℝ) : Set NoisePoint :=
  {p | (3 : ℝ) ^ p.1 ≤ lam * R ∧ physicalPoint p ∈ Metric.ball y ((2 - ρ₀ / 4) * R)}

/-- One noise `W`, its field `ψ = ψ̃` (§10.3), and for all `y` and `R` the contribution `Y y R`
of the noise in `replacedNoise lam ρ₀ y R` to `ψ̃`. The field `Y_{y,R}` of §10.4 is
`zoom γ y R (Y y R ω)`. Such fields exist by `PartFieldExists`. -/
structure IsSiteModel (φ : Plane → ℝ) (μ : Measure ℝ) (γ lam ρ₀ : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (W : NoiseSpace μ → Ω → ℝ) (ψ : Ω → C(Plane, ℝ))
    (Y : Plane → ℝ → Ω → C(Plane, ℝ)) : Prop where
  isonormal : IsIsonormal W P
  stream : IsFieldOf (tildeKernel γ φ) W P ψ
  part : ∀ y R, IsFieldOf (partKernel (replacedNoise lam ρ₀ y R) (shellKernel γ φ)) W P (Y y R)

/-- `S` holds for every noise, with the fields `ψ̃` and `Y`, on every probability space. -/
def EverySiteModel (φ : Plane → ℝ) (μ : Measure ℝ) (γ lam ρ₀ : ℝ)
    (S : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω → (Ω → C(Plane, ℝ)) →
      (Plane → ℝ → Ω → C(Plane, ℝ)) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : NoiseSpace μ → Ω → ℝ) (ψ : Ω → C(Plane, ℝ)) (Y : Plane → ℝ → Ω → C(Plane, ℝ)),
    IsSiteModel φ μ γ lam ρ₀ P W ψ Y → S P ψ Y

/-- `S` holds for the field `ψ̃` of every noise, on every probability space. -/
def EveryTilde (φ : Plane → ℝ) (μ : Measure ℝ) (γ : ℝ)
    (S : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω → (Ω → C(Plane, ℝ)) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : NoiseSpace μ → Ω → ℝ) (ψ : Ω → C(Plane, ℝ)), IsIsonormal W P →
    IsFieldOf (tildeKernel γ φ) W P ψ → S P ψ

/-! ## Typical radii -/

/-- Property (i) of a typical radius, §10.4, for `e = 1`; for `e = -1` take `-f`. Every component
of `{2 ≤ |x| ≤ 4: f x > t}`, `|t| ≤ ζ`, that meets both boundary circles contains a point `z` with
`|z| = 2` and `f z > 4 ζ`. -/
def EntersDisk (ζ : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ζ → ∀ x x' : Plane, ‖x‖ = 2 → t < f x → ‖x'‖ = 4 →
    x' ∈ connectedComponentIn {z | (2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4) ∧ t < f z} x →
    ∃ z ∈ connectedComponentIn {z | (2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4) ∧ t < f z} x, ‖z‖ = 2 ∧ 4 * ζ < f z

/-- Property (iv), §10.4: `g` is smooth near the closed unit disk, and `|∇g| + |∇²g| ≤ M` there. -/
def HasSmoothBound (M : ℝ) (g : Plane → ℝ) : Prop :=
  SmoothNear (Metric.closedBall 0 1) g ∧ ∀ x ∈ Metric.closedBall (0 : Plane) 1,
    ‖iteratedFDeriv ℝ 1 g x‖ + ‖iteratedFDeriv ℝ 2 g x‖ ≤ M

/-- The numbers of Lemma 10.5 and the finite set `𝒵`, which are fixed at §10.4. Nothing is chosen
here: the statements have them as an argument, with the hypothesis `SiteData.Valid`, and
`TypicalRadius` provides them. `A₀` is the radius of a disk that contains the support of `φ`. -/
structure SiteData where
  A₀ : ℝ
  ζ : ℝ
  M₀ : ℝ
  ρ₀ : ℝ
  lam : ℝ
  M₁ : ℝ
  Z : Finset Plane

/-- The relations between the numbers, §10.4, Lemma 10.5. In `net` an arc of length at
most `ρ₀` is replaced by a path on the circle within the distance `ρ₀` of its end `z`; proof of
Proposition 10.1 uses
only this. The field `mean` is `𝔼[sup |Y_{y,R}|] ≤ ζ/8`. -/
structure SiteData.Valid (d : SiteData) (φ : Plane → ℝ) (μ : Measure ℝ) (γ : ℝ) : Prop where
  A₀_pos : 0 < d.A₀
  support : ∀ x, d.A₀ ≤ ‖x‖ → φ x = 0
  zeta : d.ζ ∈ Ioo (0 : ℝ) (1 / 10)
  one_le_M₀ : 1 ≤ d.M₀
  rho : d.ρ₀ ∈ Ioc (0 : ℝ) (1 / 4)
  holder_rho : d.M₀ * (2 * d.ρ₀) ^ (γ / 2) ≤ d.ζ
  lam_triadic : IsTriadic d.lam
  lam_le : d.lam ≤ 1 / 27
  lam_rho : d.A₀ * d.lam ≤ d.ρ₀ / 8
  one_le_M₁ : 1 ≤ d.M₁
  mean : EverySiteModel φ μ γ d.lam d.ρ₀ fun P _ Y => ∀ (y : Plane) (R : ℝ), IsTriadic R → R ≤ 1 →
    ∫⁻ ω, ⨆ x ∈ Metric.closedBall (0 : Plane) 2, ‖zoom γ y R (Y y R ω) x‖ₑ ∂P ≤
      ENNReal.ofReal (d.ζ / 8)
  net_norm : ∀ z ∈ d.Z, ‖z‖ = 2
  net : ∀ q : Plane, ‖q‖ = 2 →
    ∃ z ∈ d.Z, JoinedIn (Metric.sphere 0 2 ∩ Metric.closedBall z d.ρ₀) q z

/-- The radius is typical, §10.4, in terms of `f = f_{y,R}`, (10.7), and `Y = Y_{y,R}`. -/
structure IsTypical (d : SiteData) (γ : ℝ) (f Y : C(Plane, ℝ)) : Prop where
  entrance : EntersDisk d.ζ f ∧ EntersDisk d.ζ (-f)
  holder : ∀ x ∈ Metric.closedBall (0 : Plane) 2, ∀ x' ∈ Metric.closedBall (0 : Plane) 2,
    |f x - f x'| ≤ d.M₀ * ‖x - x'‖ ^ (γ / 2)
  small : ∀ x ∈ Metric.closedBall (0 : Plane) 2, |Y x| ≤ d.ζ / 4
  smooth : HasSmoothBound d.M₁ (f - Y)

/-- "The property holds for more than three quarters of the radii `R ∈ Θ_L`, except with a
probability of at most `L⁴/4`", proof of Lemma 10.5. The bound is for the outer measure. -/
def MostRadii {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ) (Good : ℝ → Ω → Prop) : Prop :=
  P {ω | (siteRadii L).ncard ≤ 4 * {R ∈ siteRadii L | ¬ Good R ω}.ncard} ≤
    ENNReal.ofReal (L ^ 4 / 4)

/-! ## Patterns -/

/-- `e₁ = (1, 0)`. -/
noncomputable def e₁ : Plane := EuclideanSpace.single 0 1

/-- The set `𝒫_r`, §10.5, as a set of functions on the plane; it depends only on the values in
`[-1,1]²`. -/
def patternSet (c₁ γ α r : ℝ) : Set C(Plane, ℝ) :=
  {f | ENNReal.ofReal (c₁ * r ^ (-(2 - γ - α))) ≤
    ({k : Fin 2 → ℤ | (meshSquare r k ∩ closedSquare 0 1).Nonempty ∧
      IsAccessible f (closedSquare 0 2) e₁ (-e₁) (c₁ * r ^ γ) 0 (meshSquare r k)}.encard : ℝ≥0∞)}

/-- The set `𝒫_r^κ`, §10.5. -/
def patternCore (c₁ γ α κ r : ℝ) : Set C(Plane, ℝ) :=
  {f ∈ patternSet c₁ γ α r | (∀ x ∈ Metric.closedBall e₁ κ, κ < f x) ∧
    ∀ x ∈ Metric.closedBall (-e₁) κ, f x < -κ}

/-- "`c₁` is the constant of Proposition 3.2(iv)", §10.1, §10.5: for a normal variable `H` that is
independent of the stream, `ψ - H ∈ 𝒫_r` with probability at least `c₁`, for all small `r`. That
such a number exists is `CountLower.Stmt`. -/
def IsCountConstant (φ : Plane → ℝ) (μ : Measure ℝ) (γ α c₁ : ℝ) : Prop :=
  0 < c₁ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ EveryStream φ μ γ fun {Ω} _ P ψ =>
    ∀ H : Ω → ℝ, Measurable H → P.map H = gaussianReal 0 1 → IndepFun H ψ P →
      ∀ r : ℝ, IsTriadic r → r ≤ r₀ →
        ENNReal.ofReal c₁ ≤ P {ω | ψ ω - .const _ (H ω) ∈ patternSet c₁ γ α r}

/-- Properties (i)-(iii) of `ĝ` in Lemma 10.7, with `ι = 1/27`. -/
structure HasInsertion (κ₂ M₃ c₁ γ α r : ℝ) (q q' : Plane) (g : C(Plane, ℝ)) : Prop where
  bound : ∀ x ∈ Metric.closedBall (0 : Plane) 2, |g x| ≤ M₃
  join_above : JoinedIn (Metric.closedBall 0 2 ∩ {x | κ₂ < g x}) ((1 / 27 : ℝ) • e₁) q
  join_below : JoinedIn (Metric.closedBall 0 2 ∩ {x | g x < -κ₂}) (-((1 / 27 : ℝ) • e₁)) q'
  pattern : zoom γ 0 (1 / 27) g ∈ patternSet c₁ γ α r

/-! ## Sites -/

/-- The data of Proposition 10.1: `B = closedRect lo hi`, the points `p₊ = p` and `p₋ = q`, the set
`V`, and `c = c_*`. -/
structure RareData where
  lo : Plane
  hi : Plane
  p : Plane
  q : Plane
  V : Set Plane
  c : ℝ

/-- The rectangle `B`. -/
def RareData.B (D : RareData) : Set Plane := closedRect D.lo D.hi

/-- The set `V⁺` of the points whose distance from `V` is at most `c_*`, Proposition 10.1. -/
def RareData.Vp (D : RareData) : Set Plane := Metric.cthickening D.c D.V

/-- The hypotheses of Proposition 10.1 on the data. The distance of `V` from
`∂B ∪ {p₊, p₋}` is at least `2 c_*`; the paper takes `c_*` with equality. -/
structure RareData.Valid (D : RareData) : Prop where
  lt : ∀ i, D.lo i < D.hi i
  p_mem : D.p ∈ D.B
  q_mem : D.q ∈ D.B
  subset : D.V ⊆ D.B
  isCompact : IsCompact D.V
  c_pos : 0 < D.c
  far : ∀ x ∈ D.V, ∀ z ∈ frontier D.B ∪ {D.p, D.q}, 2 * D.c ≤ dist x z

/-- The mesh squares of side `a` in `G` that are accessible at the height `b`, §10.1, §10.6; here
`w` is an argument. `N(b)` is the number of elements for `G = V⁺`. -/
def accessibleIn (D : RareData) (f : Plane → ℝ) (w a b : ℝ) (G : Set Plane) : Set (Fin 2 → ℤ) :=
  {k | meshSquare a k ⊆ G ∧ IsAccessible f D.B D.p D.q w b (meshSquare a k)}

/-- The number `m = c₁ (L^(6/5) / (27 a))^D` of §10.6. -/
noncomputable def siteCount (c₁ γ α L a : ℝ) : ℝ :=
  c₁ * (L ^ (6 / 5 : ℝ) / (27 * a)) ^ (2 - γ - α)

/-- The lattice `L₁ ℤ²`, where `L₁` is the largest triadic number with `L₁ ≤ L^(13/10)`, §10.6. -/
def siteLattice (L : ℝ) : Set Plane :=
  {y | ∃ m : Fin 2 → ℤ, ∀ i, y i = triadicFloor (L ^ (13 / 10 : ℝ)) * m i}

/-- A triple `(S, y, R)`; the mesh square `S` of side `L` is given by its index. -/
abbrev Site : Type := (Fin 2 → ℤ) × Plane × ℝ

/-- The sites, §10.6. -/
def sites (V : Set Plane) (L : ℝ) : Set Site :=
  {i | (meshSquare L i.1 ∩ V).Nonempty ∧ i.2.1 ∈ meshSquare L i.1 ∩ siteLattice L ∧
    i.2.2 ∈ siteRadii L}

/-- The square `tS` for the mesh square `S` of side `L` with index `k`, §10.3. -/
def bigSite (L t : ℝ) (k : Fin 2 → ℤ) : Set Plane := closedSquare (meshCentre L k) (t * L)

/-- `Λ` is a net `Λ_S`, §10.3, for the square of side `L` with centre `0`; `C` is the constant in
the number of points. The net of `S` is the translate `siteNet Λ L k`. The paper speaks of a path of
length at most `L^(1+γ/200)`; as in `PathNets`, only the distance from its start is used. -/
structure IsSiteNet (γ C L : ℝ) (Λ : Set Plane) : Prop where
  finite : Λ.Finite
  card_le : (Λ.ncard : ℝ) ≤ C * L ^ (-(γ / 100))
  subset : Λ ⊆ siteAnnulus 0 L
  joined : ∀ x ∈ siteAnnulus 0 L, ∃ y ∈ Λ,
    JoinedIn (siteAnnulus 0 L ∩ Metric.closedBall x (L ^ (1 + γ / 200))) x y

/-- The net `Λ_S` of the mesh square `S` with index `k`: a translate of `Λ`, §10.3. -/
def siteNet (Λ : Set Plane) (L : ℝ) (k : Fin 2 → ℤ) : Set Plane :=
  (fun x => meshCentre L k + x) '' Λ

/-- The mesh square of side `L` with index `k` is stable at the height `b`, §10.3. -/
def IsStableSquare (Λ : Set Plane) (γ L b : ℝ) (f : Plane → ℝ) (k : Fin 2 → ℤ) : Prop :=
  IsStableAt (siteNet Λ L k) (meshCentre L k) L (saddleGap γ L) b f

/-- Property (iii) of a ready site for the points `q = q₊`, `q' = q₋`, §10.6. -/
structure HasAccess (d : SiteData) (D : RareData) (γ w b : ℝ) (y : Plane) (R : ℝ) (f : Plane → ℝ)
    (q q' : Plane) : Prop where
  mem : q ∈ d.Z ∧ q' ∈ d.Z
  above : ∀ x ∈ Metric.closedBall y (2 * R) ∩ Metric.ball (y + R • q) (d.ρ₀ * R),
    d.ζ * R ^ γ < f x - b
  below : ∀ x ∈ Metric.closedBall y (2 * R) ∩ Metric.ball (y + R • q') (d.ρ₀ * R),
    f x - b < -(d.ζ * R ^ γ)
  join_above : JoinedIn ((D.B ∩ {x | b + w < f x}) \ Metric.ball y (2 * R)) (y + R • q) D.p
  join_below : JoinedIn ((D.B ∩ {x | f x < b - w}) \ Metric.ball y (2 * R)) (y + R • q') D.q

/-- The site `i = (S, y, R)` is ready at the height `b`, §10.6, for the stream `f` and the part
`Y` (not rescaled) that belongs to `(y, R)`. -/
structure IsReady (d : SiteData) (D : RareData) (Λ : Set Plane) (γ w L b : ℝ) (f Y : C(Plane, ℝ))
    (i : Site) : Prop where
  stable : IsStableSquare Λ γ L b f i.1
  typical : IsTypical d γ (rebase γ i.2.1 i.2.2 f) (zoom γ i.2.1 i.2.2 Y)
  near : |f i.2.1 - b| ≤ d.ζ / 4 * i.2.2 ^ γ
  access : ∃ q q', HasAccess d D γ w b i.2.1 i.2.2 f q q'

/-- The squares of the sites of a list are separated, §10.3, proof of Lemma 10.8. -/
def IsSeparatedList {k : ℕ} (L : ℝ) (i : Fin k → Site) : Prop :=
  Pairwise fun j l => Disjoint (bigSite L 40 (i j).1) (bigSite L 40 (i l).1)

/-- The property that defines the event `𝒪_i`, proof of Lemma 10.8: each square `2S_j` contains at
least `m`
accessible squares, and fewer than `m/2` accessible squares in `V⁺` do not meet the squares `20S_j`.
It depends only on the stream `f`. -/
def ShowsSites (D : RareData) (w a L m b : ℝ) {k : ℕ} (i : Fin k → Site) (f : Plane → ℝ) : Prop :=
  (∀ j, ENNReal.ofReal m ≤ ((accessibleIn D f w a b (bigSite L 2 (i j).1)).encard : ℝ≥0∞)) ∧
    ({k ∈ accessibleIn D f w a b D.Vp |
      ∀ j, Disjoint (meshSquare a k) (bigSite L 20 (i j).1)}.encard : ℝ≥0∞) < ENNReal.ofReal (m / 2)

/-- The function `ĝ_j = g_j + Y'_j` of the proof of Lemma 10.8, for the old stream `f`, its part `Y`
and the new
part `Y'` (both not rescaled). -/
noncomputable def newLocal (γ b : ℝ) (y : Plane) (R : ℝ) (f Y Y' : C(Plane, ℝ)) : C(Plane, ℝ) :=
  zoom γ y R (f - .const _ b) - zoom γ y R Y + zoom γ y R Y'

end PlanarASD
