module

public import PlanarASD.Defs.Annulus
public import PlanarASD.Defs.Shells
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Topology.Connected.PathConnected

/-! Notions of §§6.3–6.9: annuli, one side of a height, the norms `X_j` (§6.6), the layers of an
annulus and events that lose little if layers are removed (§6.4, Lemmas 6.6 and 6.11), the crossings
that remain in one step of the change of height (proof of Proposition 6.1), and crossings that end
at given points (Lemma 6.12). A sign `σ = ±1` is an element of `ℤˣ`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

/-- The closed annulus `{r ≤ |x - z| ≤ R}`; `K(r,R)` of §6.1 is `annulus 0 r R`. -/
def annulus (z : Plane) (r R : ℝ) : Set Plane := {x | r ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ R}

/-- The set `{σ (f - f z) > a}`. For a stream and `z = 0` this is `{σ ψ > a}`, almost surely. -/
def signAbove (z : Plane) (σ : ℤˣ) (f : Plane → ℝ) (a : ℝ) : Set Plane :=
  {x | a < ((σ : ℤ) : ℝ) * (f x - f z)}

/-- The norm of `C^β(K)`, §6: the sum of the supremum and of the Hölder seminorm. It has values in
`[0,∞]`, so that nothing is assumed about `f`; for `x = y` the quotient is `0 / 0 = 0`. -/
noncomputable def holderNorm (β : ℝ) (K : Set Plane) (f : Plane → ℝ) : ℝ≥0∞ :=
  (⨆ x ∈ K, ‖f x‖ₑ) + ⨆ x ∈ K, ⨆ y ∈ K, ‖f x - f y‖ₑ / edist x y ^ β

/-- `X_j`, §6.6, as a function of the stream: the norm of `3^{-γj} (f(3^j ·) - f(0))` in
`C^{γ/2}(K(1/3,1))`. -/
noncomputable def annulusNorm (γ : ℝ) (j : ℤ) (f : C(Plane, ℝ)) : ℝ≥0∞ :=
  holderNorm (γ / 2) (annulus 0 (1 / 3) 1) (rebase γ 0 ((3 : ℝ) ^ j) f)

/-- What is left of the annulus `{r ≤ |x - z| ≤ 3^n r}` if `p i` layers are removed at the inner end
and `q i` layers at the outer end; empty if only a circle or nothing is left (§6.4). The three
families of Lemma 6.11 are `(p,q) = (1,0)`, `(0,1)`, `(1,1)`. -/
def annulusLayers (z : Plane) (r : ℝ) (n p q i : ℕ) : Set Plane :=
  {x | 3 ^ (p * i) * r ≤ ‖x - z‖ ∧ 3 ^ (q * i) * ‖x - z‖ ≤ 3 ^ n * r ∧ (p + q) * i < n}

/-- The event `E` satisfies the hypothesis of the comparison lemma in the regions `K 0 ⊇ K 1 ⊇ …`
with the centre `z` and the constant `A`, in the form (6.8), §6.4: it depends on
the increments in `K 0`, and it is contained in an event of the region `K (i + 1)` whose
probability is at most `e^{A(1+i)} P[E]`. This is the hypothesis of `FieldComparison.Stmt`. -/
structure IsLayered {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ψ : Ω → C(Plane, ℝ)) (z : Plane)
    (K : ℕ → Set Plane) (A : ℝ) (E : Set C(Plane, ℝ)) : Prop where
  antitone : Antitone K
  eventually_empty : ∃ i, K i = ∅
  measurableSet : MeasurableSet E
  depends : DependsOnInc z (K 0) (· ∈ E)
  ratio : ∀ i : ℕ, (K i).Nonempty → ∃ E' : Set C(Plane, ℝ), MeasurableSet E' ∧
    DependsOnInc z (K (i + 1)) (· ∈ E') ∧ E ⊆ E' ∧
    P {ω | ψ ω ∈ E'} ≤ ENNReal.ofReal (Real.exp (A * (1 + i))) * P {ω | ψ ω ∈ E}

/-- The event `ℬ_j` of the proof of Proposition 6.1: `𝒜_0(1, 3^{j-g}; -b)` and
`𝒜_0(3^{j+1+g}, 3^n; -b)` occur, where the
first condition is omitted if `j ≤ g` and the second one if `n ≤ j + 1 + g`. -/
def remainingCross (g n j : ℕ) (b : ℝ) : Set C(Plane, ℝ) :=
  {f | (g < j → f ∈ crossingAt 0 1 (3 ^ (j - g)) (-b)) ∧
    (j + 1 + g < n → f ∈ crossingAt 0 (3 ^ (j + 1 + g)) (3 ^ n) (-b))}

/-- The event of Lemma 6.12 for two given end points `ζ 1`, `ζ (-1)` on the unit circle: for each
sign a
path in `{σ (f - f 0) > κ 3^{-γn}}` crosses `K(3^{-n}, 1)` and ends at `ζ σ`, where `σ (f - f 0) >
κ`; and the norm of `f - f 0` in `C^{γ/2}(K(1/3,4))` is at most `κ⁻¹`. -/
def accessTo (γ κ : ℝ) (n : ℕ) (ζ : ℤˣ → Plane) : Set C(Plane, ℝ) :=
  {f | (∀ σ, (∃ x, ‖x‖ = ((3 : ℝ) ^ n)⁻¹ ∧ JoinedIn (annulus 0 ((3 : ℝ) ^ n)⁻¹ 1 ∩
      signAbove 0 σ f (κ * ((3 : ℝ) ^ n)⁻¹ ^ γ)) x (ζ σ)) ∧ ζ σ ∈ signAbove 0 σ f κ) ∧
    holderNorm (γ / 2) (annulus 0 (1 / 3) 4) (fun x => f x - f 0) ≤ ENNReal.ofReal κ⁻¹}

end PlanarASD
