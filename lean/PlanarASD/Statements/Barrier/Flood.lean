module

public import PlanarASD.Defs.Counting
public import PlanarASD.Defs.Flood
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Section 8.1: the flood of a ring and the function `P`. Everything is deterministic, for a
function `f` with (8.1), and there are no constants. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarASD

/-- `x.flood`, §8.1: the sets are what the paper says. `K_h` is a closed connected set,
contains the exterior `{|x| ≥ 5/4}` and does not meet the disk `{|x| ≤ 3/4}`; `U_h` is open and
connected, contains this disk and does not meet `K_h`; and `Γ_h ⊆ K_h`. Input:
`ExteriorConnected`. -/
def FloodSets.Stmt : Prop :=
  ∀ f : Plane → ℝ, IsLowHigh f → ∀ h ∈ Ioo (-1 : ℝ) 1,
    (IsClosed (floodSea f h) ∧ IsConnected (floodSea f h) ∧ {x | 5 / 4 ≤ ‖x‖} ⊆ floodSea f h ∧
      floodSea f h ⊆ floodable f h ∧ Disjoint (floodSea f h) {x | ‖x‖ ≤ 3 / 4}) ∧
    IsOpen (floodIsland f h) ∧ IsConnected (floodIsland f h) ∧
    {x | ‖x‖ ≤ 3 / 4} ⊆ floodIsland f h ∧ Disjoint (floodIsland f h) (floodSea f h) ∧
    floodShore f h ⊆ floodSea f h

/-- **Lemma 8.3**: the sets `U_h` increase with `h`, and `Γ_h` is a compact connected set in the
ring, of diameter at least `3/2`, on which `f = h`. Inputs: `FloodSets`, `FrontierConnected`. -/
def FloodShores.Stmt : Prop :=
  ∀ f : Plane → ℝ, IsLowHigh f →
    (∀ h h' : ℝ, -1 < h → h < h' → h' < 1 →
      floodIsland f h ⊆ floodIsland f h' ∧ floodIsland f h' ⊆ {x | ‖x‖ < 5 / 4}) ∧
    ∀ h ∈ Ioo (-1 : ℝ) 1, IsCompact (floodShore f h) ∧ IsConnected (floodShore f h) ∧
      floodShore f h ⊆ floodRing ∧ (∀ x ∈ floodShore f h, f x = h) ∧
      3 / 2 ≤ Metric.diam (floodShore f h)

/-- Step `u.Ptwo`, (8.3), proof of Lemma 8.4: `{P < h} ⊆ U_h`, and `U_h` does not meet `{P > h}`.
Input: `FloodShores`. -/
def FloodHeightSets.Stmt : Prop :=
  ∀ f : Plane → ℝ, IsLowHigh f → ∀ h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), ∀ x : Plane,
    (floodHeight f x < h → x ∈ floodIsland f h) ∧ (h < floodHeight f x → x ∉ floodIsland f h)

/-- **Lemma 8.4 (i)**: the values of `P`; on `Γ_h` both `P` and `f` are `h`. The range of `P` is in
§8.1. -/
def FloodHeightValues.Stmt : Prop :=
  ∀ f : Plane → ℝ, IsLowHigh f →
    (∀ x, floodHeight f x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) ∧
    (∀ x, ‖x‖ ≤ 3 / 4 → floodHeight f x = -(1 / 2)) ∧
    (∀ x, 5 / 4 ≤ ‖x‖ → floodHeight f x = 1 / 2) ∧
    ∀ h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), ∀ x ∈ floodShore f h, floodHeight f x = h ∧ f x = h

/-- **Lemma 8.4 (ii)**: a connected set on which `P` takes values below and above `h` meets `Γ_h`.
"`inf_G P < h < sup_G P`" is said with two points. Input: `FloodHeightSets`. -/
def FloodHeightCross.Stmt : Prop :=
  ∀ f : Plane → ℝ, IsLowHigh f → ∀ (G : Set Plane) (h : ℝ), IsPreconnected G →
    (∃ x ∈ G, floodHeight f x < h) → (∃ y ∈ G, h < floodHeight f y) →
    (G ∩ floodShore f h).Nonempty

/-- **Lemma 8.4 (iii)**: `P` is continuous, and its oscillation on a connected set `G` on which it
is not constant is at most that of `f` on the part of `G` in the ring. The paper has disks `G`; the
proof uses only that `G` is connected. `P` takes values in `[-1/2, 1/2]`, and `f` is bounded on the
ring, so both oscillations are finite. Inputs: `FloodHeightCross`, `FloodHeightValues`. -/
def FloodHeightOsc.Stmt : Prop :=
  ∀ f : Plane → ℝ, IsLowHigh f → Continuous (floodHeight f) ∧
    ∀ G : Set Plane, IsPreconnected G → (∃ x ∈ G, ∃ y ∈ G, floodHeight f x ≠ floodHeight f y) →
      osc (floodHeight f) G ≤ osc f (G ∩ floodRing)

/-- **The function `P` is continuous in the stream** (§8.2): if `|f - f'| ≤ δ` on the ring, then the
two functions `P` differ by at most `δ`. Input: `FloodHeightSets`. -/
def FloodHeightStable.Stmt : Prop :=
  ∀ f f' : Plane → ℝ, IsLowHigh f → IsLowHigh f' → ∀ δ : ℝ,
    (∀ x ∈ floodRing, |f x - f' x| ≤ δ) → ∀ x, |floodHeight f x - floodHeight f' x| ≤ δ

/-- **Lemma 8.5**: the oscillation of `P` near a mesh square is at most the measure of the heights
with arms. `HasArms f r (3/4) k h h` is the event `I_Q(h)` with `ρ = 3/4` for the mesh square with
index `k`. The integral of its indicator is the measure of the set of heights, which is open.
Inputs: `FloodHeightCross`, `FloodShores`. -/
def FloodArms.Stmt : Prop :=
  ∀ f : Plane → ℝ, Continuous f → IsLowHigh f → ∀ (r : ℝ) (k : Fin 2 → ℤ), 0 < r → r ≤ 1 / 27 →
    (∀ h : ℝ, (∃ x ∈ Metric.ball (meshCentre r k) (2 * r), floodHeight f x < h) →
      (∃ y ∈ Metric.ball (meshCentre r k) (2 * r), h < floodHeight f y) →
      HasArms f r (3 / 4) k h h) ∧
    IsOpen {h | HasArms f r (3 / 4) k h h} ∧
    ENNReal.ofReal (osc (floodHeight f) (Metric.ball (meshCentre r k) (2 * r))) ≤
      volume {h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) | HasArms f r (3 / 4) k h h}

end PlanarASD
