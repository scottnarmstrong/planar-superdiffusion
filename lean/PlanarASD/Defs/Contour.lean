module

public import PlanarASD.Defs.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Contours and box dimensions, §1.2 and Corollary 1.1. -/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarASD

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

end PlanarASD
