module

public import PlanarASD.Defs.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.Basic
import PlanarASD.Proofs.Topology.Crossing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Angles on the unit circle, twisted radial curves and cut-offs

Two explicit disjoint curves in an annulus, and the cut-off functions along them (Lemma 6.7, proof
of Proposition 3.2, proof of Lemma 10.7). The norms in the proof of Lemma 6.7 are not treated here.
-/

public section

open Set Topology
open scoped RealInnerProductSpace

namespace PlanarASD

/-- The point of the unit circle with the angle `θ`. -/
@[expose] noncomputable def circlePoint (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [circlePoint, Fin.sum_univ_two]

/-- Every unit vector has an angle relative to a given one. -/
theorem exists_eq_circlePoint_add {u : Plane} (hu : ‖u‖ = 1) (φ : ℝ) :
    ∃ a ∈ Ico 0 (2 * Real.pi), u = circlePoint (φ + a) := by
  obtain ⟨θ, h0, h1⟩ : ∃ θ, Real.cos θ = u 0 ∧ Real.sin θ = u 1 := by
    have h : u 0 * u 0 + u 1 * u 1 = 1 := by
      rw [← inner_plane_eq, real_inner_self_eq_norm_sq, hu]; simp
    let c : ℂ := ⟨u 0, u 1⟩
    have hc : ‖c‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, h, Real.sqrt_one]
    have hc0 : c ≠ 0 := by rw [← norm_pos_iff, hc]; exact one_pos
    exact ⟨c.arg, by rw [Complex.cos_arg hc0, hc, div_one], by rw [Complex.sin_arg, hc, div_one]⟩
  refine ⟨toIcoMod Real.two_pi_pos 0 (θ - φ), by
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (θ - φ), ?_⟩
  have h2 : φ + toIcoMod Real.two_pi_pos 0 (θ - φ) =
      θ - (toIcoDiv Real.two_pi_pos 0 (θ - φ) : ℤ) * (2 * Real.pi) := by
    rw [toIcoMod, zsmul_eq_mul]; ring
  rw [h2]
  ext i; fin_cases i
  · change u 0 = Real.cos _
    rw [Real.cos_sub_int_mul_two_pi, h0]
  · change u 1 = Real.sin _
    rw [Real.sin_sub_int_mul_two_pi, h1]

/-- **Smooth cut-off** between a compact and a closed set (Lemma 6.7 and its proof, proof of
Proposition 3.2, proof of Lemma 10.7). -/
theorem exists_smooth_cutoff {K F : Set Plane} (hK : IsCompact K) (hF : IsClosed F)
    (hKF : Disjoint K F) : ∃ χ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ (∀ z ∈ K, χ z = 1) ∧ ∀ z ∈ F, χ z = 0 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  have hd : Disjoint (F ∪ (Metric.ball 0 R)ᶜ) K := disjoint_union_left.2
    ⟨hKF.symm, disjoint_left.2 fun z hz hzK => hz (hR hzK)⟩
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    (hF.union Metric.isOpen_ball.isClosed_compl) hK.isClosed hd
  refine ⟨χ, h1, ?_, fun z => h2 ⟨z, rfl⟩, fun z hz => (h4 z).1 hz, fun z hz =>
    (h3 z).1 (Or.inl hz)⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) R) fun z hz =>
    (h3 z).1 (Or.inr ?_)
  exact fun h => hz (Metric.ball_subset_closedBall h)

/-- **Two twisted radial curves do not meet** (Lemma 6.7, proof of Proposition 3.2, proof of Lemma
10.7): the curves `r ↦ r e(θ(r))` and `r ↦ r e(θ'(r))` with `0 < θ' - θ < 2π` are disjoint. -/
theorem twisted_radial_disjoint {θ θ' : ℝ → ℝ} {I : Set ℝ} (hI : ∀ s ∈ I, 0 < s)
    (h : ∀ s ∈ I, θ s < θ' s ∧ θ' s < θ s + 2 * Real.pi) :
    Disjoint ((fun s => s • circlePoint (θ s)) '' I) ((fun s => s • circlePoint (θ' s)) '' I) := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h1⟩
  have hn := congrArg norm h1
  simp only [norm_smul, norm_circlePoint, mul_one, Real.norm_eq_abs, abs_of_pos (hI s hs),
    abs_of_pos (hI s' hs')] at hn
  subst hn
  have h2 : circlePoint (θ' s') = circlePoint (θ s') := smul_right_injective Plane (hI s' hs).ne' h1
  have hc : Real.cos (θ' s') = Real.cos (θ s') := congrArg (fun z : Plane => z 0) h2
  have hs2 : Real.sin (θ' s') = Real.sin (θ s') := congrArg (fun z : Plane => z 1) h2
  have h3 : Real.cos (θ' s' - θ s') = 1 := by
    rw [Real.cos_sub, hc, hs2]; linarith [Real.sin_sq_add_cos_sq (θ s')]
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [(h s' hs).1, Real.pi_pos])
    (by linarith [(h s' hs).2])).1 h3
  linarith [(h s' hs).1]

end PlanarASD
