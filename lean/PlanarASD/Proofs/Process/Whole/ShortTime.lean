module

public import PlanarASD.Proofs.Process.Whole.SquareKernel
import PlanarASD.Proofs.Process.Whole.Deficit
import PlanarASD.Proofs.Process.Whole.SquareProps
import PlanarASD.Proofs.PDE.Resolvent.Equation

/-! # The lost mass at short times

Tool for the proof of Proposition 12.4: at a positive distance from the boundary the kernel
of a square loses at most a mass `c t²` until the time `t`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD.Whole

namespace IsSquareKernel

variable {ν l : ℝ} {ψ : Plane → ℝ} {z : Plane} {K : ℝ → Kernel Plane Plane}

/-- The lost mass is of order `t²`, uniformly at a distance from the boundary. -/
theorem deficit_le (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt) (hν : 0 < ν)
    (hψ : Continuous ψ) (h : IsSquareKernel ν ψ (openSquare z l) K) {V : Set Plane} {L : ℝ}
    (hL : 0 < L) (hV : ∀ x ∈ V, openSquare x (2 * L) ⊆ openSquare z l) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ V, ∀ t, 0 < t → 1 - (K t x univ).toReal ≤ c * t ^ 2 := by
  obtain ⟨C, hC, hdef⟩ := centre_deficit H hE (j := 2) (by norm_num)
  obtain ⟨A, hA⟩ := (isCompact_closedBall z |l|).exists_bound_of_continuousOn hψ.continuousOn
  have hA0 : 0 ≤ |A| := abs_nonneg A
  refine ⟨C * (1 + 2 * |A| / ν) * ((ν + 2 * |A|) ^ 2 / (ν * L ^ 2)) ^ 2, by positivity,
    fun x hx t ht => ?_⟩
  obtain ⟨K', hK'⟩ := exists_squareKernel H hν hψ (show 0 < 2 * L by positivity) x
  have hb : ∀ y ∈ openSquare x (2 * L), |ψ y| ≤ |A| := fun y hy =>
    (hA y (Resolvent.openSquare_subset_closedBall z l (hV x hx hy))).trans (le_abs_self A)
  have h1 := hdef ν (2 * |A|) L t ψ x K' hν hL ht hψ (fun y hy y' hy' => by
    refine (abs_sub _ _).trans ?_
    linarith [hb y hy, hb y' hy']) hK'
  have := h.isFiniteMeasure t x
  have h2 := ENNReal.toReal_mono (measure_ne_top (K t x) univ)
    (hK'.mono H hν hψ h (hV x hx) ht x univ)
  calc 1 - (K t x univ).toReal ≤ 1 - (K' t x univ).toReal := by linarith
    _ ≤ _ := h1
    _ = _ := by ring

/-- A point of an open square has a square around it. -/
theorem exists_square_around {x : Plane} (hx : x ∈ openSquare z l) :
    ∃ L : ℝ, 0 < L ∧ openSquare x (2 * L) ⊆ openSquare z l := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (Resolvent.isOpen_openSquare z l) x hx
  refine ⟨r / 4, by positivity, (Resolvent.openSquare_subset_closedBall _ _).trans
    ((Metric.closedBall_subset_ball ?_).trans hsub)⟩
  rw [abs_of_pos (by positivity)]
  linarith

/-- The mass tends to one as `t → 0`. -/
theorem tendsto_mass (H : SquareFacts) (hE : ExitDecayAtCentre.Stmt) (hν : 0 < ν)
    (hψ : Continuous ψ) (h : IsSquareKernel ν ψ (openSquare z l) K) {x : Plane}
    (hx : x ∈ openSquare z l) : Tendsto (fun t => K t x univ) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨L, hL, hsub⟩ := exists_square_around hx
  obtain ⟨c, hc, hle⟩ := h.deficit_le H hE hν hψ (V := {x}) hL (by simpa using hsub)
  have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (1 - c * t ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Continuous fun t : ℝ => ENNReal.ofReal (1 - c * t ^ 2) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun t => h.le_one t x)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := h.isFiniteMeasure t x
  rw [← ENNReal.ofReal_toReal (measure_ne_top (K t x) univ)]
  exact ENNReal.ofReal_le_ofReal (by linarith [hle x rfl t ht])

end IsSquareKernel

end PlanarASD.Whole
