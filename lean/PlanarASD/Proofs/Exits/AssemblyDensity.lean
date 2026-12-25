module

public import PlanarASD.Statements.Density.Diffusion
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Exits.Density
public import PlanarASD.Statements.Exits.Ring
public import PlanarASD.Statements.Exits.Units

/-! Assemblies of Lemma 13.5, Lemma 13.6 and Proposition 13.7, from their parts. Every hypothesis is
a statement by name. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PlanarASD

theorem IsTriadic.pos {r : ℝ} (h : IsTriadic r) : 0 < r := by
  obtain ⟨n, rfl⟩ := h
  positivity

/-- **Lemma 13.5** from the two cases. -/
theorem Enclosure.proof_of (h1 : EnclosureRings.Stmt) (h2 : EnclosureCrude.Stmt) :
    Enclosure.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα
  rcases lt_or_ge 0 (excess γ α) with h | h
  · exact h1 φ μ hφ hμ γ hγ α hα h
  · exact h2 φ μ hφ hμ γ hγ α hα h

/-- Two exceptional events of probability `r^{N+1}` are less likely than `r^N` for `r ≤ 1/2`. -/
theorem measure_union_le_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}
    {r N : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) (hA : P A ≤ ENNReal.ofReal (r ^ (N + 1)))
    (hB : P B ≤ ENNReal.ofReal (r ^ (N + 1))) : P (A ∪ B) ≤ ENNReal.ofReal (r ^ N) := by
  refine (measure_union_le A B).trans ((add_le_add hA hB).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_add hr, Real.rpow_one]
  nlinarith [Real.rpow_pos_of_pos hr N]

/-- **Lemma 13.6** from the small and the large squares, with `ζ = min(ξ/10, γ/2)/2`. -/
theorem SquareTests.proof_of (h1 : TestsSmall.Stmt) (h2 : TestsLarge.Stmt) :
    SquareTests.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα hF ξ N hξ hξ1 hN
  have hm : 0 < min (ξ / 10) (γ / 2) := lt_min (by linarith) (by linarith [hγ.1])
  obtain ⟨r₁, hr₁, H1⟩ := h1 φ μ hφ hμ γ hγ α hα hF ξ (N + 1) _ hξ hξ1 (by linarith)
    (half_pos hm) (half_lt_self hm)
  obtain ⟨r₂, hr₂, H2⟩ := h2 φ μ hφ hμ γ hγ α hα hF ξ (N + 1) _ hξ hξ1 (by linarith)
    (half_pos hm) (half_lt_self hm)
  refine ⟨min (min r₁ r₂) (1 / 2), by positivity, fun Ω _ P _ ψ hψ r hr hrr ν hν => ?_⟩
  obtain ⟨A, hA, hPA, HA⟩ := H1 Ω P ψ hψ r hr
    (hrr.trans ((min_le_left _ _).trans (min_le_left _ _))) ν hν
  obtain ⟨B, hB, hPB, HB⟩ := H2 Ω P ψ hψ r hr
    (hrr.trans ((min_le_left _ _).trans (min_le_right _ _))) ν hν
  refine ⟨A ∪ B, hA.union hB,
    measure_union_le_rpow hr.pos (hrr.trans (min_le_right _ _)) hPA hPB, fun ω hω => ?_⟩
  rw [mem_union, not_or] at hω
  intro l k hl hl1 _ hk
  rcases lt_or_ge l (r ^ (1 - 2 * (min (ξ / 10) (γ / 2) / 2))) with h | h
  · exact HA ω hω.1 l k hl hl1 h hk
  · exact HB ω hω.2 l k hl hl1 h hk

/-- **Proposition 13.7** from Lemmas 13.2 and 13.6 with `ξ = δ/9`, `N = 3` and its deterministic
part. The null set of streams outside the class `𝒮` belongs to the exceptional event. -/
theorem DensityEveryTime.proof_of (hS : StreamSublinear.Stmt) (hD : DimensionGtOne.Stmt)
    (h1 : RelaxSquares.Stmt) (h2 : SquareTests.Stmt) (h3 : DensityDecay.Stmt) :
    DensityEveryTime.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα hF C₀ δ hC₀ hδ hδ1
  obtain ⟨C, r₃, hC, hr₃, H3⟩ := h3 γ hγ α hF (hD φ μ hφ hμ γ hγ α hα) C₀ δ hC₀ hδ hδ1
  obtain ⟨r₁, hr₁, H1⟩ := h1 φ μ hφ hμ γ hγ α hα (δ / 9) (2 + 1) (by linarith) (by linarith)
    (by norm_num)
  obtain ⟨r₂, hr₂, H2⟩ := h2 φ μ hφ hμ γ hγ α hα hF (δ / 9) (2 + 1) (by linarith) (by linarith)
    (by norm_num)
  refine ⟨C, min (min r₁ r₂) (min r₃ (1 / 2)), hC, by positivity,
    fun Ω _ P _ ψ hψ r hr hrr ν hν => ?_⟩
  have e1 := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A, hA, hPA, HA⟩ := H1 Ω P ψ hψ r hr e1 ν hν
  obtain ⟨B, hB, hPB, HB⟩ := H2 Ω P ψ hψ r hr e2 ν hν
  set Z := toMeasurable P {ω | ¬ IsSublinear (ψ ω)} with hZ
  have hPZ : P Z = 0 := by
    rw [hZ, measure_toMeasurable]
    exact hS φ μ hφ hμ γ hγ Ω P ψ hψ
  refine ⟨A ∪ B ∪ Z, (hA.union hB).union (measurableSet_toMeasurable _ _), ?_, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hPZ, add_zero, ← Real.rpow_two]
    exact measure_union_le_rpow hr.pos e4 hPA hPB
  · intro ω hω L hL x hx u hu t ht htt
    simp only [mem_union, not_or] at hω
    have hs : IsSublinear (ψ ω) := by
      by_contra h
      exact hω.2 (subset_toMeasurable P _ h)
    exact H3 r hr e3 ν hν (ψ ω) L x u ⟨hs, (HA ω hω.1.1).2, HB ω hω.1.2, hL, hx, hu⟩ t ht htt

end PlanarASD
