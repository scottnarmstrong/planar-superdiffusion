module

public import PlanarASD.Statements.Crossings.Power
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.AssemblyPower
import PlanarASD.Proofs.Crossings.Power.Decay
import PlanarASD.Proofs.Crossings.Power.HeightLoss
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import PlanarASD.Proofs.Gauss.Kernels.GammaLimit

/-! # The crossing probabilities are continuous in `γ`

Proof of `CrossContinuous.Stmt`, proof of Proposition 6.1. All streams are taken for one
noise. If two streams differ by at most `δ` on the disk of radius `3 ^ n`, then a crossing at the
height `2 δ` for one of them is a crossing at the height `0` for the other one. The bound
`p_n(-h) - p_n(h) ≤ C_n h` of `HeightLoss` for the limit takes the place of `T ≠ 0`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD

namespace Power

/-- A crossing for `f` at the height `h + 2 δ` is a crossing at the height `h` for functions that
are close to `f`. -/
theorem crossingAt_of_close {n : ℕ} {f f' : C(Plane, ℝ)} {δ h : ℝ}
    (hff : ∀ x ∈ Metric.closedBall (0 : Plane) (3 ^ n), |f x - f' x| ≤ δ)
    (hf : f ∈ crossingAt 0 1 (3 ^ n) (h + 2 * δ)) : f' ∈ crossingAt 0 1 (3 ^ n) h := by
  have h0 := abs_le.1 (hff 0 (by simp))
  obtain ⟨⟨c, c0, c1, hc⟩, c', c0', c1', hc'⟩ := hf
  refine ⟨⟨c, c0, c1, fun t => ⟨(hc t).1, (hc t).2.1, ?_⟩⟩,
    c', c0', c1', fun t => ⟨(hc' t).1, (hc' t).2.1, ?_⟩⟩
  · have h1 := abs_le.1 (hff (0 + c t) (by simpa using (hc t).2.1))
    have h2 : h + 2 * δ < f (0 + c t) - f 0 := (hc t).2.2
    change h < f' (0 + c t) - f' 0
    linarith [h1.1, h1.2, h0.1, h0.2]
  · have h1 := abs_le.1 (hff (0 + c' t) (by simpa using (hc' t).2.1))
    have h2 : f (0 + c' t) - f 0 < -(h + 2 * δ) := (hc' t).2.2
    change f' (0 + c' t) - f' 0 < -h
    linarith [h1.1, h1.2, h0.1, h0.2]

/-- The probabilities of a crossing for two streams that are close with a large probability. -/
theorem crossProb_le_of_close {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ ψ' : Ω → C(Plane, ℝ)} {n : ℕ} (hn : 1 ≤ n) (δ h : ℝ) :
    crossProb P ψ n (h + 2 * δ) ≤ crossProb P ψ' n h +
      P.real {ω | ∃ x ∈ Metric.closedBall (0 : Plane) (3 ^ n), δ < |ψ ω x - ψ' ω x|} := by
  rw [crossProb, crossProb, ite_eq_right (by lia), ite_eq_right (by lia)]
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  by_cases h1 : ∃ x ∈ Metric.closedBall (0 : Plane) (3 ^ n), δ < |ψ ω x - ψ' ω x|
  · exact Or.inr h1
  · push Not at h1
    exact Or.inl (crossingAt_of_close h1 hω)

end Power

open Power

/-- **`p_n(γ)` is continuous in `γ`**, proof of Proposition 6.1. -/
theorem CrossContinuous.proof : CrossContinuous.Stmt := by
  intro φ μ _ hφ hμ n hn
  have := noiseSpace_secondCountable μ
  obtain ⟨Ω, _, P, W, _, hW⟩ := IsonormalExists.proof (NoiseSpace μ)
  have hex : ∀ γ : ℝ, ∃ ψ : Ω → C(Plane, ℝ), γ ∈ Ioo (0 : ℝ) 1 →
      IsFieldOf (streamKernel γ φ) W P ψ := fun γ => by
    by_cases hγ : γ ∈ Ioo (0 : ℝ) 1
    · obtain ⟨ψ, hψ⟩ := (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ univ .univ).1
      refine ⟨ψ, fun _ => ?_⟩
      have e : partKernel univ (streamKernel γ φ) = streamKernel γ φ := by
        funext x
        simp [partKernel]
      rwa [e] at hψ
    · exact ⟨fun _ => 0, fun h => absurd h hγ⟩
  choose ψ hψ using hex
  have hst : ∀ γ ∈ Ioo (0 : ℝ) 1, IsStream φ μ γ P (ψ γ) := fun γ hγ => ⟨W, hW, hψ γ hγ⟩
  refine ⟨fun γ => crossProb P (ψ γ) n 0, ?_, fun γ hγ Ω' _ P' _ ψ' hψ' =>
    crossProb_congr StreamExists.proof hφ hμ hγ hψ' (hst γ hγ) n 0⟩
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro γ γ₀ hlim
  have hlim' : Tendsto (fun k => (γ k : ℝ)) atTop (𝓝 γ₀) :=
    (continuous_subtype_val.tendsto _).comp hlim
  obtain ⟨C, hC, hloss⟩ := HeightLoss.proof φ μ hφ hμ γ₀ γ₀ γ₀.2.1 γ₀.2.2
  set S : ℝ := ∑ j ∈ Finset.range n, (3 : ℝ) ^ (-((γ₀ : ℝ) * j)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have hloss' : ∀ h : ℝ, 0 ≤ h →
      crossProb P (ψ γ₀) n (-h) - crossProb P (ψ γ₀) n h ≤ C * h * S := fun h hh => by
    refine (hloss γ₀ ⟨le_rfl, le_rfl⟩ Ω P _ (hst _ γ₀.2) 1 n le_rfl hn h hh).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
    exact mul_le_of_le_one_right (by positivity) measureReal_le_one
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (4 * (C * S + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : C * (2 * δ) * S ≤ ε / 2 := by
    have h1 : 0 < C * S + 1 := by positivity
    calc C * (2 * δ) * S = ε / 2 * (C * S / (C * S + 1)) := by rw [hδ]; field_simp; ring
      _ ≤ ε / 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one h1).2 (by linarith)) (by positivity)
      _ = _ := mul_one _
  have hprob := StreamGammaLimit.proof φ μ hφ hμ Ω P W hW (fun k => γ k) γ₀ (fun k => (γ k).2)
    γ₀.2 hlim' (fun k => ψ (γ k)) (ψ γ₀) (fun k => hψ _ (γ k).2) (hψ _ γ₀.2) (3 ^ n) δ hδ0
  have hev := hprob.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun k hk => ?_⟩
  have h1 : P.real {ω | ∃ x ∈ Metric.closedBall (0 : Plane) (3 ^ n),
      δ < |ψ (γ k) ω x - ψ γ₀ ω x|} < ε / 2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 (hN k hk)
  have h1' : P.real {ω | ∃ x ∈ Metric.closedBall (0 : Plane) (3 ^ n),
      δ < |ψ γ₀ ω x - ψ (γ k) ω x|} < ε / 2 := by
    simpa only [abs_sub_comm] using h1
  have h2 := crossProb_le_of_close (P := P) (ψ := ψ (γ k)) (ψ' := ψ γ₀) hn δ (-(2 * δ))
  have h3 := crossProb_le_of_close (P := P) (ψ := ψ γ₀) (ψ' := ψ (γ k)) hn δ 0
  rw [neg_add_cancel] at h2
  rw [zero_add] at h3
  have h4 := hloss' (2 * δ) (by positivity)
  have h5 := crossProb_anti CrossingEvents.proof P (ψ γ₀) (le_refl n)
    (show (0 : ℝ) ≤ 2 * δ by positivity)
  have h6 := crossProb_anti CrossingEvents.proof P (ψ γ₀) (le_refl n)
    (show -(2 * δ) ≤ (0 : ℝ) by linarith)
  change dist (crossProb P (ψ (γ k)) n 0) (crossProb P (ψ γ₀) n 0) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end PlanarASD
