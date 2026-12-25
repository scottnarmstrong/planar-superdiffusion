module

public import PlanarASD.Statements.Main
public import PlanarASD.Statements.Section3.Motion
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Proofs.Main.StartingPoints

/-! The deduction of Theorem C, §3.4, from Proposition 3.7 (ii), (iii), (3.14),
Proposition 12.4 and `α < 1 - γ`. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- The occupation times at `T = 2^k`, §3.4, by Markov's inequality and Borel-Cantelli. -/
theorem ae_occupation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β r η C : ℝ} (hη : 0 < η)
    {G : ℕ → Ω → ℝ≥0∞} (hG : ∀ k, Measurable (G k))
    (h : ∀ k, ∫⁻ ω, G k ω ∂P ≤
      ENNReal.ofReal (C * (((2 : ℝ) ^ k) ^ r) ^ 2 * ((2 : ℝ) ^ k) ^ (1 - 2 * β + η))) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, G k ω ≤
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (2 * r + 1 - 2 * β + 2 * η)) := by
  have hc := (summable_two_pow_rpow hη).mul_left C
  have key : ∀ k, P {ω | ENNReal.ofReal (((2 : ℝ) ^ k) ^ (2 * r + 1 - 2 * β + 2 * η)) ≤ G k ω} ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ k) ^ (-η)) := by
    intro k
    have hT : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    set T : ℝ := (2 : ℝ) ^ k
    have ha : 0 < T ^ (2 * r + 1 - 2 * β + 2 * η) := by positivity
    refine (meas_ge_le_lintegral_div (hG k).aemeasurable (by simpa using ha)
      ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right (h k) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos ha]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [div_eq_iff ha.ne', ← Real.rpow_natCast, ← Real.rpow_mul hT.le, mul_assoc, mul_assoc,
      ← Real.rpow_add hT, ← Real.rpow_add hT]
    congr 2
    push_cast
    ring
  filter_upwards [ae_eventually_notMem_of_le hc (Eventually.of_forall key)] with ω hω
  filter_upwards [hω] with k hk
  exact (not_le.1 hk).le

theorem walkExponent_mem {γ α : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hα : α < 1 - γ) :
    walkExponent γ α ∈ Ioo (0 : ℝ) 2 := by
  have h := le_max_right (excess γ α) 0
  refine ⟨by rw [walkExponent]; linarith [hγ.2], ?_⟩
  rw [walkExponent]
  rcases max_cases (excess γ α) 0 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
  · rw [excess]; linarith [hγ.2]
  · linarith [hγ.1]

/-- (1.14) for the starting point `0`, §3.4. -/
theorem ae_origin (hE : MotionExit.Stmt) (hO : MotionOccupation.Stmt) (hD : DimensionGtOne.Stmt) :
    ForExponents fun φ μ γ α => EveryStream φ μ γ fun Pr ψ => ∀ ν : ℝ, 0 < ν → ∀ᵐ ω ∂Pr,
      ∀ L, IsDiffusion ν (ψ ω) L → ∀ᵐ X ∂L 0, X ∈ goodPaths (1 / walkExponent γ α) := by
  intro φ μ _ hφ hμ γ hγ α hα Ω _ Pr _ ψ hψ ν hν
  obtain ⟨hz0, hz2⟩ := walkExponent_mem hγ (hD φ μ hφ hμ γ hγ α hα)
  have hE := hE φ μ hφ hμ γ hγ α hα Ω Pr ψ hψ ν
  have hO := hO φ μ hφ hμ γ hγ α hα ν
  have e2 : 2 / walkExponent γ α = 2 * (1 / walkExponent γ α) := by ring
  rw [e2] at hO
  have hβ : 1 / 2 < 1 / walkExponent γ α := one_div_lt_one_div_of_lt hz0 hz2
  have hβz : 1 / (1 / walkExponent γ α) = walkExponent γ α := one_div_one_div _
  generalize 1 / walkExponent γ α = β at *
  have hβ0 : 0 < β := by linarith
  have hδ := pathStep_pos hβ0
  have hδβ : ∀ n, pathStep β n < β := fun n => by
    have : pathStep β n ≤ β / 2 := min_le_right _ _
    linarith
  have hη : ∀ n, 0 < returnGap β (pathStep β n) := fun n => by
    rw [returnGap, hβz]
    have := mul_pos (sub_pos.2 hz2) (hδ n)
    positivity
  have hηδ : ∀ n, 2 * returnGap β (pathStep β n) ≤ pathStep β n := fun n => by
    rw [returnGap, hβz]
    nlinarith [mul_pos hz0 (hδ n), hδ n]
  have occ : ∀ n, ∀ᵐ ω ∂Pr, ∀ L, IsDiffusion ν (ψ ω) L → ∀ᶠ k : ℕ in atTop,
      ∫⁻ s in Icc ((2 : ℝ) ^ k) (4 * 2 ^ k), L 0 {x | ‖x s.toNNReal‖ ≤
        ((2 : ℝ) ^ k) ^ (β - pathStep β n + 2 * returnGap β (pathStep β n))} ≤
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (2 * (β - pathStep β n + 2 * returnGap β (pathStep β n)) +
        1 - 2 * β + 2 * returnGap β (pathStep β n))) := by
    intro n
    obtain ⟨C, -, hC⟩ := hO _ hν (hη n)
    have h1 : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ k := fun k => one_le_pow₀ one_le_two
    choose G hGm hG hGi using fun k : ℕ => hC Ω Pr ψ hψ ((2 : ℝ) ^ k)
      (((2 : ℝ) ^ k) ^ (β - pathStep β n + 2 * returnGap β (pathStep β n))) (h1 k)
      (Real.one_le_rpow (h1 k) (by linarith [hδβ n, hη n]))
      (Real.rpow_le_rpow_of_exponent_le (h1 k) (by linarith [hηδ n]))
    filter_upwards [ae_occupation (hη n) hGm hGi, ae_all_iff.2 hG] with ω h2 h3 L hL
    filter_upwards [h2] with k hk
    exact (h3 k L hL).trans hk
  filter_upwards [ae_all_iff.2 occ, ae_all_iff.2 fun n => hE _ hν (hδ n),
    ae_all_iff.2 fun n => hE _ hν (hη n)] with ω h1 h2 h3 L hL
  have := hL.isMarkovKernel
  have a1 : ∀ n, ∀ᵐ X ∂L 0, ∀ᶠ t : ℝ≥0 in atTop, ‖X t‖ ≤ (t : ℝ) ^ (β + 2 * pathStep β n) := by
    intro n
    refine ae_ahead hβ0 (hδ n) ?_
    filter_upwards [(h2 n L hL).1] with t ht
    exact ht 0 (by simpa using Real.rpow_nonneg t.2 β)
  have a2 : ∀ n, ∀ᵐ X ∂L 0, ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ) ^ (β - 2 * pathStep β n) ≤ ‖X t‖ :=
    fun n => ae_back (hδ n) (hδβ n) (hη n)
      (return_prob_le hL.markov hβ (hδ n) (hδβ n) (h3 n L hL).1 (h1 n L hL))
  filter_upwards [ae_all_iff.2 a1, ae_all_iff.2 a2] with X hX1 hX2 using mem_goodPaths hX1 hX2

/-- **Theorem C**, §3.4. -/
theorem TheoremC.proof_of (hE : MotionExit.Stmt) (hS : MotionSpread.Stmt)
    (hO : MotionOccupation.Stmt) (hD : DimensionGtOne.Stmt) (hsub : StreamSublinear.Stmt)
    (hinv : StreamInvariance.Stmt) (hex : DiffusionExistsUnique.Stmt) (hU : DiffusionUnique.Stmt)
    (hQ : StreamKernelExists.Stmt) (hden : DiffusionDensity.Stmt)
    (hT : DiffusionScaling.Stmt) : TheoremC.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα Ω _ Pr _ ψ hψ ν hν
  obtain ⟨hz0, -⟩ := walkExponent_mem hγ (hD φ μ hφ hμ γ hγ α hα)
  have hm : Measurable ψ := by
    obtain ⟨W, -, h⟩ := hψ
    exact h.measurable
  have hs := hsub φ μ hφ hμ γ hγ Ω Pr ψ hψ
  have hrec : ∀ x, Pr.map (fun ω => recentre x (ψ ω)) = Pr.map ψ := fun x => by
    simpa only [zpow_zero, rebase_one] using (hinv φ μ hφ hμ γ hγ Ω Pr ψ hψ).1 x 0
  have hpath := ae_all_starts hU hQ hden hT hm hs hrec hν (one_div_pos.2 hz0)
    (ae_origin hE hO hD φ μ hφ hμ γ hγ α hα Ω Pr ψ hψ ν hν)
  have hstep : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hE := ae_all_iff.2 fun n : ℕ => hE φ μ hφ hμ γ hγ α hα Ω Pr ψ hψ ν _ hν (hstep n)
  have hS := ae_all_iff.2 fun n : ℕ => by
    obtain ⟨κ, hκ, h⟩ := hS φ μ hφ hμ γ hγ α hα ν _ hν (hstep n)
    exact (h Ω Pr ψ hψ).mono fun ω h => (⟨κ, hκ, h⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ L, IsDiffusion ν (ψ ω) L →
      ∀ᶠ t : ℝ≥0 in atTop, ∀ y : Plane,
        L 0 {x | ‖x t - y‖ ≤ (t : ℝ) ^ (1 / walkExponent γ α - 1 / ((n : ℝ) + 1))} ≤
          ENNReal.ofReal ((t : ℝ) ^ (-κ)))
  filter_upwards [hs, hpath, hE, hS] with ω hω h1 h2 h3
  obtain ⟨L, hL, -, huniq⟩ := hex ν (ψ ω) hν hω
  have := hL.isMarkovKernel
  refine ⟨L, hL, huniq, h1 L hL, fun p hp => quenched_moments (fun ε hε q hq => ?_)
    (fun ε hε => ?_) hp⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [(h2 n L hL).2 q hq, eventually_ge_atTop 1] with t ht ht1
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht1)
      (add_le_add_right hn.le (1 / walkExponent γ α))
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨κ, hκ, h⟩ := h3 n
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [h L hL, eventually_ge_atTop 1] with t ht ht1 y
    refine (measure_mono fun X hX => ?_).trans (ht y)
    exact le_trans hX (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht1)
      (sub_le_sub_left hn.le (1 / walkExponent γ α)))

end PlanarASD
