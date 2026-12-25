module

public import PlanarASD.Statements.Background.Process.DensityAndExit
public import PlanarASD.Statements.Background.Process.Estimates
public import PlanarASD.Statements.Density.FixedExit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The assembly of Lemma 12.3, from the
decay of the exit function at the centre of a square, the equation of the exit function and
(12.7). Both parts use squares centred at the starting point. -/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PlanarASD

private theorem norm_sub_le_of_mem {x y : Plane} {L : ℝ} (hL : 0 < L)
    (hy : y ∈ openSquare x (2 * L)) : ‖y - x‖ ≤ 2 * L := by
  have h0 := hy 0
  have h1 := hy 1
  rw [show 2 * L / 2 = L by ring, abs_lt] at h0 h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  nlinarith

/-- One square: if the right side of the decay estimate is at most `(η / e)²`, then the particle
leaves the square before the time `t` with probability at most `η`. -/
private theorem exit_le (hL : ExitLaplace.Stmt) (hC : ExitChebyshev.Stmt) {k : ℕ} {K : ℝ}
    (hK : ∀ (ν ω lam L : ℝ) (ψ u : Plane → ℝ) (z : Plane), 0 < ν → 0 < lam → 0 < L →
      Continuous ψ →
      (∀ y ∈ openSquare z (2 * L), ∀ y' ∈ openSquare z (2 * L), |ψ y - ψ y'| ≤ ω) →
      ContinuousOn u (openSquare z (2 * L)) →
      IsDirichletSolution ν ψ (openSquare z (2 * L)) lam (fun _ => 1) u →
      (1 - lam * u z) ^ 2 ≤ K * (1 + ω / ν) ^ 2 * ((ν + ω) ^ 2 / (ν * lam * L ^ 2)) ^ k)
    {ν D L η : ℝ} {t : ℝ≥0} {ψ : Plane → ℝ} {P : Kernel Plane Path} {x : Plane} (hν : 0 < ν)
    (hψ : Continuous ψ) (hP : IsDiffusion ν ψ P) (hL0 : 0 < L) (ht : 0 < t) (hη : 0 < η)
    (hD : ∀ y ∈ openSquare x (2 * L), |ψ y| ≤ D)
    (hb : K * (1 + 2 * D / ν) ^ 2 * ((ν + 2 * D) ^ 2 / (ν * (t : ℝ)⁻¹ * L ^ 2)) ^ k ≤
      (η / Real.exp 1) ^ 2) :
    P x {ω | ∃ s ≤ t, ω s ∉ openSquare x (2 * L)} ≤ ENNReal.ofReal η := by
  have hopen : IsOpen (openSquare x (2 * L)) := by
    have h : openSquare x (2 * L) = ⋂ i : Fin 2, {y : Plane | |y i - x i| < 2 * L / 2} := by
      ext y
      simp [openSquare]
    rw [h]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have ht' : (0 : ℝ) < (t : ℝ)⁻¹ := by positivity
  obtain ⟨hc, hs⟩ := hP.generator x (2 * L) (by positivity) (t : ℝ)⁻¹ ht' (fun _ => 1)
    measurable_const ⟨1, fun _ => by simp⟩
  have h1 := hK ν (2 * D) (t : ℝ)⁻¹ L ψ _ x hν ht' hL0 hψ (fun y hy y' hy' => by
    have h := hD y hy
    have h' := hD y' hy'
    rw [abs_le] at h h' ⊢
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]) hc hs
  obtain ⟨-, h01, hid, -⟩ := hL ν (2 * L) (t : ℝ)⁻¹ ψ P x hν hψ hP (by positivity) ht'
  rw [← hid x] at h1
  have h2 : exitLaplace P (openSquare x (2 * L)) (t : ℝ)⁻¹ x ≤ η / Real.exp 1 :=
    le_of_sq_le_sq (h1.trans hb) (by positivity)
  have h3 : {ω : Path | ∃ s ≤ t, ω s ∉ openSquare x (2 * L)} ⊆
      {ω | exitTime (openSquare x (2 * L)) ω ≤ t} := by
    rintro ω ⟨s, hs, hω⟩
    have h4 : exitTime (openSquare x (2 * L)) ω ≤ s := by
      unfold exitTime
      exact iInf₂_le (f := fun (t : ℝ≥0) (_ : ω t ∉ openSquare x (2 * L)) => (t : ℝ≥0∞)) s hω
    exact h4.trans (ENNReal.coe_le_coe.2 hs)
  refine (measure_mono h3).trans ((hC P hP.isMarkovKernel _ hopen t ht x).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp 1 * _ ≤ Real.exp 1 * (η / Real.exp 1) := by gcongr
    _ = η := by field_simp

/-- The choice of `k` and of a large square, proof of Lemma 12.3. -/
private theorem exists_large {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) : ∃ k : ℕ, 1 ≤ k ∧
    ∀ ν c a K ε : ℝ, 0 < ν → 0 ≤ c → 0 < a → 0 < K → 0 < ε → ∃ L : ℝ, 1 ≤ L ∧
      K * (1 + c * L ^ β / ν) ^ 2 * ((ν + c * L ^ β) ^ 2 / (ν * a * L ^ 2)) ^ k ≤ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (β / (1 - β))
  have h1β : 0 < 1 - β := by linarith
  have hk' : β < (k + 1 : ℕ) * (1 - β) := by
    rw [div_lt_iff₀ h1β] at hk
    push_cast
    nlinarith
  refine ⟨k + 1, by omega, fun ν c a K ε hν hc ha hK hε => ?_⟩
  set m : ℕ := k + 1
  set e : ℝ := 2 * (m * (1 - β) - β) with he
  have he0 : 0 < e := by rw [he]; linarith
  set A : ℝ := K * (1 + c / ν) ^ 2 * ((ν + c) ^ 2 / (ν * a)) ^ m with hA
  have hlim : Tendsto (fun L : ℝ => A * L ^ (-e)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop he0).const_mul A
  obtain ⟨L, hL1, hL⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hε))).exists
  have hL0 : 0 < L := by linarith
  have hLβ : 1 ≤ L ^ β := Real.one_le_rpow hL1 hβ
  refine ⟨L, hL1, le_trans ?_ hL.le⟩
  have h1 : 1 + c * L ^ β / ν ≤ (1 + c / ν) * L ^ β := by
    have : (1 + c / ν) * L ^ β = L ^ β + c * L ^ β / ν := by ring
    linarith
  have h2 : ν + c * L ^ β ≤ (ν + c) * L ^ β := by nlinarith
  have h3 : L ^ (-e) = (L ^ β) ^ 2 * ((L ^ β) ^ 2 / L ^ 2) ^ m := by
    rw [← Real.rpow_natCast (L ^ β), ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L,
      ← Real.rpow_sub hL0, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL0.le,
      ← Real.rpow_add hL0]
    congr 1
    rw [he]
    push_cast
    ring
  calc K * (1 + c * L ^ β / ν) ^ 2 * ((ν + c * L ^ β) ^ 2 / (ν * a * L ^ 2)) ^ m
      ≤ K * ((1 + c / ν) * L ^ β) ^ 2 * (((ν + c) * L ^ β) ^ 2 / (ν * a * L ^ 2)) ^ m := by
        gcongr
    _ = A * L ^ (-e) := by
        rw [h3, hA, show ((ν + c) * L ^ β) ^ 2 / (ν * a * L ^ 2) =
          (ν + c) ^ 2 / (ν * a) * ((L ^ β) ^ 2 / L ^ 2) by field_simp, mul_pow (_ / _) (_ / _)]
        ring

/-- **Lemma 12.3** from its inputs. -/
theorem FixedExit.proof_of (hE : ExitDecayAtCentre.Stmt) (hL : ExitLaplace.Stmt)
    (hC : ExitChebyshev.Stmt) : FixedExit.Stmt := by
  intro ν M β hν hβ hβ1 T ρ δ η hδ hη
  have hε : 0 < (η / Real.exp 1) ^ 2 := by positivity
  obtain ⟨k, hk1, hk⟩ := exists_large hβ hβ1
  obtain ⟨K, hK0, hK⟩ := hE k hk1
  obtain ⟨K₁, hK₁0, hK₁⟩ := hE 1 le_rfl
  set r : ℝ := max ρ 0
  have hr : 0 ≤ r := le_max_right _ _
  set c : ℝ := 2 * (|M| * (3 + r) ^ β) with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨L, hL1, hLb⟩ := hk ν c ((T + 1 : ℝ≥0) : ℝ)⁻¹ K _ hν hc0 (by positivity) hK0 hε
  have hL0 : 0 < L := by linarith
  set D : ℝ := |M| * (1 + r + δ) ^ β
  have hD0 : 0 ≤ D := by positivity
  set A : ℝ := K₁ * (1 + 2 * D / ν) ^ 2 * ((ν + 2 * D) ^ 2 / (ν * (δ / 2 / 2) ^ 2)) with hA
  have hA0 : 0 < A := by positivity
  have hψb : ∀ ψ : Plane → ℝ, IsSublinearWith M β ψ → ∀ x : Plane, ‖x‖ ≤ ρ → ∀ L' : ℝ, 0 < L' →
      ∀ y ∈ openSquare x (2 * L'), |ψ y| ≤ |M| * (1 + r + 2 * L') ^ β := by
    intro ψ hψ x hx L' hL' y hy
    have h1 : ‖y‖ ≤ r + 2 * L' := by
      have := norm_sub_le_of_mem hL' hy
      have h2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
      linarith [hx.trans (le_max_left ρ 0)]
    calc |ψ y| ≤ M * (1 + ‖y‖) ^ β := hψ.2 y
      _ ≤ |M| * (1 + ‖y‖) ^ β := by gcongr; exact le_abs_self M
      _ ≤ |M| * (1 + r + 2 * L') ^ β := by
        have : 1 + ‖y‖ ≤ 1 + r + 2 * L' := by linarith
        gcongr
  refine ⟨r + 2 * L + 1, ((η / Real.exp 1) ^ 2).toNNReal * A.toNNReal⁻¹, by positivity,
    fun ψ P hψ hP x hx => ⟨?_, ?_⟩⟩
  · have h := exit_le hL hC hK (D := |M| * (3 + r) ^ β * L ^ β) (t := T + 1) (x := x) hν hψ.1 hP
      hL0 (by positivity) hη (fun y hy => ?_) ?_
    · refine (measure_mono ?_).trans h
      rintro ω ⟨s, hs, hω⟩
      refine ⟨s, hs.trans (le_add_of_nonneg_right zero_le_one), fun hmem => ?_⟩
      have h1 := norm_sub_le_of_mem hL0 hmem
      have h2 : ‖ω s‖ ≤ ‖x‖ + ‖ω s - x‖ := by simpa using norm_add_le x (ω s - x)
      linarith [hx.trans (le_max_left ρ 0)]
    · refine (hψb ψ hψ x hx L hL0 y hy).trans ?_
      rw [mul_assoc, ← Real.mul_rpow (by positivity) hL0.le]
      have : 1 + r + 2 * L ≤ (3 + r) * L := by nlinarith
      gcongr
    · rw [show 2 * (|M| * (3 + r) ^ β * L ^ β) = c * L ^ β by rw [hc]; ring]
      exact hLb
  · have h := exit_le hL hC hK₁ (D := D) (L := δ / 2 / 2)
      (t := ((η / Real.exp 1) ^ 2).toNNReal * A.toNNReal⁻¹) (x := x) hν hψ.1 hP
      (by positivity) (by positivity) hη (fun y hy => ?_) ?_
    · refine (measure_mono ?_).trans h
      rintro ω ⟨s, hs, hω⟩
      refine ⟨s, hs, fun hmem => ?_⟩
      have h1 := hmem 0
      have h2 := hmem 1
      rw [show 2 * (δ / 2 / 2) / 2 = δ / 4 by ring, abs_lt] at h1 h2
      have h3 : ‖ω s - x‖ ^ 2 < δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
        nlinarith
      nlinarith [norm_nonneg (ω s - x)]
    · refine (hψb ψ hψ x hx (δ / 2 / 2) (by positivity) y hy).trans ?_
      have : 1 + r + 2 * (δ / 2 / 2) ≤ 1 + r + δ := by linarith
      change _ ≤ |M| * (1 + r + δ) ^ β
      gcongr
    · have h4 : ((((η / Real.exp 1) ^ 2).toNNReal * A.toNNReal⁻¹ : ℝ≥0) : ℝ) =
          (η / Real.exp 1) ^ 2 * A⁻¹ := by
        rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hε.le, Real.coe_toNNReal _ hA0.le]
      rw [h4, pow_one]
      refine le_of_eq ?_
      calc _ = A * ((η / Real.exp 1) ^ 2 * A⁻¹) := by
            rw [hA]
            field_simp
        _ = (η / Real.exp 1) ^ 2 := by field_simp

end PlanarASD
