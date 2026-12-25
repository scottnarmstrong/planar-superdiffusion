module

public import PlanarASD.Statements.Exits.Ring
public import PlanarASD.Statements.Exits.Units
public import PlanarASD.Statements.Section3.Barrier
import PlanarASD.Proofs.Barrier.Trial.Ring
import PlanarASD.Proofs.Closing.Close1
import PlanarASD.Proofs.Closing.Close10
import PlanarASD.Proofs.Closing.Close11
import PlanarASD.Proofs.Density.StreamTools
import PlanarASD.Proofs.Exits.Somewhere.Rings
import PlanarASD.Proofs.Exits.Spread.Rebase
import PlanarASD.Proofs.Exits.UnitsTools
import PlanarASD.Proofs.Gauss.Kernels.Growth
import PlanarASD.Proofs.Main.PathLimit

/-! # Many nested rings

Proof of `EnclosureRings.Stmt`, Lemma 13.5 for `F > 0`: the
bound of Lemma 13.4 in the units of a scale `j` between `(1 + θ/2) n` and `(1 + θ) n` at which the
event `ℛ'` occurs. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

namespace Somewhere

theorem eventually_le_three_rpow (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c ≤ (3 : ℝ) ^ (n * ε) := by
  have h : Tendsto (fun n : ℕ => ((3 : ℝ) ^ ε) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hε)
  filter_upwards [h.eventually_ge_atTop c] with n hn
  rwa [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- The oscillation at all large scales, proof of Lemma 13.5. It follows from the growth of the
stream, for every stream with that growth. -/
theorem eventually_osc_le {γ ν A : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {f : C(Plane, ℝ)}
    (hf : ∀ x, |f x| ≤ A * (1 + ‖x‖) ^ (γ + 1 / 2)) :
    ∀ᶠ j : ℕ in atTop, osc (rebase γ 0 ((3 : ℝ) ^ j) f) (closedSquare 0 4) ≤
      (unitScale γ ν j)⁻¹ := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hf 0)
  have hrs := physicalScale_pos γ ν
  filter_upwards [eventually_le_three_rpow (2 * A * 5 ^ (γ + 1 / 2) * physicalScale γ ν)
    (by norm_num : (0 : ℝ) < 1 / 2)] with j hj
  set R : ℝ := (3 : ℝ) ^ j with hR
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR0 : 0 < R := by positivity
  have hγ0 := hγ.1
  have hj' : 2 * A * 5 ^ (γ + 1 / 2) * physicalScale γ ν ≤ R ^ (1 / 2 : ℝ) := by
    rwa [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have key : ∀ x ∈ closedSquare (0 : Plane) 4, |f (0 + R • x)| ≤
      A * (5 ^ (γ + 1 / 2) * R ^ (γ + 1 / 2)) := by
    intro x hx
    have h0 := hx 0
    have h1 := hx 1
    simp only [PiLp.zero_apply, sub_zero] at h0 h1
    have hx4 : ‖x‖ ≤ 4 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    refine (hf _).trans ?_
    rw [← Real.mul_rpow (by norm_num) hR0.le, zero_add, norm_smul, Real.norm_of_nonneg hR0.le]
    gcongr
    nlinarith
  rw [osc]
  refine Metric.diam_le_of_forall_dist_le (inv_nonneg.2 (unitScale_pos γ ν j).le) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have e : rebase γ 0 R f x - rebase γ 0 R f y = R ^ (-γ) * (f (0 + R • x) - f (0 + R • y)) := by
    change R ^ (-γ) * _ - R ^ (-γ) * _ = _
    ring
  have hp : R ^ (-γ) * R ^ (γ + 1 / 2) = R ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hR0]; congr 1; ring
  have hq : R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R := by
    rw [← Real.rpow_add hR0]; norm_num
  have hu : (unitScale γ ν j)⁻¹ = R / physicalScale γ ν := by
    rw [unitScale, mul_inv, inv_inv, div_eq_mul_inv]
  rw [Real.dist_eq, e, abs_mul, abs_of_pos (by positivity : 0 < R ^ (-γ)), hu, le_div_iff₀ hrs]
  have h2 : |f (0 + R • x) - f (0 + R • y)| ≤ 2 * (A * (5 ^ (γ + 1 / 2) * R ^ (γ + 1 / 2))) := by
    refine (abs_sub _ _).trans ?_
    linarith [key x hx, key y hy]
  calc _ ≤ R ^ (-γ) * (2 * (A * (5 ^ (γ + 1 / 2) * R ^ (γ + 1 / 2)))) * physicalScale γ ν := by
        gcongr
    _ = (2 * A * 5 ^ (γ + 1 / 2) * physicalScale γ ν) * (R ^ (-γ) * R ^ (γ + 1 / 2)) := by ring
    _ ≤ R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) := by rw [hp]; gcongr
    _ = R := hq

/-- From the units of scale `j` back to the physical units, proof of Lemma 13.5. -/
theorem prob_reaches_le {γ R ρ : ℝ} {T : ℝ≥0} {t : ℝ} {b : ℝ≥0∞} {L : Kernel Plane Path}
    (hR : 0 < R) (hρ : 3 * R ≤ ρ) (hT : (T : ℝ) ≤ R ^ (2 - γ) * t) {y : Plane}
    (h : rebaseLaw γ 0 R L (R⁻¹ • y) (reaches 0 3 t.toNNReal) ≤ b) : L y (reaches 0 ρ T) ≤ b := by
  have hs : 0 < R ^ (2 - γ) := by positivity
  rw [rebaseLaw_apply, Measure.map_apply (measurable_rebasePath γ 0 R)
    (measurableSet_reaches _ _ _), smul_inv_smul₀ hR.ne', zero_add] at h
  refine (measure_mono ?_).trans h
  rintro X ⟨s, hsT, hX⟩
  have hs' : (R ^ (2 - γ)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hs).ne'
  refine ⟨(R ^ (2 - γ)).toNNReal⁻¹ * s, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    refine le_trans ?_ (Real.le_coe_toNNReal t)
    rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hs.le, inv_mul_le_iff₀ hs]
    exact (NNReal.coe_le_coe.2 hsT).trans hT
  · rw [rebasePath_apply, mul_inv_cancel_left₀ hs', sub_zero, sub_zero, norm_smul,
      norm_inv, Real.norm_of_nonneg hR.le, le_inv_mul_iff₀ hR]
    rw [sub_zero] at hX
    linarith

/-- For large `n` the physical time `3^{(2-γ)j} r_j^δ H_j` is at least `3^{nz}`, proof of
Lemma 13.5. -/
theorem time_le {γ α ν θ : ℝ} (hz : 1 ≤ walkExponent γ α) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {n j : ℕ}
    (hn : physicalScale γ ν ^ (max (excess γ α) 0 - θ / 4) ≤ (3 : ℝ) ^ (n * (θ / 8)))
    (hj : (1 + θ / 2) * n ≤ j) :
    (3 : ℝ) ^ (n * walkExponent γ α) ≤ ((3 : ℝ) ^ j) ^ (2 - γ) *
      (unitScale γ ν j ^ (θ / 4) * unitTime γ α (unitScale γ ν j)) := by
  have hrs := physicalScale_pos γ ν
  set F := max (excess γ α) 0 with hF
  have hzF : walkExponent γ α = 2 - γ + F := rfl
  set z := walkExponent γ α
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have e : ((3 : ℝ) ^ j) ^ (2 - γ) * (unitScale γ ν j ^ (θ / 4) * unitTime γ α (unitScale γ ν j)) =
      (3 : ℝ) ^ (j * (z - θ / 4)) * (physicalScale γ ν ^ (F - θ / 4))⁻¹ := by
    rw [unitTime, ← Real.rpow_add (unitScale_pos γ ν j),
      show θ / 4 + -F = -(F - θ / 4) by ring, unitScale_rpow, ← mul_assoc,
      ← Real.rpow_add (by positivity), Real.rpow_neg hrs.le, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
    congr 2
    linarith
  rw [e, le_mul_inv_iff₀ (by positivity)]
  calc _ ≤ (3 : ℝ) ^ (n * z) * (3 : ℝ) ^ (n * (θ / 8)) := by gcongr
    _ = (3 : ℝ) ^ (n * z + n * (θ / 8)) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ _ := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : z + θ / 8 ≤ (1 + θ / 2) * (z - θ / 4) := by nlinarith
      calc n * z + n * (θ / 8) = n * (z + θ / 8) := by ring
        _ ≤ n * ((1 + θ / 2) * (z - θ / 4)) := by gcongr
        _ = (1 + θ / 2) * n * (z - θ / 4) := by ring
        _ ≤ _ := by
          gcongr
          linarith

/-- The bound `r_j^{N+1}` for large `n`, proof of Lemma 13.5. -/
theorem bound_le {γ ν N : ℝ} (hN : 0 < N) {n j : ℕ}
    (hn : physicalScale γ ν ^ (N + 1) ≤ (3 : ℝ) ^ (n * (1 : ℝ))) (hj : n ≤ j) :
    unitScale γ ν j ^ (N + 1) ≤ (3 : ℝ) ^ (-(n * N)) := by
  have hrs := physicalScale_pos γ ν
  have h1 : unitScale γ ν j ≤ (3 : ℝ) ^ (-(n : ℝ)) * physicalScale γ ν := by
    rw [unitScale, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    gcongr
    norm_num
  calc _ ≤ ((3 : ℝ) ^ (-(n : ℝ)) * physicalScale γ ν) ^ (N + 1) := by
        have := unitScale_pos γ ν j
        gcongr
    _ = (3 : ℝ) ^ (-(n : ℝ) * (N + 1)) * physicalScale γ ν ^ (N + 1) := by
        rw [Real.mul_rpow (by positivity) hrs.le, ← Real.rpow_mul (by norm_num)]
    _ ≤ (3 : ℝ) ^ (-(n : ℝ) * (N + 1)) * (3 : ℝ) ^ (n * (1 : ℝ)) := by gcongr
    _ = _ := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; ring

/-- The fluctuation bound at all large scales, by Borel and Cantelli, proof of Lemma 13.5. -/
theorem ae_eventually_relaxes (hR : RelaxSquares.Stmt) : ForExponents fun φ μ γ α =>
    ∀ ν ξ : ℝ, 0 < ν → 0 < ξ → ξ ≤ 1 → EveryStream φ μ γ fun P ψ => ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop,
      RelaxesAt γ α ξ (unitScale γ ν j) (unitVisc γ ν j) (rebase γ 0 ((3 : ℝ) ^ j) (ψ ω)) := by
  intro φ μ _ hφ hμ γ hγ α hα ν ξ hν hξ hξ1 Ω _ P _ ψ hψ
  obtain ⟨r₁, hr₁, h⟩ := hR φ μ hφ hμ γ hγ α hα ξ 2 hξ hξ1 (by norm_num)
  have hsum : Summable fun j : ℕ => unitScale γ ν j ^ (2 : ℝ) := by
    have : Summable fun j : ℕ => (1 / 9 : ℝ) ^ j * physicalScale γ ν ^ 2 :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    refine this.congr fun j => ?_
    rw [unitScale, Real.rpow_two, mul_pow, inv_pow, ← pow_mul, mul_comm j 2, pow_mul, one_div,
      inv_pow]
    norm_num
  refine (ae_eventually_notMem_of_le (s := fun j => {ω | ¬ RelaxesAt γ α ξ (unitScale γ ν j)
    (unitVisc γ ν j) (rebase γ 0 ((3 : ℝ) ^ j) (ψ ω))}) hsum ?_).mono fun ω hω =>
      hω.mono fun j hj => not_not.1 hj
  filter_upwards [(tendsto_unitScale γ ν).eventually_le_const hr₁] with j hj
  have hstr : IsStream φ μ γ P fun ω => rebase γ 0 ((3 : ℝ) ^ j) (ψ ω) := by
    have := (StreamRebase.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 0 (j : ℤ)
    simpa only [zpow_natCast] using this
  obtain ⟨B, -, hB, hBg⟩ := h Ω P _ hstr _ (unitScale_triadic hν j) hj _
    (unitVisc_mem_band hγ.1 hν j)
  refine (measure_mono fun ω hω => ?_).trans hB
  by_contra hc
  exact hω (hBg ω hc).1

end Somewhere

open Somewhere in
/-- **Lemma 13.5** for `F > 0`. -/
theorem EnclosureRings.proof_of (hE : RingExit.Stmt) (hR : RelaxSquares.Stmt) :
    EnclosureRings.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα hF ν hν θ N hθ hθ1 hN Ω _ P _ ψ hψ
  have hα1 : α < 1 - γ := DimensionGtOne.proof φ μ hφ hμ γ hγ α hα
  have hz : 1 ≤ walkExponent γ α := by
    have := le_max_right (excess γ α) 0
    have := hγ.2
    rw [walkExponent]; linarith
  obtain ⟨β, hβ, ξ, hξ, hE⟩ := hE γ hγ α hF hα1 (θ / 4) (N + 1) (by positivity) (by linarith)
    (by positivity)
  obtain ⟨V, q, hVq, -, hloc⟩ := Barrier.proof φ μ hφ hμ γ hγ α hα
  obtain ⟨C, r₀, 𝓡, hC, hr₀, hr₀', hsub, hmeas, hdep, hhalf, hcost⟩ := hloc β hβ ξ hξ.1
  obtain ⟨r₁, hr₁, hE⟩ := hE C hC
  obtain ⟨p, hp, hpos⟩ := RingPositive.proof φ μ hφ hμ γ hγ
  have hne : P {ω | ψ ω ∈ 𝓡} ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (hhalf Ω P ψ hψ)).ne'
    exact ENNReal.mul_pos (by simp) ((ENNReal.ofReal_pos.2 hp).trans_le (hpos Ω P ψ hψ)).ne'
  obtain ⟨A, -, -, hgrow⟩ := StreamGrowth.proof φ μ hφ hμ γ hγ Ω P ψ hψ (1 / 2) (by norm_num)
  filter_upwards [RingSomewhere.proof φ μ hφ hμ γ hγ 𝓡 hmeas hdep Ω P ψ hψ hne θ hθ, hgrow,
    ae_eventually_relaxes hR φ μ hφ hμ γ hγ α hα ν ξ hν hξ.1 hξ.2 Ω P ψ hψ] with ω h1 h2 h3 L hL
  have hall := eventually_forall_ge_atTop.2 (h3.and ((eventually_osc_le (ν := ν) hγ h2).and
    ((tendsto_unitScale γ ν).eventually_le_const (lt_min hr₀ hr₁))))
  filter_upwards [h1, hall, eventually_le_three_rpow 4 (by positivity : 0 < θ / 2),
    eventually_le_three_rpow (physicalScale γ ν ^ (max (excess γ α) 0 - θ / 4))
      (by positivity : 0 < θ / 8),
    eventually_le_three_rpow (physicalScale γ ν ^ (N + 1)) one_pos] with n hn hall h4 h5 h6 y hy
  obtain ⟨j, hj1, hj2, hjR⟩ := hn
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hnj : n ≤ j := by
    have : (n : ℝ) ≤ j := by nlinarith
    exact_mod_cast this
  obtain ⟨hrel, hosc, hrj⟩ := hall j hnj
  have hj0 : (0 : ℝ) < 3 ^ j := by positivity
  have htri := unitScale_triadic (γ := γ) hν j
  have hy' : ‖((3 : ℝ) ^ j)⁻¹ • y‖ ≤ 1 / 4 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hj0.le, inv_mul_le_iff₀ hj0]
    have h7 : (3 : ℝ) ^ n * 4 ≤ 3 ^ j := by
      calc (3 : ℝ) ^ n * 4 ≤ (3 : ℝ) ^ (n : ℝ) * (3 : ℝ) ^ (n * (θ / 2)) := by
            rw [Real.rpow_natCast]; gcongr
        _ = (3 : ℝ) ^ (n + n * (θ / 2)) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (3 : ℝ) ^ (j : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            linarith
        _ = _ := Real.rpow_natCast _ _
    linarith
  have hρ : 3 * (3 : ℝ) ^ j ≤ (3 : ℝ) ^ (n * (1 + θ)) := by
    rw [← pow_succ', ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith
  refine prob_reaches_le hj0 hρ ?_ ((hE _ htri (hrj.trans (min_le_right _ _)) _
    (unitVisc_mem_band hγ.1 hν j) _ _ _
    (hVq _ htri ((hrj.trans (min_le_left _ _)).trans hr₀') _ (hsub hjR)).1
    (hcost _ hjR _ htri (hrj.trans (min_le_left _ _))) hrel hosc _
    (hL.rebase DiffusionScaling.proof hν hj0 0) _ hy').trans
      (ENNReal.ofReal_le_ofReal (bound_le hN h6 hnj)))
  rw [Real.coe_toNNReal _ (by positivity)]
  exact time_le hz hθ hθ1 h5 hj1

end PlanarASD
