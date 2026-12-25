module

public import PlanarASD.Defs.CellsRing
public import PlanarASD.Defs.Parameters
public import PlanarASD.Defs.Shells
import PlanarASD.Proofs.Borderline.AssemblyEquality
import PlanarASD.Proofs.Closing.Close2
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Inverse.AssemblyFixed
import PlanarASD.Proofs.Inverse.AssemblyLaw

/-! # The moments of the constants in `V_Q`

For `OneCell`: the random variable `A[ψ]` of the proof of Lemma 11.6 and (11.20). It is the supremum
of `l^γ 3^{-2iσ} |C_ν(S)|` over the squares `S ∈ 𝒟_i(B_{Q,k})`. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace PlanarASD.BCells

open InverseAsm

theorem rebase_comp (γ : ℝ) (z c : Plane) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (f : C(Plane, ℝ)) :
    rebase γ c r (rebase γ z s f) = rebase γ (z + s • c) (s * r) f := by
  ext x
  simp only [rebase, ContinuousMap.coe_mk]
  rw [Real.mul_rpow hs.le hr.le, smul_add, smul_smul, add_assoc]
  ring

/-- The constants of the squares in `B` are those of the squares in the unit square, proof of Lemma
11.6. -/
theorem coarseNorm_cell_rebase (γ : ℝ) (z : Plane) {s ν : ℝ} (hs : 0 < s) (hν : 0 < ν) (m : ℕ)
    (k : Fin 2 → Fin (3 ^ m)) (f : C(Plane, ℝ)) :
    coarseNorm (cell z s m k) ν f =
      s ^ (-γ) * coarseNorm (cell 0 1 m k) (ν * s ^ (-γ)) (rebase γ z s f) := by
  have h3 : (0 : ℝ) < 1 / 3 ^ m := by positivity
  have hc : z + s • subCentre 0 1 (3 ^ m) k = subCentre z s (3 ^ m) k := by
    ext a
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, subCentre_apply, PiLp.zero_apply]
    ring
  have e1 := coarseInv_rebase InverseScaling.proof γ (subCentre z s (3 ^ m) k) (side_pos hs m) hν f
  have e2 := coarseInv_rebase InverseScaling.proof γ (subCentre 0 1 (3 ^ m) k) h3
    (show 0 < ν * s ^ (-γ) by positivity) (rebase γ z s f)
  rw [rebase_comp γ z _ hs h3, hc, mul_one_div, mul_assoc,
    ← Real.mul_rpow hs.le h3.le, mul_one_div] at e2
  have e3 : coarseInv (cell z s m k) ν f =
      s ^ (-γ) • coarseInv (cell 0 1 m k) (ν * s ^ (-γ)) (rebase γ z s f) := by
    unfold cell
    rw [e1, e2, smul_smul, ← Real.mul_rpow hs.le h3.le, mul_one_div]
  rw [coarseNorm, coarseNorm, e3, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- `A[f]`, proof of Lemma 11.6, for the ring of one mesh square. -/
@[expose] noncomputable def localSup (γ : ℝ) {N : ℕ} (b : Fin N → Plane) (ν : ℝ) (j : ℕ)
    (k : Fin 2 → ℤ) (f : C(Plane, ℝ)) : ℝ≥0∞ :=
  ⨆ (i : Fin N) (m : ℕ) (k' : Fin 2 → Fin (3 ^ m)), ENNReal.ofReal (depthLen j ^ γ *
    ((3 : ℝ) ^ (2 * cellExponent γ * m))⁻¹ *
      coarseNorm (cell (coverCentre b j k i) (depthLen j / 3) m k') ν f)

variable {γ : ℝ} {N : ℕ} {b : Fin N → Plane} {ν : ℝ} {j : ℕ} {k : Fin 2 → ℤ}

theorem measurable_localSup (hν : 0 < ν) : Measurable (localSup γ b ν j k) := by
  have hs : 0 < depthLen j / 3 := div_pos (depthLen_pos j) (by norm_num)
  exact Measurable.iSup fun i => Measurable.iSup fun m => Measurable.iSup fun k' =>
    ENNReal.measurable_ofReal.comp ((continuous_coarseNorm InverseContinuous.proof _
      (side_pos hs m) hν).measurable.const_mul _)

theorem localSup_add_const (hν : 0 < ν) (f : C(Plane, ℝ)) (a : ℝ) :
    localSup γ b ν j k (f + .const _ a) = localSup γ b ν j k f := by
  have hs : 0 < depthLen j / 3 := div_pos (depthLen_pos j) (by norm_num)
  unfold localSup
  refine iSup_congr fun i => iSup_congr fun m => iSup_congr fun k' => ?_
  have h1 := InverseLocal.proof (subCentre (coverCentre b j k i) (depthLen j / 3) (3 ^ m) k') _ ν
    (side_pos hs m) hν (f + .const _ a) f fun x _ => by simp
  have h2 : coarseNorm (cell (coverCentre b j k i) (depthLen j / 3) m k') ν ⇑(f + .const _ a) =
      coarseNorm (cell (coverCentre b j k i) (depthLen j / 3) m k') ν f :=
    congrArg (fun A => ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A‖) h1
  rw [h2]

/-- (11.10) is `A[f] ≤ M²`. -/
theorem hasCellBounds_of_localSup {M : ℝ} {f : C(Plane, ℝ)}
    (h : localSup γ b ν j k f ≤ ENNReal.ofReal (M ^ 2)) : HasCellBounds γ b M ν j k f := by
  have hl := depthLen_pos j
  intro i m k'
  have h1 := (le_iSup_of_le i (le_iSup_of_le m (le_iSup_of_le k' le_rfl))).trans h
  rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)] at h1
  rw [Real.rpow_neg hl.le]
  have h2 : 0 < depthLen j ^ γ := by positivity
  have h3 : 0 < (3 : ℝ) ^ (2 * cellExponent γ * m) := by positivity
  rw [mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, div_le_iff₀ h3] at h1
  rw [mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ h2]
  linarith

/-- **(11.20)**, proof of Lemma 11.6, for the fourth moment. -/
theorem exists_localSup_moment {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (b : Fin N → Plane)
    (M₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ EveryStream φ μ γ fun P ψ =>
      (∀ ν ∈ Ioc (0 : ℝ) 1, meanInv P (fun ω => ψ ω) ν ≤ M₀) → ∀ ν : ℝ, 0 < ν →
      ∀ (j : ℕ) (k : Fin 2 → ℤ),
        ∫⁻ ω, localSup γ b ν j k (ψ ω) ^ (4 : ℝ) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hone⟩ := OneConstant.proof φ μ hφ hμ γ hγ ((1 - γ) / 2) 4
    (by linarith [hγ.2]) (by norm_num)
  set D : ℝ := 3 ^ γ * max M₀ 1 with hD
  have D0 : 0 < D := by positivity
  refine ⟨(N + 1) * (D ^ (4 : ℝ) * C), by positivity, ?_⟩
  intro Ω _ P _ ψ hψ hM ν hν j k
  have ψm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  have hl := depthLen_pos j
  set l := depthLen j with hldef
  have hs : 0 < l / 3 := by positivity
  set ν' := ν * (l / 3) ^ (-γ) with hν'
  have ν'0 : 0 < ν' := by positivity
  -- `c ≤ max M₀ 1` for all values of the diffusivity
  have hc : ∀ y : ℝ, 0 < y → 0 < meanInv P (fun ω => ψ ω) y ∧
      meanInv P (fun ω => ψ ω) y ≤ max M₀ 1 := fun y hy => by
    obtain ⟨h1, h2, -⟩ := MeanInvMonotone.proof Ω P ψ ψm y hy
    refine ⟨h1, ?_⟩
    rcases le_total y 1 with h | h
    · exact (hM y ⟨hy, h⟩).trans (le_max_left _ _)
    · exact (h2.trans (inv_le_one_of_one_le₀ h)).trans (le_max_right _ _)
  let c : ℕ → ℝ := fun m => (3 : ℝ) ^ ((γ + (1 - γ) / 2) * m) *
    meanInv P (fun ω => ψ ω) (ν' * (3 : ℝ) ^ (γ * m))
  let F : C(Plane, ℝ) → ℝ≥0∞ := fun f => ⨆ (m : ℕ) (k' : Fin 2 → Fin (3 ^ m)),
    ENNReal.ofReal (coarseNorm (cell 0 1 m k') ν' f / c m)
  have hF : ∫⁻ ω, F (ψ ω) ^ (4 : ℝ) ∂P ≤ ENNReal.ofReal C := hone Ω P ψ hψ 0 ν' ν'0
  have hFm : Measurable F := Measurable.iSup fun m => Measurable.iSup fun k' =>
    ENNReal.measurable_ofReal.comp ((continuous_coarseNorm InverseContinuous.proof _
      (side_pos one_pos m) ν'0).measurable.div_const _)
  -- one of the squares
  have hs3 : l / 3 = (3 : ℝ) ^ (-(j + 1 : ℤ)) := by
    rw [hldef, depthLen, inv_pow, zpow_neg, zpow_add₀ three_ne_zero, zpow_natCast, zpow_one,
      mul_inv, div_eq_mul_inv]
  have hlaw : ∀ i, ∫⁻ ω, F (rebase γ (coverCentre b j k i) (l / 3) (ψ ω)) ^ (4 : ℝ) ∂P ≤
      ENNReal.ofReal C := fun i => by
    have h1 := (StreamInvariance.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 (coverCentre b j k i)
      (-(j + 1 : ℤ))
    rw [← hs3] at h1
    have hr := (continuous_rebase γ (coverCentre b j k i) (l / 3)).measurable.comp ψm
    refine le_trans (le_of_eq ?_) hF
    rw [← lintegral_map (hFm.pow_const _) ψm, ← h1]
    exact (lintegral_map (hFm.pow_const _) hr).symm
  have hle : ∀ f : C(Plane, ℝ), localSup γ b ν j k f ^ (4 : ℝ) ≤ ENNReal.ofReal (D ^ (4 : ℝ)) *
      ∑ i, F (rebase γ (coverCentre b j k i) (l / 3) f) ^ (4 : ℝ) := by
    intro f
    have h1 : ∀ i, (⨆ (m : ℕ) (k' : Fin 2 → Fin (3 ^ m)), ENNReal.ofReal (l ^ γ *
        ((3 : ℝ) ^ (2 * cellExponent γ * m))⁻¹ *
          coarseNorm (cell (coverCentre b j k i) (l / 3) m k') ν f)) ≤
        ENNReal.ofReal D * F (rebase γ (coverCentre b j k i) (l / 3) f) := by
      intro i
      refine iSup_le fun m => iSup_le fun k' => ?_
      refine le_trans ?_ (mul_le_mul_right (le_iSup_of_le m (le_iSup_of_le k' le_rfl)) _)
      rw [← ENNReal.ofReal_mul D0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [coarseNorm_cell_rebase γ _ hs hν, ← hν']
      set X := coarseNorm (cell 0 1 m k') ν' (rebase γ (coverCentre b j k i) (l / 3) f) with hX
      have X0 : 0 ≤ X := norm_nonneg _
      obtain ⟨c1, c2⟩ := hc (ν' * (3 : ℝ) ^ (γ * m)) (by positivity)
      have e1 : l ^ γ * (l / 3) ^ (-γ) = 3 ^ γ := by
        rw [Real.rpow_neg hs.le, Real.div_rpow hl.le (by norm_num)]
        field_simp
      have e2 : 2 * cellExponent γ * m = (γ + (1 - γ) / 2) * m := by
        rw [cellExponent]; ring
      have hp : 0 < (3 : ℝ) ^ ((γ + (1 - γ) / 2) * m) := by positivity
      simp only [c]
      rw [e2]
      calc _ = l ^ γ * (l / 3) ^ (-γ) * X / 3 ^ ((γ + (1 - γ) / 2) * m) := by
            rw [div_eq_mul_inv]; ring
        _ = 3 ^ γ * X / 3 ^ ((γ + (1 - γ) / 2) * m) := by rw [e1]
        _ ≤ 3 ^ γ * (max M₀ 1 / meanInv P (fun ω => ψ ω) (ν' * (3 : ℝ) ^ (γ * m)) * X) /
              3 ^ ((γ + (1 - γ) / 2) * m) := by
            gcongr
            exact le_mul_of_one_le_left X0 ((one_le_div c1).2 c2)
        _ = _ := by rw [hD]; field_simp
    have h2 : localSup γ b ν j k f ≤ ⨆ i, ENNReal.ofReal D *
        F (rebase γ (coverCentre b j k i) (l / 3) f) := iSup_mono h1
    refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans ?_
    rw [← ENNReal.mul_iSup, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_pos D0]
    refine mul_le_mul_right ?_ _
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · simp
    · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite
        (f := fun i => F (rebase γ (coverCentre b j k i) (l / 3) f))
      rw [← hi]
      exact Finset.single_le_sum
        (f := fun i => F (rebase γ (coverCentre b j k i) (l / 3) f) ^ (4 : ℝ))
        (fun _ _ => bot_le) (Finset.mem_univ i)
  have hrm : ∀ i, Measurable fun ω =>
      F (rebase γ (coverCentre b j k i) (l / 3) (ψ ω)) ^ (4 : ℝ) := fun i =>
    (hFm.comp ((continuous_rebase γ _ _).measurable.comp ψm)).pow_const _
  calc ∫⁻ ω, localSup γ b ν j k (ψ ω) ^ (4 : ℝ) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (D ^ (4 : ℝ)) *
        ∑ i, F (rebase γ (coverCentre b j k i) (l / 3) (ψ ω)) ^ (4 : ℝ) ∂P :=
        lintegral_mono fun ω => hle (ψ ω)
    _ = ENNReal.ofReal (D ^ (4 : ℝ)) *
        ∑ i, ∫⁻ ω, F (rebase γ (coverCentre b j k i) (l / 3) (ψ ω)) ^ (4 : ℝ) ∂P := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => hrm i),
          lintegral_finsetSum _ fun i _ => hrm i]
    _ ≤ ENNReal.ofReal (D ^ (4 : ℝ)) * ∑ _i : Fin N, ENNReal.ofReal C := by
        gcongr with i; exact hlaw i
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 < D ^ (4 : ℝ) * C := by positivity
        nlinarith

end PlanarASD.BCells
