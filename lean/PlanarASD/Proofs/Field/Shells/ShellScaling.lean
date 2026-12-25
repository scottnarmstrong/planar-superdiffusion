module

public import PlanarASD.Defs.Shells
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import PlanarASD.Proofs.Field.Shells.ShellIntegral
import PlanarASD.Proofs.Gauss.Chaining.FieldExists
import PlanarASD.Proofs.Gauss.Comparison.Cylinder
import PlanarASD.Proofs.Gauss.Isonormal.Basic

/-! # One shell: size, Gaussian moments, change of the scale

For `ShellSmooth` (Lemma 4.1). The map `(k, u, y) ↦ (k - n, u, y)` keeps the measure of the
noise. So the shell `3 ^ n` of a noise is, after a change of the scale, the shell `1` of another
noise on the same probability space. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD.Shells

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {φ : Plane → ℝ}

theorem measurableSet_shells (J : Set ℤ) : MeasurableSet (shells J) :=
  measurable_fst (MeasurableSet.of_discrete (s := J))

private theorem measurable_shellKernel (hφ : IsKernel φ) (γ : ℝ) (x : Plane) :
    Measurable (shellKernel γ φ x) := by
  have h : Measurable scale := by
    unfold scale
    exact ((Measurable.of_discrete (f := fun n : ℤ => (3 : ℝ) ^ n)).comp measurable_fst).mul
      (measurable_fst.comp measurable_snd)
  exact (h.pow_const γ).mul (hφ.contDiff.continuous.measurable.comp
    ((h.inv.smul_const x).sub (measurable_snd.comp measurable_snd)))

/-- The size of the kernel of one shell. -/
theorem exists_partKernel_bound (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, |γ| ≤ 1 → ∀ (n : ℤ) (x : Plane),
      eLpNorm (partKernel (shells {n}) (shellKernel γ φ) x) 2 (noiseMeasure μ) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * n)) := by
  obtain ⟨C, hC, h⟩ :=
    exists_kernel_bound hμ hφ.contDiff.continuous hφ.hasCompactSupport 1
  refine ⟨C, hC, fun γ hγ n x => le_trans (le_of_eq ?_) (h γ hγ n x)⟩
  unfold partKernel
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_shells _), restrict_shell,
    eLpNorm_map_measure (measurable_shellKernel hφ γ x).aestronglyMeasurable
      measurable_prodMk_left.aemeasurable]
  rfl

/-- The moments of the variables of an isonormal family. -/
theorem exists_moment_bound (q : ℕ) (B : ℝ) : ∃ G : ℝ, 0 ≤ G ∧
    ∀ {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
      {P : Measure Ω} {W : H → Ω → ℝ}, IsIsonormal W P → ∀ h : H, ‖h‖ₑ ≤ ENNReal.ofReal B →
      ∫⁻ ω, ‖W h ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal G := by
  let M : ℝ≥0∞ := ∫⁻ y, ‖y‖ₑ ^ q ∂gaussianReal 0 1
  have hM : M ≠ ∞ := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [M]
    · have := (memLp_id_gaussianReal' (μ := 0) (v := 1) (q : ℝ≥0∞) (by simp)).ne
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) (by simp)
        aestronglyMeasurable_id] at this
      simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast, id] at this
      intro h
      apply this
      change M ^ _ = _
      rw [h, ENNReal.top_rpow_of_pos (by positivity)]
  refine ⟨(ENNReal.ofReal B ^ q * M).toReal, ENNReal.toReal_nonneg, fun {H Ω} _ _ _ {P W} hW h hB =>
    ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by simp) hM)]
  have hm : Measurable fun y : ℝ => ‖y‖ₑ ^ q := measurable_enorm.pow_const q
  calc ∫⁻ ω, ‖W h ω‖ₑ ^ q ∂P = ∫⁻ y, ‖y‖ₑ ^ q ∂P.map (W h) :=
        (lintegral_map hm (hW.measurable h)).symm
    _ = ‖h‖ₑ ^ q * M := by
        rw [Chaining.isonormal_map_eq hW h, lintegral_map hm (measurable_const_mul _),
          ← lintegral_const_mul' _ _ (by simp)]
        refine lintegral_congr fun y => ?_
        rw [enorm_mul, mul_pow, enorm_norm]
    _ ≤ _ := by gcongr

/-- The change of the number of the shell. -/
private def moveShell (n : ℤ) : NoisePoint → NoisePoint := Prod.map (· - n) id

private theorem measurePreserving_moveShell (n : ℤ) :
    MeasurePreserving (moveShell n) (noiseMeasure μ) (noiseMeasure μ) :=
  (measurePreserving_sub_right Measure.count n).prod (.id _)

private theorem ae_scale_pos (hμ : IsScaleMeasure μ) :
    ∀ᵐ p ∂noiseMeasure μ, 0 < p.2.1 := by
  have h1 : ∀ᵐ u ∂μ, 0 < u := by
    have : ∀ᵐ u ∂μ, u ∈ Icc (1 / 3 : ℝ) 1 := hμ.concentrated
    filter_upwards [this] with u hu
    linarith [hu.1]
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h1)

private theorem kernel_moveShell (γ : ℝ) (n : ℤ) (x : Plane) {p : NoisePoint} (hp : 0 < p.2.1) :
    partKernel (shells {0}) (shellKernel γ φ) x (moveShell n p) =
      (3 : ℝ) ^ (-(γ * n)) *
        partKernel (shells {n}) (shellKernel γ φ) ((3 : ℝ) ^ n • x) p := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have hs : scale (moveShell n p) = ((3 : ℝ) ^ n)⁻¹ * scale p := by
    simp only [scale, moveShell, Prod.map_fst, Prod.map_snd, id]
    rw [zpow_sub₀ (by norm_num), div_eq_mul_inv]; ring
  have hs0 : 0 ≤ scale p := (mul_pos (zpow_pos (by norm_num) _) hp).le
  unfold partKernel
  by_cases h : p ∈ shells {n}
  · have h' : moveShell n p ∈ shells {0} := by
      have : p.1 = n := h
      simp [shells, moveShell, this]
    rw [indicator_of_mem h, indicator_of_mem h']
    simp only [shellKernel, hs]
    rw [Real.mul_rpow (inv_nonneg.2 h3.le) hs0, mul_inv, inv_inv, smul_smul,
      mul_comm ((3 : ℝ) ^ n), ← mul_assoc]
    congr 2
    rw [← Real.rpow_intCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  · have h' : moveShell n p ∉ shells {0} := by
      intro h'
      have : p.1 - n = 0 := h'
      exact h (show p.1 = n by omega)
    rw [indicator_of_notMem h, indicator_of_notMem h', mul_zero]

/-- The shell `3 ^ n` is, after a change of the scale, the shell `1` of another noise. -/
theorem exists_unit_noise (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : |γ| ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : NoiseSpace μ → Ω → ℝ}
    (hW : IsIsonormal W P) (n : ℤ) {X : Ω → C(Plane, ℝ)}
    (hX : IsFieldOf (partKernel (shells {n}) (shellKernel γ φ)) W P X) :
    ∃ W' : NoiseSpace μ → Ω → ℝ, IsIsonormal W' P ∧
      IsFieldOf (partKernel (shells {0}) (shellKernel γ φ)) W' P fun ω =>
        (3 : ℝ) ^ (-(γ * n)) • (X ω).comp ⟨fun x : Plane => (3 : ℝ) ^ n • x, by fun_prop⟩ := by
  let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (moveShell n)
    (measurePreserving_moveShell (μ := μ) n)
  refine ⟨fun g => W (U g), ⟨fun h => hW.measurable _, hW.isGaussianProcess.comp_right _,
    fun h => hW.integral_eq_zero _, fun g h => ?_⟩, ?_, fun x => ?_⟩
  · rw [hW.integral_mul, U.inner_map_map]
  · let a : C(Plane, Plane) := ⟨fun x => (3 : ℝ) ^ n • x, by fun_prop⟩
    have h1 : Continuous fun f : C(Plane, ℝ) => (3 : ℝ) ^ (-(γ * n)) • f.comp a :=
      (continuous_const_smul _).comp (ContinuousMap.continuous_precomp a)
    exact h1.measurable.comp hX.measurable
  · obtain ⟨C, -, hC⟩ := exists_partKernel_bound hφ hμ
    have hm : MemLp (partKernel (shells {0}) (shellKernel γ φ) x) 2 (noiseMeasure μ) :=
      (hC γ hγ 0 x).trans_lt ENNReal.ofReal_lt_top
    obtain ⟨g, h1, h2⟩ := hX.eval ((3 : ℝ) ^ n • x)
    refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
    have e : U (hm.toLp _) = (3 : ℝ) ^ (-(γ * n)) • g := by
      refine Lp.ext ?_
      have a1 : U (hm.toLp _) =ᵐ[noiseMeasure μ] hm.toLp _ ∘ moveShell n :=
        Lp.coeFn_compMeasurePreserving _ (measurePreserving_moveShell n)
      have a2 := (measurePreserving_moveShell (μ := μ) n).quasiMeasurePreserving.ae_eq_comp
        hm.coeFn_toLp
      filter_upwards [a1, a2, h1, Lp.coeFn_smul ((3 : ℝ) ^ (-(γ * n))) g, ae_scale_pos hμ]
        with p b1 b2 b3 b4 b5
      rw [b1, b2, b4, Pi.smul_apply, b3, Function.comp_apply, kernel_moveShell γ n x b5,
        smul_eq_mul]
    have h3 := Comparison.linear_ae hW (fun _ : Unit => (3 : ℝ) ^ (-(γ * n))) fun _ => g
    simp only [Finset.univ_unique, Finset.sum_singleton] at h3
    rw [e]
    filter_upwards [h2, h3] with ω c1 c2
    rw [c2, ← c1]
    rfl

end PlanarASD.Shells
