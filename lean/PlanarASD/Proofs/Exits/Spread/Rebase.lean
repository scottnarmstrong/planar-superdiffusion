module

public import PlanarASD.Statements.Exits.Units
import PlanarASD.Proofs.Gauss.Invariance.Symmetry
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Rebased streams

Proof of `StreamRebase.Stmt` (§13.1 and the proofs of Proposition 12.6 and Lemma 13.6; the law of
`ψ` in §1.1). The change of variables `(k, u, y) ↦ (k - n, u, y - (3^k u)⁻¹ z)` preserves the
measure of the noise. So it gives an isometry `A` of the noise space, and the rebased stream is the
stream for the noise `W ∘ A`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarASD.Spread

variable {μ : Measure ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : NoiseSpace μ → Ω → ℝ}

/-- An isometry of the noise space carries a noise to a noise. -/
theorem isonormal_comp (hW : IsIsonormal W P) (A : NoiseSpace μ →ₗᵢ[ℝ] NoiseSpace μ) :
    IsIsonormal (fun g => W (A g)) P where
  measurable g := hW.measurable _
  isGaussianProcess := hW.isGaussianProcess.comp_right A
  integral_eq_zero g := hW.integral_eq_zero _
  integral_mul g h := by rw [hW.integral_mul, A.inner_map_map]

private theorem measurable_back (z : Plane) :
    Measurable fun q : ℤ × ℝ × Plane => (q.2.1, q.2.2 + -(((3 : ℝ) ^ q.1 * q.2.1)⁻¹ • z)) := by
  have h3 : Measurable fun q : ℤ × ℝ × Plane => (3 : ℝ) ^ q.1 :=
    (measurable_from_top (f := fun k : ℤ => (3 : ℝ) ^ k)).comp measurable_fst
  exact (measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).add
      ((h3.mul (measurable_fst.comp measurable_snd)).inv.smul_const z).neg)

/-- The change of variables of the noise for the translation by `z` and the scaling by `3 ^ n`. -/
private theorem measurePreserving_back [IsFiniteMeasure μ] (z : Plane) (n : ℤ) :
    MeasurePreserving (fun p : NoisePoint =>
      (p.1 + -n, p.2.1, p.2.2 + -(((3 : ℝ) ^ p.1 * p.2.1)⁻¹ • z)))
      (noiseMeasure μ) (noiseMeasure μ) := by
  refine MeasurePreserving.skew_product (measurePreserving_add_right Measure.count (-n))
    (g := fun k (q : ℝ × Plane) => (q.1, q.2 + -(((3 : ℝ) ^ k * q.1)⁻¹ • z)))
    (measurable_back z) (Filter.Eventually.of_forall fun k => ?_)
  refine (MeasurePreserving.skew_product (MeasurePreserving.id μ)
    (g := fun u (y : Plane) => y + -(((3 : ℝ) ^ k * u)⁻¹ • z)) ?_
    (Filter.Eventually.of_forall fun u => map_add_right_eq_self volume _)).map_eq
  exact measurable_snd.add ((measurable_const.mul measurable_fst).inv.smul_const z).neg

/-- The rebased stream, §13.1. -/
theorem isStream_rebase [IsFiniteMeasure μ] {φ : Plane → ℝ} (hμ : IsScaleMeasure μ) {γ : ℝ}
    {ψ : Ω → C(Plane, ℝ)} (hψ : IsStream φ μ γ P ψ) (z : Plane) (n : ℤ) :
    IsStream φ μ γ P fun ω => rebase γ z ((3 : ℝ) ^ n) (ψ ω) := by
  obtain ⟨W, hW, hf⟩ := hψ
  set r : ℝ := (3 : ℝ) ^ n with hr
  have hr0 : 0 < r := zpow_pos (by norm_num) n
  have hS := measurePreserving_back (μ := μ) z n
  set A : NoiseSpace μ →ₗᵢ[ℝ] NoiseSpace μ := Lp.compMeasurePreservingₗᵢ ℝ _ hS with hA
  refine ⟨fun g => W (A g), isonormal_comp hW A, ?_, fun x => ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact (((continuous_eval_const (z + r • x)).measurable.comp hf.measurable).sub
      ((continuous_eval_const z).measurable.comp hf.measurable)).const_mul _
  obtain ⟨g1, h1, h1'⟩ := hf.eval (z + r • x)
  obtain ⟨g2, h2, h2'⟩ := hf.eval z
  -- the kernel of the rebased stream is the kernel of the stream after the change of variables
  have key : ∀ᵐ p ∂noiseMeasure μ, r ^ (-γ) * (streamKernel γ φ (z + r • x) p -
      streamKernel γ φ z p) = streamKernel γ φ x
        (p.1 + -n, p.2.1, p.2.2 + -(((3 : ℝ) ^ p.1 * p.2.1)⁻¹ • z)) := by
    filter_upwards [Invariance.ae_pos_scale hμ] with p hp
    set q : NoisePoint := (p.1 + -n, p.2.1, p.2.2 + -(((3 : ℝ) ^ p.1 * p.2.1)⁻¹ • z)) with hq
    have h0 : 0 ≤ scale q := mul_nonneg (zpow_nonneg (by norm_num) _) hp.le
    have hs : scale p = r * scale q := by
      simp only [hq, hr, scale]
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      congr 2
      ring
    have hsh : ∀ w : Plane, shellKernel γ φ (z + r • w) p = r ^ γ * shellKernel γ φ w q := by
      intro w
      have hy : q.2.2 = p.2.2 + -((scale p)⁻¹ • z) := rfl
      have e : (scale p)⁻¹ • (z + r • w) - p.2.2 = (scale q)⁻¹ • w - q.2.2 := by
        rw [hy, smul_add, smul_smul, show (scale p)⁻¹ * r = (scale q)⁻¹ by
          rw [hs, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr0.ne', mul_one]]
        abel
      simp only [shellKernel]
      rw [e, hs, Real.mul_rpow hr0.le h0, mul_assoc]
    have e1 := hsh x
    have e2 := hsh 0
    rw [smul_zero, add_zero] at e2
    have h3 : r ^ (-γ) * r ^ γ = 1 := by
      rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
    simp only [streamKernel]
    rw [e1, e2]
    linear_combination (shellKernel γ φ x q - shellKernel γ φ 0 q) * h3
  set T : NoisePoint → NoisePoint := fun p =>
    (p.1 + -n, p.2.1, p.2.2 + -(((3 : ℝ) ^ p.1 * p.2.1)⁻¹ • z)) with hT
  -- the vector of the noise space
  have hmem : MemLp (streamKernel γ φ x) 2 (noiseMeasure μ) := by
    obtain ⟨g, hg, -⟩ := hf.eval x
    exact (Lp.memLp g).ae_eq hg
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  have hAg : A (hmem.toLp _) = r ^ (-γ) • (g1 - g2) := by
    refine Lp.ext ?_
    have e1 : A (hmem.toLp _) =ᵐ[noiseMeasure μ] (hmem.toLp _) ∘ T :=
      Lp.coeFn_compMeasurePreserving _ hS
    filter_upwards [e1, hS.quasiMeasurePreserving.ae hmem.coeFn_toLp, key,
      Lp.coeFn_smul (r ^ (-γ)) (g1 - g2), Lp.coeFn_sub g1 g2, h1, h2] with p a b k c d e f
    rw [a, Function.comp_apply, b, c, Pi.smul_apply, d, Pi.sub_apply, e, f, smul_eq_mul, k]
  filter_upwards [Invariance.isonormal_smul_sub hW (r ^ (-γ)) g1 g2, h1', h2'] with ω a b c
  rw [hAg, a, ← b, ← c]
  rfl

/-- The stream `-ψ`. -/
theorem isStream_neg {φ : Plane → ℝ} {γ : ℝ} {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsStream φ μ γ P ψ) : IsStream φ μ γ P fun ω => -ψ ω := by
  obtain ⟨W, hW, hf⟩ := hψ
  refine ⟨fun g => W (-g), isonormal_comp hW
    (LinearIsometryEquiv.neg ℝ (E := NoiseSpace μ)).toLinearIsometry, ?_, fun x => ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact ((continuous_eval_const x).measurable.comp hf.measurable).neg
  obtain ⟨g, h1, h2⟩ := hf.eval x
  refine ⟨g, h1, ?_⟩
  filter_upwards [hW.neg_ae g, h2] with ω a b
  rw [a, ← b]
  rfl

end PlanarASD.Spread

namespace PlanarASD

/-- **The rebased streams and `-ψ` are streams of the model**, §13.1. -/
theorem StreamRebase.proof : StreamRebase.Stmt :=
  fun _ _ _ _ hμ _ _ _ _ _ _ _ hψ =>
    ⟨fun z n => Spread.isStream_rebase hμ hψ z n, Spread.isStream_neg hψ⟩

end PlanarASD
