module

public import PlanarASD.Statements.Crossings.Access
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.Compare.Annulus
import PlanarASD.Proofs.Gauss.Tools.Height

/-! # The density of the thresholds

Proof of `ThresholdDensity.Stmt`, Lemma 6.4. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarASD

open Compare

private theorem volume_preimage_affine (u k : ℝ) (hk : k ≠ 0) (A : Set ℝ) :
    volume ((fun s => u + k * s) ⁻¹' A) = ENNReal.ofReal |k⁻¹| * volume A := by
  have : (fun s => u + k * s) ⁻¹' A = (k * ·) ⁻¹' ((u + ·) ⁻¹' A) := rfl
  rw [this, Real.volume_preimage_mul_left hk, measure_preimage_add]

/-- **Lemma 6.4**. -/
theorem ThresholdDensity.proof : ThresholdDensity.Stmt := by
  intro φ μ _ hφ hμ a b ha hb r R hr hrR
  set b₀ : ℝ := min a (1 - b) with hb₀
  have hb₀0 : 0 < b₀ := lt_min ha (sub_pos.mpr hb)
  obtain ⟨c, hc, hcoord⟩ := IndependentCoordinates.proof φ μ hφ hμ b₀ hb₀0
  obtain ⟨χ, a', ha', hs, hcs, hχ0, hχ1, hnorm⟩ := exists_annulus_cutoff r R hr hrR
  refine ⟨(c * a')⁻¹, by positivity, ?_⟩
  intro γ hγ Ω _ P _ ψ hψ E E' hE hE' hEsub hE'sub σ A hA
  have hγb : γ ∈ Icc b₀ (1 - b₀) :=
    ⟨(min_le_left _ _).trans hγ.1, hγ.2.trans (by linarith [min_le_right a (1 - b)])⟩
  have hγ01 : γ ∈ Icc (0 : ℝ) 1 := ⟨hb₀0.le.trans hγb.1, hγb.2.trans (by linarith)⟩
  set F : Fin 1 → C(Plane, ℝ) := fun _ => a' • χ with hF
  obtain ⟨ν, _, _, hlaw⟩ := hcoord γ hγb 1 1 F le_rfl (fun _ => hs) (fun _ => hcs)
    (fun _ => hnorm γ hγ01) (fun z => by
      refine (ncard_le_ncard (subset_univ _)).trans ?_
      simp)
  have hmap := hlaw Ω P ψ hψ
  have hpath := exists_path_annulus hr hE hE' hEsub hE'sub
  have hK := isCompact_annulus 0 r R
  set T := streamThreshold (annulus 0 r R) E E' σ with hT
  have hTm : Measurable T := (continuous_streamThreshold hK hpath σ).measurable
  have hψm : Measurable ψ := by
    obtain ⟨W, _, hfield⟩ := hψ
    exact hfield.measurable
  set Φ : C(Plane, ℝ) × (Fin 1 → ℝ) → C(Plane, ℝ) :=
    fun q => q.1 + (c / √(1 : ℕ)) • ∑ j, q.2 j • (F j - .const _ (F j 0)) with hΦ
  have hΦm : Measurable Φ := (show Continuous Φ by fun_prop).measurable
  have hshift : ∀ (f : C(Plane, ℝ)) (t : Fin 1 → ℝ),
      T (Φ (f, t)) = T f + (((σ : ℤ) : ℝ) * (c * a')) * t 0 := by
    intro f t
    have h := streamThreshold_add hK hpath σ f (Φ (f, t)) (c * a' * t 0) fun x hx => by
      simp [hΦ, hF, hχ0, hχ1 x hx]
      ring
    rw [hT, h]
    ring
  have hk : ((σ : ℤ) : ℝ) * (c * a') ≠ 0 :=
    mul_ne_zero (abs_ne_zero.1 (by rw [abs_units_cast]; exact one_ne_zero))
      (mul_ne_zero hc.ne' ha'.ne')
  change P (ψ ⁻¹' (T ⁻¹' A)) ≤ _
  rw [← Measure.map_apply hψm (hTm hA), hmap, Measure.map_apply hΦm (hTm hA),
    Measure.prod_apply (hΦm (hTm hA))]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (c * a')⁻¹ * volume A) fun f => ?_).trans
    (by rw [lintegral_const, measure_univ, mul_one])
  have hsec : Prod.mk f ⁻¹' (Φ ⁻¹' (T ⁻¹' A)) =
      (fun t : Fin 1 → ℝ => t 0) ⁻¹'
        ((fun s => T f + (((σ : ℤ) : ℝ) * (c * a')) * s) ⁻¹' A) := by
    ext t
    simp only [mem_preimage, hshift]
  have hAm : MeasurableSet ((fun s => T f + (((σ : ℤ) : ℝ) * (c * a')) * s) ⁻¹' A) :=
    (show Measurable fun s => T f + (((σ : ℤ) : ℝ) * (c * a')) * s by fun_prop) hA
  rw [hsec, (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).measure_preimage
    hAm.nullMeasurableSet]
  refine (Tools.gaussianReal_le_volume _).trans (le_of_eq ?_)
  rw [volume_preimage_affine _ _ hk, abs_inv, abs_mul, abs_units_cast, one_mul,
    abs_of_pos (by positivity : 0 < c * a')]

end PlanarASD
