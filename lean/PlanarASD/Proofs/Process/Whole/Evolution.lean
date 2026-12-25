module

public import PlanarASD.Defs.Evolution
import PlanarASD.Proofs.PDE.Resolvent.Equation
import PlanarASD.Proofs.PDE.Spaces.Local
import Mathlib.MeasureTheory.Integral.Prod

/-! # Operations on solutions of the evolution equation

Tools for §12.1: sums, multiples, restarts and changes on null sets of solutions in the
sense of `IsDirichletEvolution`. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarASD.Whole

open Resolvent

variable {ν : ℝ} {ψ : Plane → ℝ} {U : Set Plane}

private theorem flux_add_smul (p q : Plane → Plane) (c : ℝ) (x : Plane) :
    flux ν ψ (fun x => p x + c • q x) x = flux ν ψ p x + c • flux ν ψ q x := by
  ext i
  fin_cases i <;> simp [flux, rot] <;> ring

private theorem memLp_uncurry_iff {p : ℝ → Plane → Plane} {T : ℝ} (hm : AEStronglyMeasurable
    (Function.uncurry p) ((volume.restrict (Ioc 0 T)).prod (volume.restrict U))) :
    MemLp (Function.uncurry p) 2 ((volume.restrict (Ioc 0 T)).prod (volume.restrict U)) ↔
      ∫⁻ t in Ioc 0 T, (eLpNorm (p t) 2 (volume.restrict U)) ^ 2 < ⊤ := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp) hm,
    lintegral_prod _ (hm.enorm.pow_const _)]
  refine iff_of_eq (congrArg (· < ⊤) (lintegral_congr_ae ?_))
  filter_upwards [hm.prodMk_left] with t ht
  change AEStronglyMeasurable (p t) _ at ht
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) ht, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp [Function.uncurry]

/-- The gradient is square integrable in time and space. -/
private theorem memLp_grad {f : Plane → ℝ} {u : ℝ → Plane → ℝ} {p : ℝ → Plane → Plane}
    (h : IsEvolution ν ψ U f u p) (T : ℝ) : MemLp (Function.uncurry p) 2
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict U)) := by
  have hle : (volume.restrict (Ioc 0 T)).prod (volume.restrict U) ≤
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict U) :=
    Measure.prod_mono (Measure.restrict_mono (fun _ h => h.1) le_rfl) le_rfl
  have hm := h.gradMeasurable.mono_measure hle
  exact (memLp_uncurry_iff hm).2 (h.gradSq T)

/-- The pairing with a test function is integrable in time. -/
theorem integrable_flux_pairing {f : Plane → ℝ} {u : ℝ → Plane → ℝ} {p : ℝ → Plane → Plane}
    (hU : volume U ≠ ⊤) (hψ : MemLp ψ ∞ (volume.restrict U)) (h : IsEvolution ν ψ U f u p)
    {φ : Plane → ℝ} (hφ : IsTest U φ) (T : ℝ) :
    IntegrableOn (fun s => ∫ x in U, ⟪flux ν ψ (p s) x, ∇ φ x⟫) (Ioc 0 T) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU.lt_top⟩
  have hp := memLp_grad h T
  have h1 : MemLp (fun q : ℝ × Plane => flux ν ψ (p q.1) q.2) 2
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict U)) := by
    have hψ' : MemLp (fun q : ℝ × Plane => ψ q.2) ∞
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict U)) := hψ.comp_snd _
    have hr : MemLp (fun q : ℝ × Plane => rot (p q.1 q.2)) 2
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict U)) :=
      hp.of_le (continuous_rot.comp_aestronglyMeasurable hp.aestronglyMeasurable)
        (ae_of_all _ fun _ => (norm_rot _).le)
    exact (hp.const_smul ν).add (hψ'.smul hr)
  have h2 : MemLp (fun q : ℝ × Plane => ∇ φ q.2) 2
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict U)) :=
    (memLp_gradient_of_isTest hφ 2 (volume.restrict U)).comp_snd _
  exact (integrable_inner_of_memLp h1 h2).integral_prod_left

/-- Changes on null sets of `x`, at every time. -/
theorem evolution_congr {f f' : Plane → ℝ} {u u' : ℝ → Plane → ℝ}
    (h : IsDirichletEvolution ν ψ U f u) (hf : f =ᵐ[volume.restrict U] f')
    (hu : ∀ t, 0 ≤ t → u t =ᵐ[volume.restrict U] u' t) : IsDirichletEvolution ν ψ U f' u' := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun t ht => (hp.memLp t ht).ae_eq (hu t ht), hp.gradMeasurable, ?_, hp.gradSq,
    fun φ hφ t ht => ?_⟩
  · filter_upwards [hp.isH10, ae_restrict_mem measurableSet_Ioi] with t h1 h2
    exact isH10_congr h1 (hu t (le_of_lt h2)) (EventuallyEq.refl _ _)
  · have e1 : ∫ x in U, u' t x * φ x = ∫ x in U, u t x * φ x :=
      integral_congr_ae ((hu t ht).mono fun x hx => by simp only [hx])
    have e2 : ∫ x in U, f' x * φ x = ∫ x in U, f x * φ x :=
      integral_congr_ae (hf.mono fun x hx => by simp only [hx])
    rw [e1, e2]
    exact hp.eqn φ hφ t ht

/-- At time zero the solution is the initial function. -/
theorem evolution_zero (hU : IsOpen U) {f : Plane → ℝ} {u : ℝ → Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (h : IsDirichletEvolution ν ψ U f u) :
    u 0 =ᵐ[volume.restrict U] f := by
  obtain ⟨p, hp⟩ := h
  have m := (hp.memLp 0 le_rfl).sub hf
  have hz : ∀ᵐ x ∂(volume.restrict U), (u 0 - f) x = 0 := by
    rw [ae_restrict_iff' hU.measurableSet]
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict (m.locallyIntegrable one_le_two))
      fun φ h1 h2 h3 => ?_
    have hφ : IsTest U φ := ⟨h1, h2, h3⟩
    have e := hp.eqn φ hφ 0 le_rfl
    rw [Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero] at e
    have mφ := memLp_of_isTest hφ 2 (volume.restrict U)
    have e1 : ∫ x, φ x • (u 0 - f) x = ∫ x in U, (u 0 - f) x * φ x := by
      rw [setIntegral_isTest hφ]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [e1]
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (integrable_mul_of_memLp (hp.memLp 0 le_rfl) mφ)
      (integrable_mul_of_memLp hf mφ), e, sub_self]
  exact hz.mono fun x hx => sub_eq_zero.1 hx

/-- Linear combinations of solutions. -/
theorem evolution_add_smul (hU : volume U ≠ ⊤) (hψ : MemLp ψ ∞ (volume.restrict U))
    {f g : Plane → ℝ} {u v : ℝ → Plane → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) (hu : IsDirichletEvolution ν ψ U f u)
    (hv : IsDirichletEvolution ν ψ U g v) (c : ℝ) :
    IsDirichletEvolution ν ψ U (fun x => f x + c * g x) (fun t x => u t x + c * v t x) := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  refine ⟨fun t x => p t x + c • q t x, fun t ht => (hp.memLp t ht).add
    ((hq.memLp t ht).const_mul c), hp.gradMeasurable.add (hq.gradMeasurable.const_smul c), ?_, ?_,
    fun φ hφ t ht => ?_⟩
  · filter_upwards [hp.isH10, hq.isH10] with t h1 h2
    exact isH10_add h1 (isH10_const_mul h2 c)
  · intro T
    have m : MemLp (Function.uncurry fun t x => p t x + c • q t x) 2
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict U)) :=
      (memLp_grad hp T).add ((memLp_grad hq T).const_smul c)
    exact (memLp_uncurry_iff m.aestronglyMeasurable).1 m
  · have mφ := memLp_of_isTest hφ 2 (volume.restrict U)
    have mg := memLp_gradient_of_isTest hφ 2 (volume.restrict U)
    have e1 {a b : Plane → ℝ} (ha : MemLp a 2 (volume.restrict U))
        (hb : MemLp b 2 (volume.restrict U)) : ∫ x in U, (a x + c * b x) * φ x =
          (∫ x in U, a x * φ x) + c * ∫ x in U, b x * φ x := by
      rw [← integral_const_mul, ← integral_add (integrable_mul_of_memLp ha mφ)
        ((integrable_mul_of_memLp hb mφ).const_mul c)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have e2 : ∫ s in Ioc 0 t, ∫ x in U, ⟪flux ν ψ (fun x => p s x + c • q s x) x, ∇ φ x⟫ =
        (∫ s in Ioc 0 t, ∫ x in U, ⟪flux ν ψ (p s) x, ∇ φ x⟫) +
          c * ∫ s in Ioc 0 t, ∫ x in U, ⟪flux ν ψ (q s) x, ∇ φ x⟫ := by
      rw [← integral_const_mul, ← integral_add (integrable_flux_pairing hU hψ hp hφ t)
        ((integrable_flux_pairing hU hψ hq hφ t).const_mul c)]
      refine integral_congr_ae ?_
      have hsub : Ioc 0 t ⊆ Ioi (0 : ℝ) := fun _ h => h.1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hp.isH10,
        ae_restrict_of_ae_restrict_of_subset hsub hq.isH10] with s h1 h2
      have i1 := integrable_inner_of_memLp (memLp_flux (ν := ν) hψ h1.gradMemLp) mg
      have i2 := integrable_inner_of_memLp (memLp_flux (ν := ν) hψ h2.gradMemLp) mg
      rw [← integral_const_mul, ← integral_add i1 (i2.const_mul c)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [flux_add_smul, inner_add_left, real_inner_smul_left]
    rw [e1 (hp.memLp t ht) (hq.memLp t ht), e1 hf hg, e2, hp.eqn φ hφ t ht, hq.eqn φ hφ t ht]
    ring

/-- The solution restarted at the time `s`. -/
theorem evolution_shift (hU : volume U ≠ ⊤) (hψ : MemLp ψ ∞ (volume.restrict U))
    {f : Plane → ℝ} {u : ℝ → Plane → ℝ} (h : IsDirichletEvolution ν ψ U f u) {s : ℝ}
    (hs : 0 ≤ s) : IsDirichletEvolution ν ψ U (u s) (fun t => u (s + t)) := by
  obtain ⟨p, hp⟩ := h
  have mp : MeasurePreserving (fun t : ℝ => s + t) volume volume := measurePreserving_add_left _ s
  have mr {a : Set ℝ} (ha : MeasurableSet a) : MeasurePreserving (fun t : ℝ => s + t)
      (volume.restrict ((fun t => s + t) ⁻¹' a)) (volume.restrict a) := mp.restrict_preimage ha
  have e0 : (fun t : ℝ => s + t) ⁻¹' Ioi s = Ioi 0 := by simp
  have m0 := mr (a := Ioi s) measurableSet_Ioi
  rw [e0] at m0
  have hsub : Ioi s ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hs
  have key (t : ℝ) (ht : 0 ≤ t) (F : ℝ → ℝ) :
      ∫ r in Ioc 0 t, F (s + r) = ∫ r in Ioc s (s + t), F r := by
    have := mr (a := Ioc s (s + t)) measurableSet_Ioc
    rw [← this.integral_comp (measurableEmbedding_addLeft s)]
    congr 2
    simp
  refine ⟨fun t => p (s + t), fun t ht => hp.memLp _ (add_nonneg hs ht), ?_, ?_, fun T => ?_,
    fun φ hφ t ht => ?_⟩
  · have h1 : AEStronglyMeasurable (Function.uncurry p)
        ((volume.restrict (Ioi s)).prod (volume.restrict U)) :=
      hp.gradMeasurable.mono_measure
        (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    exact h1.comp_measurePreserving
      (m0.prod (MeasurePreserving.id (volume.restrict U)))
  · exact m0.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub hp.isH10)
  · have h1 := mr (a := Ioc s (s + T)) measurableSet_Ioc
    have e : (fun t : ℝ => s + t) ⁻¹' Ioc s (s + T) = Ioc 0 T := by simp
    rw [e] at h1
    rw [h1.lintegral_comp_emb (measurableEmbedding_addLeft s)
      (fun t => eLpNorm (p t) 2 (volume.restrict U) ^ 2)]
    refine lt_of_le_of_lt (lintegral_mono_set ?_) (hp.gradSq (s + T))
    exact Ioc_subset_Ioc_left hs
  · have e1 := hp.eqn φ hφ (s + t) (add_nonneg hs ht)
    have e2 := hp.eqn φ hφ s hs
    have i := integrable_flux_pairing hU hψ hp hφ (s + t)
    have hd : Ioc 0 (s + t) = Ioc 0 s ∪ Ioc s (s + t) :=
      (Ioc_union_Ioc_eq_Ioc hs (by linarith)).symm
    rw [hd, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (i.mono_set (Ioc_subset_Ioc_right (by linarith)))
      (i.mono_set (Ioc_subset_Ioc_left hs))] at e1
    rw [key t ht (fun r => ∫ x in U, ⟪flux ν ψ (p r) x, ∇ φ x⟫), e1, e2]
    ring

/-- The zero solution, for data that vanish almost everywhere. -/
theorem evolution_of_ae_zero {f : Plane → ℝ} (hf : f =ᵐ[volume.restrict U] 0) :
    IsDirichletEvolution ν ψ U f (fun _ _ => 0) := by
  refine evolution_congr (f := fun _ => 0) (u := fun _ _ => 0) ⟨fun _ _ => 0, ?_⟩ hf.symm
    (fun _ _ => EventuallyEq.refl _ _)
  refine ⟨fun _ _ => by simp, aestronglyMeasurable_const, ae_of_all _ fun _ => isH10_zero,
    fun T => by simp, fun φ _ t _ => ?_⟩
  have h0 : rot (0 : Plane) = 0 := by ext i; fin_cases i <;> simp [rot]
  simp [flux, h0]

end PlanarASD.Whole
