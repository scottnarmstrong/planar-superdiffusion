module

public import PlanarASD.Statements.Background.Process.Uniqueness
import PlanarASD.Proofs.PDE.Resolvent.Properties
import PlanarASD.Proofs.PDE.Spaces.Test
import PlanarASD.Proofs.Process.KilledResolvent
import PlanarASD.Proofs.Process.Laplace
import PlanarASD.Proofs.Process.StrongMarkov
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Uniqueness of the diffusion

Proof of `DiffusionUnique.Stmt` (§12.1). The generator fixes the resolvents in the squares,
hence the resolvent in the plane, hence the one-time laws; the Markov property gives the rest.
-/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace PlanarASD

namespace Process

variable {ν : ℝ} {ψ : Plane → ℝ} {P P' : Kernel Plane Path}

/-- Two diffusions have the same resolvents in every square, at every point. -/
private theorem killedResolvent_eq (hν : 0 < ν) (hψ : Continuous ψ) (hP : IsDiffusion ν ψ P)
    (hP' : IsDiffusion ν ψ P') {z : Plane} {l lam : ℝ} (hl : 0 < l) (hlam : 0 < lam)
    {f : Plane → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) (x : Plane) :
    killedResolvent P (openSquare z l) lam f x =
      killedResolvent P' (openSquare z l) lam f x := by
  by_cases hx : x ∈ openSquare z l
  swap
  · rw [killedResolvent_eq_zero_of_notMem (hP.start x) hx,
      killedResolvent_eq_zero_of_notMem (hP'.start x) hx]
  obtain ⟨hc, hs⟩ := hP.generator z l hl lam hlam f hf hb
  obtain ⟨hc', hs'⟩ := hP'.generator z l hl lam hlam f hf hb
  have hae := ResolventUnique.proof ν lam l ψ f _ _ z hν hψ hlam.le hs hs'
  exact Measure.eqOn_open_of_ae_eq hae (Spaces.isOpen_openSquare z l) hc hc' hx

/-- Two diffusions have the same one-time laws. -/
private theorem map_eval_eq (hν : 0 < ν) (hψ : Continuous ψ) (hP : IsDiffusion ν ψ P)
    (hP' : IsDiffusion ν ψ P') (x : Plane) (t : ℝ≥0) :
    (P x).map (fun ω => ω t) = (P' x).map (fun ω => ω t) := by
  have := hP.isMarkovKernel
  have := hP'.isMarkovKernel
  have hev : ∀ s : ℝ≥0, Measurable fun ω : Path => ω s := ContinuousMap.measurable_eval
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hC : ∀ y, |f y| ≤ ‖f‖ := f.norm_coe_le_norm
  rw [integral_map (hev t).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (hev t).aemeasurable f.continuous.aestronglyMeasurable]
  set g : ℝ≥0 → ℝ := fun s => (∫ ω, f (ω s) ∂(P x)) - ∫ ω, f (ω s) ∂(P' x) with hg
  have hgc : Continuous g :=
    (continuous_integral_eval f.continuous hC).sub (continuous_integral_eval f.continuous hC)
  have hgb : ∀ s, |g s| ≤ ‖f‖ + ‖f‖ := fun s =>
    (abs_sub _ _).trans (add_le_add (abs_integral_eval_le hC s) (abs_integral_eval_le hC s))
  have hgm : AEStronglyMeasurable (fun s : ℝ => g s.toNNReal) (volume.restrict (Ioi 0)) :=
    (hgc.comp continuous_real_toNNReal).aestronglyMeasurable
  have hint : ∀ (Q : Kernel Plane Path) [IsMarkovKernel Q] (lam : ℝ), 0 < lam →
      IntegrableOn (fun s : ℝ => Real.exp (-lam * s) * ∫ ω, f (ω s.toNNReal) ∂(Q x)) (Ioi 0) := by
    intro Q _ lam hlam
    exact (integrableOn_exp_neg_mul hlam).mul_bdd (c := ‖f‖)
      (measurable_integral_time f.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun s => abs_integral_eval_le hC _)
  have hres : ∀ lam : ℝ, 0 < lam → freeResolvent P lam f x = freeResolvent P' lam f x := by
    intro lam hlam
    have h := tendsto_killedResolvent (P := P) (x := x) f.continuous.measurable hC hlam
    have h' := tendsto_killedResolvent (P := P') (x := x) f.continuous.measurable hC hlam
    refine tendsto_nhds_unique (h.congr' ?_) h'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact killedResolvent_eq hν hψ hP hP' (Nat.cast_pos.2 hn) hlam f.continuous.measurable
      ⟨_, hC⟩ x
  have hzero : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), g s.toNNReal = 0 := by
    refine ae_eq_zero_of_laplace ?_ fun lam hlam => ?_
    · have h := (integrableOn_exp_neg_mul one_pos).mul_bdd (c := ‖f‖ + ‖f‖) hgm
        (Eventually.of_forall fun s => hgb _)
      refine h.congr (Eventually.of_forall fun s => ?_)
      simp only [neg_mul, one_mul]
    · have hlam0 : 0 < lam := one_pos.trans_le hlam
      simp only [hg, mul_sub]
      rw [integral_sub (hint P lam hlam0) (hint P' lam hlam0)]
      exact sub_eq_zero.2 (hres lam hlam0)
  have heq : EqOn (fun s : ℝ => g s.toNNReal) (fun _ => 0) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq hzero isOpen_Ioi
      (hgc.comp continuous_real_toNNReal).continuousOn continuousOn_const
  have hall : g = fun _ => 0 := by
    refine Continuous.ext_on (s := Ioi (0 : ℝ≥0)) (fun s => ?_) hgc continuous_const fun s _ => ?_
    · rcases eq_or_ne s 0 with rfl | hs
      · rw [closure_Ioi' ⟨(1 : ℝ≥0), one_pos⟩]
        exact self_mem_Ici
      · have h : (0 : ℝ≥0) < s := bot_lt_iff_ne_bot.2 hs
        exact subset_closure h
    · rename_i hs
      have h := heq (show (s : ℝ) ∈ Ioi (0 : ℝ) from NNReal.coe_pos.2 hs)
      simpa only [Real.toNNReal_coe] using h
  exact sub_eq_zero.1 (congrFun hall t)

end Process

open Process

/-- Uniqueness of the diffusion (§12.1). -/
theorem DiffusionUnique.proof : DiffusionUnique.Stmt := by
  intro ν ψ P P' hν hψ hP hP'
  have := hP.isMarkovKernel
  have := hP'.isMarkovKernel
  refine Kernel.ext fun x => ?_
  have hstep : OneStep P' (P x) id := by
    intro v w hvw A hA E hE
    have h := oneStep_of_markov hP.markov x v w hvw A hA E hE
    refine h.trans (lintegral_congr fun ω => ?_)
    have hm : Measurable fun η : Path => η (w - v) := ContinuousMap.measurable_eval _
    have h1 := congrArg (fun μ : Measure Plane => μ E)
      (map_eval_eq hν hψ hP hP' (ω v) (w - v))
    rw [Measure.map_apply hm hE, Measure.map_apply hm hE] at h1
    exact h1
  have h := map_eq_comp_of_oneStep (P := P') (μ := P x) measurable_id hstep
    (oneStep_of_markov hP'.markov)
  have h0 : (P x).map (fun ω : Path => id ω 0) = Measure.dirac x := by
    rw [Measure.map_congr (show (fun ω : Path => id ω 0) =ᵐ[P x] fun _ => x from hP.start x),
      Measure.map_const, measure_univ, one_smul]
  rwa [Measure.map_id, h0, Measure.dirac_bind (Kernel.measurable P')] at h

end PlanarASD
