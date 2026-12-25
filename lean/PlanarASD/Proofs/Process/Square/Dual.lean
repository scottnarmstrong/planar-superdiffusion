module

public import PlanarASD.Proofs.Process.Square.Basics
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
import PlanarASD.Proofs.PDE.Resolvent.Properties

/-! # Duality: the adjoint of the semigroup belongs to the stream `-ψ`

Proof of `EvolutionDuality.Stmt` (§12.1). The resolvents are
adjoint to each other (`ResolventDuality`), hence so are the Yosida approximations and their
limits. -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD

namespace SquareSemi

variable {U : Set Plane} {ν M M' : ℝ} {ψ ψ' : Plane → ℝ}

/-- Adjoint resolvents generate adjoint semigroups. -/
theorem inner_semigroup (h : Setting U ν ψ M) (h' : Setting U ν ψ' M')
    (hres : ∀ lam F G, ⟪res h lam F, G⟫ = ⟪F, res h' lam G⟫) (t : ℝ≥0) (F G : HU U) :
    ⟪semigroup h t F, G⟫ = ⟪F, semigroup h' t G⟫ := by
  have hA : ∀ lam, star (res h lam) = res h' lam := by
    intro lam
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [real_inner_comm, ← hres, real_inner_comm]
  have hG : ∀ lam, star ((family h).yosidaGenerator lam) = (family h').yosidaGenerator lam := by
    intro lam
    change star ((lam : ℝ) • ((lam : ℝ) • res h lam - ContinuousLinearMap.id ℝ (HU U))) =
      (lam : ℝ) • ((lam : ℝ) • res h' lam - ContinuousLinearMap.id ℝ (HU U))
    have hA' : ContinuousLinearMap.adjoint (res h lam) = res h' lam := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hA]
    simp only [ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ, map_sub, conj_trivial,
      ContinuousLinearMap.adjoint_id, hA']
  have hY : ∀ lam, ⟪(family h).yosidaOperator lam t F, G⟫ =
      ⟪F, (family h').yosidaOperator lam t G⟫ := by
    intro lam
    have e : star ((family h).yosidaOperator lam t) = (family h').yosidaOperator lam t := by
      change star (exp ((t : ℝ) • (family h).yosidaGenerator lam)) =
        exp ((t : ℝ) • (family h').yosidaGenerator lam)
      rw [star_exp, star_smul, star_trivial, hG]
    rw [← e, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have t1 := (family h).tendsto_yosidaSemigroup_naturalShift_apply_generatedSemigroup t F
  have t2 := (family h').tendsto_yosidaSemigroup_naturalShift_apply_generatedSemigroup t G
  refine tendsto_nhds_unique (t1.inner (𝕜 := ℝ) (tendsto_const_nhds (x := G))) ?_
  refine ((tendsto_const_nhds (x := F)).inner (𝕜 := ℝ) t2).congr fun n => ?_
  exact (hY (naturalShift n)).symm

variable {l : ℝ} {z : Plane}

theorem inner_res_dual (h : Setting (openSquare z l) ν ψ M)
    (h' : Setting (openSquare z l) ν (fun x => -ψ x) M') (hψ : Continuous ψ)
    (lam : PositiveShift) (F G : HU (openSquare z l)) :
    ⟪res h lam F, G⟫ = ⟪F, res h' lam G⟫ := by
  have s1 := solution_res h lam (Lp.memLp F)
  have s2 := solution_res h' lam (Lp.memLp G)
  rw [Lp.toLp_coeFn] at s1 s2
  have e := ResolventDuality.proof ν lam l ψ _ _ _ _ z h.pos hψ (Lp.memLp F) (Lp.memLp G) s1 s2
  rw [real_inner_comm, inner_HU (ae_eq_refl _) (ae_eq_refl _),
    inner_HU (ae_eq_refl _) (ae_eq_refl _)]
  exact e

/-- `⟪𝖳_t F, G⟫ = ⟪F, 𝖳'_t G⟫`, where `𝖳'` belongs to `-ψ`. -/
theorem inner_orbit_dual (h : Setting (openSquare z l) ν ψ M)
    (h' : Setting (openSquare z l) ν (fun x => -ψ x) M') (hψ : Continuous ψ)
    (F G : HU (openSquare z l)) (t : ℝ) :
    ⟪orbit h F t, G⟫ = ⟪F, orbit h' G t⟫ :=
  inner_semigroup h h' (inner_res_dual h h' hψ) t.toNNReal F G

end SquareSemi

open SquareSemi

/-- The adjoint of `𝖳_t^Λ` is the semigroup of the stream `-ψ`, §12.1. -/
theorem EvolutionDuality.proof : EvolutionDuality.Stmt := by
  intro ν l ψ f g u v z hν hψ hf hg hu hv t ht
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  set h := setting_square hν hs
  set h' := setting_square hν hs.neg
  obtain ⟨p, hu⟩ := hu
  obtain ⟨q, hv⟩ := hv
  have e := inner_orbit_dual h h' hψ (hf.toLp f) (hg.toLp g) t
  rw [real_inner_comm, inner_HU hg.coeFn_toLp (evolution_eq_orbit h hf hu ht).symm,
    inner_HU hf.coeFn_toLp (evolution_eq_orbit h' hg hv ht).symm] at e
  exact e

end PlanarASD
