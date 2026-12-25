module

public import PlanarASD.Proofs.Process.Square.Basics
public import Mathlib.MeasureTheory.Function.LpOrder
import PlanarASD.Proofs.PDE.Resolvent.Properties
import MarkovProcess.Semigroup.PoissonInvariant

/-! # Maximum principle and comparison for the evolution in a square

Proofs of `EvolutionMaximum.Stmt` and `EvolutionComparison.Stmt` (§12.1). The normalized resolvents
preserve the closed convex sets `{0 ≤ g ≤ 1}` and, in the product of the two squares,
`{0 ≤ b, a ≤ b}`; hence so does the semigroup
(`preservesSet_generatedSemigroup_of_scaledOperator`). -/

public section

open MeasureTheory Filter Topology Set MarkovProcess.Semigroup
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD

namespace SquareSemi

variable {U V : Set Plane} {ν M : ℝ} {ψ : Plane → ℝ}

theorem lp_smul_nonneg {μ : Measure Plane} {c : ℝ} (hc : 0 ≤ c) {a : Lp ℝ 2 μ} (ha : 0 ≤ a) :
    0 ≤ c • a := by
  rw [← Lp.coeFn_nonneg] at ha ⊢
  filter_upwards [ha, Lp.coeFn_smul c a] with x h1 h2
  rw [h2]
  exact mul_nonneg hc h1

theorem lp_smul_le_smul {μ : Measure Plane} {c : ℝ} (hc : 0 ≤ c) {a b : Lp ℝ 2 μ} (hab : a ≤ b) :
    c • a ≤ c • b := by
  have := lp_smul_nonneg hc (sub_nonneg.2 hab)
  rwa [smul_sub, sub_nonneg] at this

/-- The resolvent is positivity preserving. -/
theorem res_nonneg (h : Setting U ν ψ M) (hfin : volume U ≠ ⊤) (lam : PositiveShift)
    {g : HU U} (hg : 0 ≤ g) : 0 ≤ res h lam g := by
  have hsol : ∀ w r, IsH10 U w r →
      (lam : ℝ) * (∫ x in U, res h lam g x * w x) +
        ∫ x in U, ⟪flux ν ψ (grad h lam g) x, r x⟫ = ∫ x in U, g x * w x := by
    intro w r hw
    have e := res_eqn h lam g (mk_mem_V hw)
    rw [inner_HU (ae_eq_refl _) hw.memLp.coeFn_toLp,
      ← integral_flux h.stream (ae_eq_refl _) hw.gradMemLp.coeFn_toLp,
      inner_HU (ae_eq_refl _) hw.memLp.coeFn_toLp] at e
    exact e
  exact (Lp.coeFn_nonneg _).1 (Resolvent.nonneg_of_eqn hfin h.pos lam.2.le
    (mem_V.1 (res_mem h lam g)) ((Lp.coeFn_nonneg _).2 hg) hsol)

/-- The set `{0 ≤ g ≤ 1}`. -/
@[expose] def unitSet (U : Set Plane) : Set (HU U) :=
  {g | ∀ᵐ x ∂(volume.restrict U), 0 ≤ g x ∧ g x ≤ 1}

theorem isClosed_unitSet [IsFiniteMeasure (volume.restrict U)] : IsClosed (unitSet U) := by
  set one : HU U := (memLp_const (1 : ℝ)).toLp _ with hone
  have e : unitSet U = {g | 0 ≤ g} ∩ {g | g ≤ one} := by
    ext g
    have h1 : one =ᵐ[volume.restrict U] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
    change (∀ᵐ x ∂(volume.restrict U), 0 ≤ g x ∧ g x ≤ 1) ↔ 0 ≤ g ∧ g ≤ one
    rw [eventually_and, ← Lp.coeFn_le g one]
    refine and_congr (Lp.coeFn_nonneg g) ⟨fun h => ?_, fun h => ?_⟩
    · filter_upwards [h, h1] with x a b
      rwa [b]
    · filter_upwards [h, h1] with x a b
      rwa [b] at a
  rw [e]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_id continuous_const)

theorem convex_unitSet : Convex ℝ (unitSet U) := by
  intro a ha b hb s t hs ht hst
  change ∀ᵐ x ∂(volume.restrict U), _
  filter_upwards [ha, hb, Lp.coeFn_add (s • a) (t • b), Lp.coeFn_smul s a, Lp.coeFn_smul t b]
    with x h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg hs h1.1) (mul_nonneg ht h2.1)
  · exact (add_le_add (mul_le_of_le_one_right hs h1.2) (mul_le_of_le_one_right ht h2.2)).trans
      hst.le

theorem zero_mem_unitSet : (0 : HU U) ∈ unitSet U := by
  change ∀ᵐ x ∂(volume.restrict U), _
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x h
  rw [h, Pi.zero_apply]
  exact ⟨le_rfl, zero_le_one⟩

variable {l : ℝ} {z : Plane}

theorem scaled_mem_unitSet (h : Setting (openSquare z l) ν ψ M) (hψ : Continuous ψ)
    (lam : PositiveShift) {g : HU (openSquare z l)} (hg : g ∈ unitSet (openSquare z l)) :
    (lam : ℝ) • res h lam g ∈ unitSet (openSquare z l) := by
  set g' : Plane → ℝ := fun x => max 0 (min 1 (g x)) with hg'
  have hm : Measurable g' :=
    measurable_const.max (measurable_const.min (Lp.stronglyMeasurable g).measurable)
  have hae : g' =ᵐ[volume.restrict (openSquare z l)] g := by
    filter_upwards [hg] with x hx
    rw [hg']
    dsimp only
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hf : MemLp g' 2 (volume.restrict (openSquare z l)) := (Lp.memLp g).ae_eq hae.symm
  have hF : hf.toLp g' = g := Lp.ext (hf.coeFn_toLp.trans hae)
  have hsol := solution_res h lam hf
  rw [hF] at hsol
  have := ResolventMaximum.proof ν lam l ψ g' _ z h.pos hψ lam.2 hm
    (fun x => le_max_left _ _) (fun x => max_le zero_le_one (min_le_left _ _)) hsol
  change ∀ᵐ x ∂(volume.restrict (openSquare z l)), _
  filter_upwards [this, Lp.coeFn_smul (lam : ℝ) (res h lam g)] with x h1 h2
  rw [h2, Pi.smul_apply, smul_eq_mul]
  exact ⟨mul_nonneg lam.2.le h1.1, h1.2⟩

/-- `0 ≤ g ≤ 1` implies `0 ≤ 𝖳_t g ≤ 1`. -/
theorem semigroup_mem_unitSet (h : Setting (openSquare z l) ν ψ M) (hψ : Continuous ψ)
    (t : ℝ≥0) {g : HU (openSquare z l)} (hg : g ∈ unitSet (openSquare z l)) :
    semigroup h t g ∈ unitSet (openSquare z l) := by
  have := Spaces.isFiniteMeasure_openSquare z l
  exact (family h).preservesSet_generatedSemigroup_of_scaledOperator _ isClosed_unitSet
    convex_unitSet zero_mem_unitSet (fun lam _ hx => scaled_mem_unitSet h hψ lam hx) t hg

/-! ## Comparison of two squares -/

/-- Restriction of an `L²` function to a smaller set. -/
noncomputable def restr (hUV : U ⊆ V) : HU V →L[ℝ] HU U :=
  LinearMap.mkContinuous
    { toFun := fun g => ((Lp.memLp g).mono_measure (Measure.restrict_mono hUV le_rfl)).toLp g
      map_add' := fun a b => by
        have hμ : volume.restrict U ≤ volume.restrict V := Measure.restrict_mono hUV le_rfl
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (a + b)).mono_measure hμ).coeFn_toLp,
          ((Lp.memLp a).mono_measure hμ).coeFn_toLp, ((Lp.memLp b).mono_measure hμ).coeFn_toLp,
          ae_mono hμ (Lp.coeFn_add a b),
          Lp.coeFn_add (((Lp.memLp a).mono_measure hμ).toLp a)
            (((Lp.memLp b).mono_measure hμ).toLp b)] with x h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3]
      map_smul' := fun c a => by
        have hμ : volume.restrict U ≤ volume.restrict V := Measure.restrict_mono hUV le_rfl
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (c • a)).mono_measure hμ).coeFn_toLp,
          ((Lp.memLp a).mono_measure hμ).coeFn_toLp, ae_mono hμ (Lp.coeFn_smul c a),
          Lp.coeFn_smul c (((Lp.memLp a).mono_measure hμ).toLp a)] with x h1 h2 h3 h4
        rw [h1, h3, RingHom.id_apply, h4, Pi.smul_apply, Pi.smul_apply, h2] }
    1 fun g => by
      have hμ : volume.restrict U ≤ volume.restrict V := Measure.restrict_mono hUV le_rfl
      rw [one_mul]
      change ‖((Lp.memLp g).mono_measure hμ).toLp g‖ ≤ ‖g‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_mono_measure _ hμ)

theorem coeFn_restr (hUV : U ⊆ V) (g : HU V) : restr hUV g =ᵐ[volume.restrict U] g :=
  ((Lp.memLp g).mono_measure (Measure.restrict_mono hUV le_rfl)).coeFn_toLp

/-- The product of two contraction semigroups. -/
noncomputable def prodSemigroup {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : StronglyContinuousContractionSemigroup E)
    (T : StronglyContinuousContractionSemigroup F) :
    StronglyContinuousContractionSemigroup (E × F) where
  operator t := (S t).prodMap (T t)
  operator_zero := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp
  operator_add s t := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_
    · exact S.add_apply s t x.1
    · exact T.add_apply s t x.2
  opNorm_le_one t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact max_le_max (S.norm_apply_le t x.1) (T.norm_apply_le t x.2)
  continuous_orbit x := (S.continuous x.1).prodMk (T.continuous x.2)

theorem resolvent_prodSemigroup {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (S : StronglyContinuousContractionSemigroup E)
    (T : StronglyContinuousContractionSemigroup F) (lam : PositiveShift) (x : E × F) :
    (prodSemigroup S T).resolvent lam x = (S.resolvent lam x.1, T.resolvent lam x.2) := by
  rw [StronglyContinuousContractionSemigroup.resolvent_apply,
    StronglyContinuousContractionSemigroup.resolvent_apply,
    StronglyContinuousContractionSemigroup.resolvent_apply]
  have e : (prodSemigroup S T).laplaceIntegrand lam x =
      fun t => (S.laplaceIntegrand lam x.1 t, T.laplaceIntegrand lam x.2 t) := rfl
  rw [e]
  exact integral_pair (S.integrableOn_laplaceIntegrand lam.2 x.1)
    (T.integrableOn_laplaceIntegrand lam.2 x.2)

end SquareSemi

open SquareSemi

/-- `0 ≤ f ≤ 1` implies `0 ≤ u ≤ 1`, §12.1. -/
theorem EvolutionMaximum.proof : EvolutionMaximum.Stmt := by
  intro ν l ψ f u z hν hψ hfm hf01 hu t ht
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  set h := setting_square hν hs
  have := Spaces.isFiniteMeasure_openSquare z l
  have hf : MemLp f 2 (volume.restrict (openSquare z l)) := by
    refine (memLp_const (1 : ℝ)).of_le hfm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hf01 x).1, norm_one]
    exact (hf01 x).2
  have hF : hf.toLp f ∈ unitSet (openSquare z l) := by
    change ∀ᵐ x ∂(volume.restrict (openSquare z l)), _
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    exact hf01 x
  obtain ⟨p, hu⟩ := hu
  filter_upwards [evolution_eq_orbit h hf hu ht, semigroup_mem_unitSet h hψ t.toNNReal hF]
    with x h1 h2
  rw [h1]
  exact h2

/-- For `f ≥ 0` the evolution increases with the square; the analytic side of §12.1. -/
theorem EvolutionComparison.proof : EvolutionComparison.Stmt := by
  intro ν l l' ψ f u v z z' hν hψ hUV hf hf0 hu hv t ht
  obtain ⟨M, hs⟩ := exists_stream hψ z l
  obtain ⟨M', hs'⟩ := exists_stream hψ z' l'
  set h := setting_square hν hs
  set h' := setting_square hν hs'
  set U := openSquare z l
  set V := openSquare z' l'
  have hfU : MemLp f 2 (volume.restrict U) :=
    hf.mono_measure (Measure.restrict_mono hUV le_rfl)
  set C : Set (HU U × HU V) := {x | 0 ≤ x.2 ∧ x.1 ≤ restr hUV x.2} with hC
  have hclosed : IsClosed C := by
    have c1 : IsClosed {x : HU U × HU V | 0 ≤ x.2} :=
      isClosed_le (continuous_const (y := (0 : HU V))) continuous_snd
    have c2 : IsClosed {x : HU U × HU V | x.1 ≤ restr hUV x.2} :=
      isClosed_le continuous_fst ((restr hUV).continuous.comp continuous_snd)
    exact c1.inter c2
  have hconvex : Convex ℝ C := by
    intro a ha b hb r s hr hs0 _
    refine ⟨add_nonneg (lp_smul_nonneg hr ha.1) (lp_smul_nonneg hs0 hb.1), ?_⟩
    change r • a.1 + s • b.1 ≤ restr hUV (r • a.2 + s • b.2)
    rw [map_add, map_smul, map_smul]
    exact add_le_add (lp_smul_le_smul hr ha.2) (lp_smul_le_smul hs0 hb.2)
  have hzero : (0 : HU U × HU V) ∈ C := by
    refine ⟨le_rfl, ?_⟩
    rw [Prod.fst_zero, Prod.snd_zero, map_zero]
  set P := prodSemigroup (semigroup h) (semigroup h') with hP
  have hQ : ∀ lam, PreservesSet (P.toContractiveResolvent.scaledOperator lam) C C := by
    intro lam x hx
    have e : P.toContractiveResolvent.scaledOperator lam x =
        ((lam : ℝ) • res h lam x.1, (lam : ℝ) • res h' lam x.2) := by
      change (lam : ℝ) • P.resolvent lam x = _
      rw [hP, resolvent_prodSemigroup, resolvent_semigroup, resolvent_semigroup, Prod.smul_mk]
    rw [e]
    have hfinU : volume U ≠ ⊤ := Spaces.volume_openSquare_ne_top z l
    have hfinV : volume V ≠ ⊤ := Spaces.volume_openSquare_ne_top z' l'
    refine ⟨lp_smul_nonneg lam.2.le (res_nonneg h' hfinV lam hx.1), ?_⟩
    change (lam : ℝ) • res h lam x.1 ≤ restr hUV ((lam : ℝ) • res h' lam x.2)
    rw [map_smul]
    refine lp_smul_le_smul lam.2.le ?_
    -- first monotonicity in the small square, then comparison of the squares
    have h1 : res h lam x.1 ≤ res h lam (restr hUV x.2) := by
      have := res_nonneg h hfinU lam (sub_nonneg.2 hx.2)
      rwa [map_sub, sub_nonneg] at this
    refine h1.trans ?_
    set g' : Plane → ℝ := fun y => max (x.2 y) 0 with hg'
    have hae : g' =ᵐ[volume.restrict V] x.2 := by
      filter_upwards [(Lp.coeFn_nonneg _).2 hx.1] with y hy
      exact max_eq_left hy
    have hg'V : MemLp g' 2 (volume.restrict V) := (Lp.memLp x.2).ae_eq hae.symm
    have hg'U : MemLp g' 2 (volume.restrict U) :=
      hg'V.mono_measure (Measure.restrict_mono hUV le_rfl)
    have e1 : hg'V.toLp g' = x.2 := Lp.ext (hg'V.coeFn_toLp.trans hae)
    have e2 : hg'U.toLp g' = restr hUV x.2 := by
      have a : g' =ᵐ[volume.restrict U] x.2 := ae_mono (Measure.restrict_mono hUV le_rfl) hae
      exact Lp.ext (hg'U.coeFn_toLp.trans (a.trans (coeFn_restr hUV x.2).symm))
    have s1 := solution_res h lam hg'U
    have s2 := solution_res h' lam hg'V
    rw [e2] at s1
    rw [e1] at s2
    have := ResolventComparison.proof ν lam l l' ψ g' _ _ z z' hν hψ lam.2.le hUV hg'V
      (fun y => le_max_right _ _) s1 s2
    rw [← Lp.coeFn_le]
    filter_upwards [this, coeFn_restr hUV (res h' lam x.2)] with y a b
    rw [b]
    exact a
  have hpres := P.toContractiveResolvent.preservesSet_generatedSemigroup_of_scaledOperator C
    hclosed hconvex hzero hQ t.toNNReal
  rw [P.generatedSemigroup_toContractiveResolvent] at hpres
  have hF : (hfU.toLp f, hf.toLp f) ∈ C := by
    refine ⟨?_, ?_⟩
    · change (0 : HU V) ≤ hf.toLp f
      rw [← Lp.coeFn_nonneg]
      filter_upwards [hf.coeFn_toLp] with y hy
      rw [hy]
      exact hf0 y
    · change hfU.toLp f ≤ restr hUV (hf.toLp f)
      have a : hf.toLp f =ᵐ[volume.restrict U] f :=
        ae_mono (Measure.restrict_mono hUV le_rfl) hf.coeFn_toLp
      exact le_of_eq (Lp.ext (hfU.coeFn_toLp.trans
        (a.symm.trans (coeFn_restr hUV (hf.toLp f)).symm)))
  have h2 : orbit h (hfU.toLp f) t ≤ restr hUV (orbit h' (hf.toLp f) t) := (hpres hF).2
  obtain ⟨p, hu⟩ := hu
  obtain ⟨q, hv⟩ := hv
  filter_upwards [evolution_eq_orbit h hfU hu ht,
    ae_mono (Measure.restrict_mono hUV le_rfl) (evolution_eq_orbit h' hf hv ht),
    (Lp.coeFn_le _ _).2 h2, coeFn_restr hUV (orbit h' (hf.toLp f) t)] with x a b c d
  rw [a, b, ← d]
  exact c

end PlanarASD
