module

public import PlanarASD.Statements.Exits.Density
public import PlanarASD.Proofs.Exits.Decay.Curve
public import PlanarASD.Proofs.Exits.Decay.Local
public import PlanarASD.Proofs.Exits.Decay.Mesh
public import PlanarASD.Proofs.Exits.Decay.Scale
public import PlanarASD.Proofs.Process.Square.Setting
public import PlanarASD.Proofs.Process.Square.Unique
public import PlanarASD.Proofs.Exits.AssemblyDensity
import PlanarASD.Proofs.Inverse.AssemblyBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! `DensityLongAverage.Stmt`: (13.33), proof of Proposition 13.7. -/

public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD.LongAverage

open SquareSemi Decay

/-- The mass of the killed density is at most one. -/
private theorem lintegral_density_le {ν τ : ℝ} {ψ : Plane → ℝ} {P : Kernel Plane Path}
    [IsMarkovKernel P] {U : Set Plane} {x : Plane} {u : ℝ → Plane → ℝ}
    (hu : IsKilledDensity ν ψ P U x u) (hτ : 0 < τ) :
    ∫⁻ y, ENNReal.ofReal (u τ y) ∂(volume.restrict U) ≤ 1 := by
  have h := hu.law τ.toNNReal (Real.toNNReal_pos.2 hτ)
  rw [Real.coe_toNNReal τ hτ.le] at h
  have h1 := congrArg (fun m : Measure Plane => m univ) h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.map_apply (ContinuousMap.measurable_eval _) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ] at h1
  exact (setLIntegral_le_lintegral _ _).trans (h1 ▸ prob_le_one)

variable {t : ℝ} {U : Set Plane} {u : ℝ → Plane → ℝ}

/-- The density on a time interval, as a function of time and position. -/
private theorem aestronglyMeasurable_shift (hU : MeasurableSet U)
    (hc : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ U)) (ht : 0 < t) :
    AEStronglyMeasurable (Function.uncurry fun (τ : ℝ) (y : Plane) => u (t / 2 + τ) y)
      ((volume.restrict (Ioc 0 (t / 2))).prod (volume.restrict U)) := by
  rw [Measure.prod_restrict]
  refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod hU)
  have hg : Continuous fun a : ℝ × Plane => (t / 2 + a.1, a.2) := by fun_prop
  refine hc.comp hg.continuousOn fun a ha => ⟨?_, ha.2⟩
  have : 0 < a.1 := ha.1.1
  exact add_pos (half_pos ht) this

private theorem integrable_shift [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hc : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ U)) (ht : 0 < t)
    (h0 : ∀ τ, 0 < τ → ∀ y, 0 ≤ u τ y)
    (h1 : ∀ τ, 0 < τ → ∫⁻ y, ENNReal.ofReal (u τ y) ∂(volume.restrict U) ≤ 1) :
    Integrable (Function.uncurry fun (τ : ℝ) (y : Plane) => u (t / 2 + τ) y)
      ((volume.restrict (Ioc 0 (t / 2))).prod (volume.restrict U)) := by
  have hm := aestronglyMeasurable_shift hU hc ht
  refine ⟨hm, ?_⟩
  change ∫⁻ a, ‖_‖ₑ ∂_ < ⊤
  rw [lintegral_prod _ hm.enorm]
  have hb : ∀ᵐ τ ∂(volume.restrict (Ioc 0 (t / 2))),
      ∫⁻ y, ‖u (t / 2 + τ) y‖ₑ ∂(volume.restrict U) ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ' : 0 < t / 2 + τ := add_pos (half_pos ht) hτ.1
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (h1 _ hτ')
    exact Real.enorm_of_nonneg (h0 _ hτ' y)
  refine (lintegral_mono_ae hb).trans_lt ?_
  rw [lintegral_one, Measure.restrict_apply_univ]
  exact measure_Ioc_lt_top

/-- The `L²` average of the orbit is the pointwise average of the density. -/
private theorem average_ae {ν M : ℝ} {ψ : Plane → ℝ} (h : Setting U ν ψ M) (F : HU U)
    [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hc : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ U)) (ht : 0 < t)
    (h0 : ∀ τ, 0 < τ → ∀ y, 0 ≤ u τ y)
    (h1 : ∀ τ, 0 < τ → ∫⁻ y, ENNReal.ofReal (u τ y) ∂(volume.restrict U) ≤ 1)
    (horb : ∀ τ, 0 ≤ τ → u (t / 2 + τ) =ᵐ[volume.restrict U] orbit h F τ) :
    (avg h F 0 (t / 2)).1 =ᵐ[volume.restrict U]
        (fun y => (t / 2)⁻¹ * ∫ τ in Ioc 0 (t / 2), u (t / 2 + τ) y) ∧
      ∫ y in U, (t / 2)⁻¹ * ∫ τ in Ioc 0 (t / 2), u (t / 2 + τ) y ≤ 1 := by
  have h2 : 0 < t / 2 := half_pos ht
  have hi := integrable_shift hU hc ht h0 h1
  have hG : Integrable (fun y => (t / 2)⁻¹ * ∫ τ in Ioc 0 (t / 2), u (t / 2 + τ) y)
      (volume.restrict U) := hi.integral_prod_right.const_mul _
  have hw : Integrable (avg h F 0 (t / 2)).1 (volume.restrict U) :=
    (Lp.memLp _).integrable one_le_two
  have hA : ∀ A : Set Plane, MeasurableSet A →
      ∫ y in A, (avg h F 0 (t / 2)).1 y ∂(volume.restrict U) =
        ∫ y in A, (t / 2)⁻¹ * (∫ τ in Ioc 0 (t / 2), u (t / 2 + τ) y)
          ∂(volume.restrict U) := by
    intro A hA
    have hfin : (volume.restrict U) A ≠ ⊤ := measure_ne_top _ _
    set χ : HU U := indicatorConstLp 2 hA hfin (1 : ℝ) with hχ
    have e1 : ∫ y in A, (avg h F 0 (t / 2)).1 y ∂(volume.restrict U) =
        (t / 2)⁻¹ * ∫ τ in Ioc 0 (t / 2), ⟪χ, orbit h F τ⟫ := by
      rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) hA hfin, ← hχ, avg_fst, sub_zero,
        real_inner_smul_right, integral_inner (integrableOn_orbit h F 0 (t / 2))]
    have e2 : ∫ τ in Ioc 0 (t / 2), ⟪χ, orbit h F τ⟫ =
        ∫ τ in Ioc 0 (t / 2), ∫ y in A, u (t / 2 + τ) y ∂(volume.restrict U) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      rw [hχ, L2.inner_indicatorConstLp_one (𝕜 := ℝ) hA hfin]
      refine setIntegral_congr_ae hA ?_
      filter_upwards [horb τ hτ.1.le] with y hy _ using hy.symm
    have hiA : Integrable (Function.uncurry fun (τ : ℝ) (y : Plane) => u (t / 2 + τ) y)
        ((volume.restrict (Ioc 0 (t / 2))).prod ((volume.restrict U).restrict A)) :=
      hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [e1, e2, integral_integral_swap hiA, integral_const_mul]
  refine ⟨Integrable.ae_eq_of_forall_setIntegral_eq _ _ hw hG fun A hA' _ => hA A hA', ?_⟩
  rw [integral_const_mul, ← integral_integral_swap hi]
  have hb : ∀ τ ∈ Ioc 0 (t / 2), ‖∫ y in U, u (t / 2 + τ) y‖ ≤ 1 := by
    intro τ hτ
    have hτ' : 0 < t / 2 + τ := add_pos h2 hτ.1
    rw [Real.norm_of_nonneg (integral_nonneg fun y => h0 _ hτ' y),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => h0 _ hτ' y)]
    · have := ENNReal.toReal_mono ENNReal.one_ne_top (h1 _ hτ')
      simpa using this
    · have hcy : ContinuousOn (u (t / 2 + τ)) U := by
        refine hc.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hτ', hy⟩
      exact hcy.aestronglyMeasurable hU
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (t / 2))
    measure_Ioc_lt_top hb
  rw [one_mul, Real.volume_real_Ioc_of_le h2.le, sub_zero, Real.norm_eq_abs] at h3
  rw [inv_mul_le_iff₀ h2, mul_one]
  exact (le_abs_self _).trans h3

/-- The sum over the mesh squares of the squares of the means of a nonnegative function of mass at
most one, proof of Proposition 13.7. -/
private theorem sq_integral_le_fluct {r l : ℝ} (hl0 : 0 < l) {K : Finset (Fin 2 → ℤ)}
    (hsum : ∀ f : Plane → ℝ, IntegrableOn f (bigSquare r) →
      ∫ x in bigSquare r, f x = ∑ k ∈ K, ∫ x in openSquare (meshCentre l k) l, f x)
    (hK : ∀ k ∈ K, openSquare (meshCentre l k) l ⊆ bigSquare r) {w : Plane → ℝ}
    (hw : MemLp w 2 (volume.restrict (bigSquare r)))
    (hw0 : ∀ᵐ y ∂(volume.restrict (bigSquare r)), 0 ≤ w y)
    (hw1 : ∫ y in bigSquare r, w y ≤ 1) (hwi : IntegrableOn w (bigSquare r)) :
    ∫ y in bigSquare r, w y ^ 2 ≤ (∑ k ∈ K, ∫ y in openSquare (meshCentre l k) l,
      (w y - ⨍ y' in openSquare (meshCentre l k) l, w y') ^ 2) + (l ^ 2)⁻¹ := by
  have hsub : ∀ k ∈ K, volume.restrict (openSquare (meshCentre l k) l) ≤
      volume.restrict (bigSquare r) := fun k hk => Measure.restrict_mono (hK k hk) le_rfl
  have hI0 : ∀ k ∈ K, 0 ≤ ∫ y in openSquare (meshCentre l k) l, w y := fun k hk =>
    integral_nonneg_of_ae (ae_mono (hsub k hk) hw0)
  have hIsum : ∑ k ∈ K, ∫ y in openSquare (meshCentre l k) l, w y ≤ 1 := hsum w hwi ▸ hw1
  have hsq : ∀ k ∈ K, ∫ y in openSquare (meshCentre l k) l, w y ^ 2 =
      (∫ y in openSquare (meshCentre l k) l,
        (w y - ⨍ y' in openSquare (meshCentre l k) l, w y') ^ 2) +
      (l ^ 2)⁻¹ * (∫ y in openSquare (meshCentre l k) l, w y) ^ 2 := by
    intro k hk
    have := InverseAsm.isFiniteMeasure_square (meshCentre l k) hl0
    set S := openSquare (meshCentre l k) l with hS
    have hwS : MemLp w 2 (volume.restrict S) := hw.mono_measure (hsub k hk)
    set m := ⨍ y in S, w y with hm
    have hv : volume.real S = l ^ 2 := InverseAsm.volume_real_openSquare _ hl0
    have hwSi : IntegrableOn w S := hwS.integrable one_le_two
    have hm' : ∫ y in S, w y = l ^ 2 * m := by
      rw [hm, setAverage_eq, hv, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero 2 hl0.ne')]
    have e : ∫ y in S, (w y - m) ^ 2 = (∫ y in S, w y ^ 2) - l ^ 2 * m ^ 2 := by
      have e1 : ∀ y, (w y - m) ^ 2 = w y ^ 2 - 2 * m * w y + m ^ 2 := fun y => by ring
      simp only [e1]
      have i1 : Integrable (fun y => w y ^ 2 - 2 * m * w y) (volume.restrict S) :=
        hwS.integrable_sq.sub (hwSi.const_mul _)
      rw [integral_add i1 (integrable_const _),
        integral_sub hwS.integrable_sq (hwSi.const_mul _), integral_const_mul, hm',
        setIntegral_const, hv, smul_eq_mul]
      ring
    rw [e, hm', mul_pow]
    field_simp
    ring
  rw [hsum _ hw.integrable_sq, Finset.sum_congr rfl hsq, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  refine add_le_add le_rfl (mul_le_of_le_one_right (inv_nonneg.2 (sq_nonneg _)) ?_)
  refine (Finset.sum_sq_le_sq_sum_of_nonneg hI0).trans ?_
  exact pow_le_one₀ (Finset.sum_nonneg hI0) hIsum

end PlanarASD.LongAverage

namespace PlanarASD

open PlanarASD.LongAverage PlanarASD.SquareSemi PlanarASD.Decay

/-- (13.33), proof of Proposition 13.7: the averages over intervals of the length `r^δ t`. -/
theorem DensityLongAverage.proof : DensityLongAverage.Stmt := by
  intro γ hγ α hF hα C₀ δ hC₀ hδ hδ1
  have hC₀0 : 0 < C₀ := one_pos.trans_le hC₀
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ 4 * r ^ δ ≤ 1 ∧ 2 * C₀ * r ^ (4 * δ) ≤ 1 := by
    have hpow : ∀ a C : ℝ, 0 < a → ∀ᶠ r in 𝓝[>] (0 : ℝ), C * r ^ a ≤ 1 := by
      intro a C ha
      have h := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
      rw [Real.zero_rpow ha.ne'] at h
      have h2 := (h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul C
      rw [mul_zero] at h2
      exact h2.eventually (ge_mem_nhds one_pos)
    exact (show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 from
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)).and
      ((hpow δ 4 hδ).and (hpow (4 * δ) (2 * C₀) (by linarith)))
  obtain ⟨u₁, hu₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  refine ⟨81, u₁, by norm_num, hu₁, ?_⟩
  intro r hrt hru ν hν ψ P x u hdata t ht htH s hs
  have hr0 : 0 < r := IsTriadic.pos hrt
  obtain ⟨hr1, hrδ, hr4⟩ := hsub ⟨hr0, hru⟩
  have hν0 : 0 < ν := (Real.rpow_pos_of_pos hr0 _).trans_le hν.1
  have hPm := hdata.isDiffusion.isMarkovKernel
  have hkd := hdata.isKilledDensity
  have ht2 : 0 < t / 2 := half_pos ht
  set U := bigSquare r with hUdef
  have hUo : IsOpen U := InverseAsm.isOpen_openSquare _ _
  have hUm : MeasurableSet U := hUo.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (InverseAsm.isBounded_openSquare _ _).measure_lt_top⟩
  have h1 : ∀ τ, 0 < τ → ∫⁻ y, ENNReal.ofReal (u τ y) ∂(volume.restrict U) ≤ 1 :=
    fun τ hτ => lintegral_density_le hkd hτ
  -- the semigroup of the large square
  obtain ⟨M, hM⟩ := exists_stream (ψ := ψ) (map_continuous ψ) 0 (2 * (r ^ 2)⁻¹)
  have hset : Setting U ν (fun y => -ψ y) M := setting_square hν0 hM.neg
  obtain ⟨p, hp⟩ := hkd.evolution (t / 2) ht2
  have hf : MemLp (u (t / 2)) 2 (volume.restrict U) := by
    have := hp.memLp 0 le_rfl
    simpa only [add_zero] using this
  set F := hf.toLp (u (t / 2)) with hFdef
  have horb : ∀ τ, 0 ≤ τ → u (t / 2 + τ) =ᵐ[volume.restrict U] orbit hset F τ :=
    fun τ hτ => evolution_eq_orbit hset hf hp hτ
  have hFnorm : ‖F‖ ^ 2 = ∫ y in U, u (t / 2) y ^ 2 := sq_norm_HU hf.coeFn_toLp
  set w := avg hset F 0 (t / 2) with hwdef
  have hwV : w ∈ V U := avg_mem hset F le_rfl ht2
  obtain ⟨hwae, hwmass⟩ := average_ae hset F hUm hkd.continuousOn ht hkd.nonneg h1 horb
  set G : Plane → ℝ := fun y => (t / 2)⁻¹ * ∫ τ in Ioc 0 (t / 2), u (t / 2 + τ) y with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y =>
    mul_nonneg (inv_nonneg.2 ht2.le) (setIntegral_nonneg measurableSet_Ioc fun τ hτ =>
      hkd.nonneg _ (add_pos ht2 hτ.1) y)
  have hw0 : ∀ᵐ y ∂(volume.restrict U), 0 ≤ w.1 y := by
    filter_upwards [hwae] with y hy
    rw [hy]
    exact hG0 y
  have hw1 : ∫ y in U, w.1 y ≤ 1 := by
    rw [integral_congr_ae hwae]
    exact hwmass
  -- the choice of `l`
  set H := unitTime γ α r with hH
  have hH0 : 0 < H := unitTime_pos hr0
  have hσ := timeGap_nonneg (α := α) hγ hα
  set X := r ^ (4 * δ) * t with hX
  have hX0 : 0 < X := mul_pos (Real.rpow_pos_of_pos hr0 _) ht
  have hXH : X < H := by
    have h2 : X ≤ r ^ (4 * δ) * (C₀ * H) :=
      mul_le_mul_of_nonneg_left htH (Real.rpow_nonneg hr0.le _)
    have h3 : 2 * (r ^ (4 * δ) * (C₀ * H)) ≤ H := by
      have := mul_le_mul_of_nonneg_right hr4 hH0.le
      linarith
    linarith
  obtain ⟨l, hlt, hl0, hl1, hlo, hhi⟩ := exists_scale hr0 hr1 hσ hX0 hXH
  obtain ⟨K, hK, hsum⟩ := exists_mesh hrt hr1 hlt hl1
  -- the fluctuations
  have hfl := sum_fluct_le hset.stream hdata.relaxes hlt hl1 hK hsum hwV
    fun y hy => form_avg hset F hy le_rfl ht2
  set T := relaxTime γ α r l with hTdef
  have hT0 : 0 < T := relaxTime_pos hr0 hl0
  have hgrad : ν * ‖w.2‖ ^ 2 ≤ ‖F‖ ^ 2 / t := by
    have h2 := sq_norm_avg_snd_le hset F le_rfl ht2
    have h3 := energy_le hset F ht2.le
    rw [sub_zero] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 hν0.le
    rw [mul_left_comm] at h4
    refine h4.trans ((mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 ht2.le)).trans_eq ?_)
    field_simp
  have hsrc : ‖-(t / 2 - 0)⁻¹ • (orbit hset F (t / 2) - orbit hset F 0)‖ ^ 2 ≤
      16 * ‖F‖ ^ 2 / t ^ 2 := by
    have h2 := norm_sub_le (orbit hset F (t / 2)) (orbit hset F 0)
    have h3 : ‖orbit hset F (t / 2) - orbit hset F 0‖ ≤ 2 * ‖F‖ := by
      linarith [norm_orbit_le hset F (t / 2), norm_orbit_le hset F 0]
    rw [sub_zero, neg_smul, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg ht2.le, mul_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2)
      (sq_nonneg _)).trans_eq ?_
    field_simp
    ring
  set L := r ^ (-(δ / 9)) with hLdef
  have hL0 : 0 < L := Real.rpow_pos_of_pos hr0 _
  have hfluct : ∑ k ∈ K, ∫ y in openSquare (meshCentre l k) l,
      (w.1 y - ⨍ y' in openSquare (meshCentre l k) l, w.1 y') ^ 2 ≤
      17 * (L * r ^ (4 * δ)) * ‖F‖ ^ 2 := by
    refine hfl.trans ?_
    have hrX : r ^ (4 * δ) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by linarith)
    have hr40 : 0 ≤ r ^ (4 * δ) := Real.rpow_nonneg hr0.le _
    have hTt : T / t ≤ r ^ (4 * δ) := by
      rw [div_le_iff₀ ht]
      exact hhi
    have h5 : T * (ν * ‖w.2‖ ^ 2) + T ^ 2 *
        ‖-(t / 2 - 0)⁻¹ • (orbit hset F (t / 2) - orbit hset F 0)‖ ^ 2 ≤
        17 * r ^ (4 * δ) * ‖F‖ ^ 2 := by
      have a1 : T * (ν * ‖w.2‖ ^ 2) ≤ r ^ (4 * δ) * ‖F‖ ^ 2 := by
        refine (mul_le_mul_of_nonneg_left hgrad hT0.le).trans ?_
        rw [mul_div_left_comm, mul_comm (‖F‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right hTt (sq_nonneg _)
      have a2 : T ^ 2 * ‖-(t / 2 - 0)⁻¹ • (orbit hset F (t / 2) - orbit hset F 0)‖ ^ 2 ≤
          16 * r ^ (4 * δ) * ‖F‖ ^ 2 := by
        refine (mul_le_mul_of_nonneg_left hsrc (sq_nonneg T)).trans ?_
        have e : T ^ 2 * (16 * ‖F‖ ^ 2 / t ^ 2) = 16 * (T / t) ^ 2 * ‖F‖ ^ 2 := by ring
        rw [e]
        have a3 : (T / t) ^ 2 ≤ r ^ (4 * δ) := by
          refine (pow_le_pow_left₀ (div_nonneg hT0.le ht.le) hTt 2).trans ?_
          rw [sq]
          exact mul_le_of_le_one_right hr40 hrX
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3 (by norm_num))
          (sq_nonneg _)
      linarith
    refine (mul_le_mul_of_nonneg_left h5 hL0.le).trans_eq ?_
    ring
  -- the means
  have hz1 := one_le_walkExponent (α := α) hγ
  set z := walkExponent γ α with hzdef
  have hz0 : 0 < z := one_pos.trans_le hz1
  have hmean : (l ^ 2)⁻¹ ≤ 81 * r ^ (-(8 * δ)) * (H / t) ^ (2 / z) := by
    have h2 : X / 9 ≤ H * l ^ z := hlo.trans (relaxTime_le hl0)
    have hlz : 0 < l ^ z := Real.rpow_pos_of_pos hl0 _
    set Q := 9 * r ^ (-(4 * δ)) * (H / t) with hQ
    have hQ0 : 0 < Q := by
      have := Real.rpow_pos_of_pos hr0 (-(4 * δ))
      positivity
    have h3 : (l ^ z)⁻¹ ≤ Q := by
      have hr4' : 0 < r ^ (4 * δ) := Real.rpow_pos_of_pos hr0 _
      have e : Q = 9 * H / X := by
        rw [hQ, hX, Real.rpow_neg hr0.le]
        field_simp
      rw [e, inv_eq_one_div, div_le_div_iff₀ hlz hX0]
      linarith
    have h4 : (l ^ 2)⁻¹ = ((l ^ z)⁻¹) ^ (2 / z) := by
      rw [Real.inv_rpow hlz.le, ← Real.rpow_mul hl0.le, mul_div_cancel₀ _ hz0.ne',
        Real.rpow_two]
    have h5 : 2 / z ≤ 2 := by
      rw [div_le_iff₀ hz0]
      linarith
    have h6 : 0 ≤ 2 / z := div_nonneg zero_le_two hz0.le
    rw [h4]
    refine (Real.rpow_le_rpow (inv_nonneg.2 hlz.le) h3 h6).trans ?_
    rw [hQ, Real.mul_rpow (by positivity) (div_nonneg hH0.le ht.le),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (Real.rpow_nonneg hr0.le _)
      (by norm_num)) (Real.rpow_nonneg (div_nonneg hH0.le ht.le) _)
    · refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h5).trans_eq ?_
      norm_num
    · refine Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ?_
      have := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 4 * δ by linarith)
      linarith
  have hwsq : ∫ y in U, w.1 y ^ 2 ≤
      17 * (L * r ^ (4 * δ)) * ‖F‖ ^ 2 + 81 * r ^ (-(8 * δ)) * (H / t) ^ (2 / z) :=
    (sq_integral_le_fluct hl0 hsum (fun k hk => (hK k hk).2) (Lp.memLp w.1) hw0
      hw1 ((Lp.memLp w.1).integrable one_le_two)).trans (add_le_add hfluct hmean)
  -- the short average is below the long one
  set h₀ := r ^ δ * t with hh₀
  have hrδ0 : 0 < r ^ δ := Real.rpow_pos_of_pos hr0 _
  have hh₀0 : 0 < h₀ := mul_pos hrδ0 ht
  have hh₀t : h₀ ≤ t / 4 := by
    have := mul_le_mul_of_nonneg_right hrδ ht.le
    rw [hh₀]
    linarith
  have hpt : ∀ᵐ y ∂(volume.restrict U),
      ENNReal.ofReal (timeMean h₀ u s y ^ 2) ≤
        ENNReal.ofReal ((r ^ (-δ) / 2) ^ 2 * w.1 y ^ 2) := by
    filter_upwards [hwae, ae_restrict_mem hUm] with y hy hyU
    refine ENNReal.ofReal_le_ofReal ?_
    have hcont : ContinuousOn (fun τ => u τ y) (Icc (t / 2) t) := by
      refine hkd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ => ?_
      exact ⟨ht2.trans_le hτ.1, hyU⟩
    have hint : IntegrableOn (fun τ => u τ y) (Ioc (t / 2) t) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsubI : Ioc s (s + h₀) ⊆ Ioc (t / 2) t :=
      Ioc_subset_Ioc hs.1 (by linarith [hs.2])
    have hnn : ∀ᵐ τ ∂(volume.restrict (Ioc (t / 2) t)), 0 ≤ u τ y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact hkd.nonneg _ (ht2.trans hτ.1) y
    have hmono : ∫ τ in Ioc s (s + h₀), u τ y ≤ ∫ τ in Ioc (t / 2) t, u τ y :=
      setIntegral_mono_set hint hnn hsubI.eventuallyLE
    have hshift : ∫ τ in Ioc 0 (t / 2), u (t / 2 + τ) y = ∫ τ in Ioc (t / 2) t, u τ y := by
      rw [← intervalIntegral.integral_of_le ht2.le,
        ← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ t),
        intervalIntegral.integral_comp_add_left (fun τ => u τ y), add_zero, add_halves]
    have h0 : 0 ≤ timeMean h₀ u s y := by
      refine mul_nonneg (inv_nonneg.2 hh₀0.le)
        (setIntegral_nonneg measurableSet_Ioc fun τ hτ => hkd.nonneg _ ?_ y)
      linarith [hs.1, hτ.1]
    have hle : timeMean h₀ u s y ≤ r ^ (-δ) / 2 * w.1 y := by
      have e : r ^ (-δ) / 2 * w.1 y = h₀⁻¹ * ∫ τ in Ioc (t / 2) t, u τ y := by
        rw [hy, hG]
        simp only [hshift]
        rw [hh₀, Real.rpow_neg hr0.le]
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hh₀0.le)
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 hle 2
  refine (lintegral_mono_ae hpt).trans ?_
  have hi : Integrable (fun y => (r ^ (-δ) / 2) ^ 2 * w.1 y ^ 2) (volume.restrict U) :=
    (Lp.memLp w.1).integrable_sq.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hFnorm]
  refine (mul_le_mul_of_nonneg_left hwsq (sq_nonneg _)).trans ?_
  have e1 : (r ^ (-δ) / 2) ^ 2 = r ^ (-(2 * δ)) / 4 := by
    rw [div_pow, ← Real.rpow_natCast (r ^ (-δ)), ← Real.rpow_mul hr0.le]
    norm_num
    ring_nf
  have e2 : r ^ (-(2 * δ)) * (L * r ^ (4 * δ)) = r ^ (2 * δ - δ / 9) := by
    rw [hLdef, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    ring_nf
  have e3 : r ^ (-(2 * δ)) * r ^ (-(8 * δ)) = r ^ (-(10 * δ)) := by
    rw [← Real.rpow_add hr0]
    ring_nf
  have n1 : 0 ≤ r ^ (2 * δ - δ / 9) * ‖F‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hr0.le _) (sq_nonneg _)
  have n2 : 0 ≤ r ^ (-(10 * δ)) * (H / t) ^ (2 / z) :=
    mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg (div_nonneg hH0.le ht.le) _)
  calc (r ^ (-δ) / 2) ^ 2 *
        (17 * (L * r ^ (4 * δ)) * ‖F‖ ^ 2 + 81 * r ^ (-(8 * δ)) * (H / t) ^ (2 / z))
      = 17 / 4 * (r ^ (-(2 * δ)) * (L * r ^ (4 * δ)) * ‖F‖ ^ 2) +
          81 / 4 * (r ^ (-(2 * δ)) * r ^ (-(8 * δ)) * (H / t) ^ (2 / z)) := by rw [e1]; ring
    _ = 17 / 4 * (r ^ (2 * δ - δ / 9) * ‖F‖ ^ 2) +
          81 / 4 * (r ^ (-(10 * δ)) * (H / t) ^ (2 / z)) := by rw [e2, e3]
    _ ≤ 81 * (r ^ (2 * δ - δ / 9) * ‖F‖ ^ 2 + r ^ (-(10 * δ)) * (H / t) ^ (2 / z)) := by
        linarith

end PlanarASD
