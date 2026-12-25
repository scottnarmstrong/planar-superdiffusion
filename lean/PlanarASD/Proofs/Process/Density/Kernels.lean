module

public import PlanarASD.Defs.Sobolev
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Densities of two semigroups of kernels in duality

Tool for Proposition 12.4. Let `κ`, `κ'` be semigroups
of sub-Markov kernels on the plane, adjoint to each other with respect to Lebesgue measure, strong
Feller, and bounded from `L²` to `L^∞` (Nash). Then `κ t x` has a density `p t x y` which is jointly
continuous in `(t, x, y)`. No Hölder estimate is used: the composition of two strong Feller kernels
is continuous in total variation. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarASD.Density

/-- Bounded functions have a subsequence that converges weakly against `L¹`: the theorem of Banach
and Alaoglu. -/
private theorem exists_subseq (g : ℕ → Plane → ℝ) (hg : ∀ n, Measurable (g n))
    (hg1 : ∀ n y, |g n y| ≤ 1) : ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ f : Plane → ℝ,
      Integrable f volume → ∃ a : ℝ, Tendsto (fun n => ∫ y, f y * g (ms n) y) atTop (𝓝 a) := by
  have mul_int : ∀ n (f : Plane → ℝ), Integrable f volume →
      Integrable (fun y => f y * g n y) volume := fun n f hf =>
    hf.mul_bdd (hg n).aestronglyMeasurable (ae_of_all _ fun y => by
      simpa only [Real.norm_eq_abs] using hg1 n y)
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have bound : ∀ n (f : Lp ℝ 1 (volume : Measure Plane)), ‖∫ y, f y * g n y‖ ≤ 1 * ‖f‖ := by
    intro n f
    rw [one_mul, L1.norm_eq_integral_norm]
    refine norm_integral_le_of_norm_le (L1.integrable_coeFn f).norm (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      simpa only [Real.norm_eq_abs] using hg1 n y)
  have hex : ∀ n, ∃ Φ : Lp ℝ 1 (volume : Measure Plane) →L[ℝ] ℝ, ‖Φ‖ ≤ 1 ∧
      ∀ f, Φ f = ∫ y, f y * g n y := by
    intro n
    let L : Lp ℝ 1 (volume : Measure Plane) →ₗ[ℝ] ℝ :=
      { toFun := fun f => ∫ y, f y * g n y
        map_add' := fun a b => by
          rw [← integral_add (mul_int n _ (L1.integrable_coeFn a))
            (mul_int n _ (L1.integrable_coeFn b))]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add a b] with y hy
          rw [hy, Pi.add_apply, add_mul]
        map_smul' := fun c a => by
          rw [RingHom.id_apply, ← integral_smul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c a] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc] }
    exact ⟨L.mkContinuous 1 (bound n), L.mkContinuous_norm_le zero_le_one _, fun _ => rfl⟩
  choose Φ hΦ1 hΦ using hex
  have mem : ∀ n, StrongDual.toWeakDual (Φ n) ∈
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 1 volume)) 1) := by
    intro n
    rw [mem_preimage, mem_closedBall_zero_iff]
    exact hΦ1 n
  obtain ⟨F, -, ms, hms, hF⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 1 (volume : Measure Plane)) 0 1 mem
  refine ⟨ms, hms, fun f hf => ⟨F (hf.toL1 f), ?_⟩⟩
  have := ((WeakDual.eval_continuous (hf.toL1 f)).tendsto F).comp hF
  refine this.congr fun n => ?_
  change Φ (ms n) (hf.toL1 f) = _
  rw [hΦ]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL1] with y hy
  rw [hy]

/-- Setwise convergence of measures, tested with bounded measurable functions, is uniform on the
images of bounded functions by a kernel with densities. -/
theorem tendsto_integral_comp {m : ℕ → Measure Plane} {m0 : Measure Plane}
    (hm : ∀ n, m n univ ≤ 1) (hm0 : m0 univ ≤ 1)
    (hc : ∀ h : Plane → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      Tendsto (fun n => ∫ v, h v ∂(m n)) atTop (𝓝 (∫ v, h v ∂m0)))
    (Q : Kernel Plane Plane) (hQ : ∀ v, Q v univ ≤ 1) (hac : ∀ v, Q v ≪ volume)
    (g : ℕ → Plane → ℝ) (hg : ∀ n, Measurable (g n)) (hg1 : ∀ n y, |g n y| ≤ 1) :
    Tendsto (fun n => ∫ v, ∫ y, g n y ∂(Q v) ∂(m n) - ∫ v, ∫ y, g n y ∂(Q v) ∂m0) atTop
      (𝓝 0) := by
  have hQf : ∀ v, IsFiniteMeasure (Q v) := fun v => ⟨(hQ v).trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteKernel Q := ⟨1, ENNReal.one_lt_top, hQ⟩
  have hmf : ∀ n, IsFiniteMeasure (m n) := fun n => ⟨(hm n).trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure m0 := ⟨hm0.trans_lt ENNReal.one_lt_top⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- the densities and the functionals on `L¹`
  set d : Plane → Plane → ℝ := fun v y => ((Q v).rnDeriv volume y).toReal with hd
  have di : ∀ v, Integrable (d v) volume := fun v => Measure.integrable_toReal_rnDeriv
  obtain ⟨ms, hms, hF⟩ := exists_subseq (fun n => g (ns n)) (fun n => hg _) fun n y => hg1 _ y
  refine ⟨ms, ?_⟩
  set k : ℕ → ℕ := fun n => ns (ms n) with hk
  have hk' : Tendsto k atTop atTop := hns.comp hms.tendsto_atTop
  -- the pointwise limit
  set H : ℕ → Plane → ℝ := fun n v => ∫ y, g (k n) y ∂(Q v) with hH
  have Hm : ∀ n, Measurable (H n) := fun n =>
    ((hg (k n)).stronglyMeasurable.integral_kernel (κ := Q)).measurable
  have H1 : ∀ n v, |H n v| ≤ 1 := fun n v => by
    have h := norm_integral_le_of_norm_le_const (μ := Q v) (C := 1) (f := g (k n))
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hg1 (k n) y)
    rw [one_mul] at h
    exact h.trans (ENNReal.toReal_mono ENNReal.one_ne_top (hQ v))
  choose h hh using fun v => hF (d v) (di v)
  have lim : ∀ v, Tendsto (fun n => H n v) atTop (𝓝 (h v)) := fun v => by
    refine (hh v).congr fun n => ?_
    change _ = ∫ y, g (k n) y ∂(Q v)
    rw [← integral_rnDeriv_smul (hac v)]
    rfl
  have hm' : Measurable h := measurable_of_tendsto_metrizable Hm (tendsto_pi_nhds.2 lim)
  have h1 : ∀ v, |h v| ≤ 1 := fun v =>
    le_of_tendsto' ((lim v).abs) fun n => H1 n v
  -- the three parts
  have bi : ∀ (μ : Measure Plane) [IsFiniteMeasure μ] (w : Plane → ℝ), Measurable w → ∀ C : ℝ,
      (∀ v, |w v| ≤ C) → Integrable w μ := fun μ _ w hw C hC =>
    Integrable.of_bound hw.aestronglyMeasurable C (ae_of_all _ fun v => by
      simpa only [Real.norm_eq_abs] using hC v)
  set W : ℕ → Plane → ℝ := fun N v => ⨆ j, |H (N + j) v - h v| with hW
  have le2 : ∀ n v, |H n v - h v| ≤ 2 := fun n v =>
    (abs_sub _ _).trans (by linarith [H1 n v, h1 v])
  have bdd : ∀ N v, BddAbove (range fun j => |H (N + j) v - h v|) := fun N v =>
    ⟨2, by rintro _ ⟨j, rfl⟩; exact le2 _ _⟩
  have Wm : ∀ N, Measurable (W N) := fun N =>
    Measurable.iSup fun j => continuous_abs.measurable.comp ((Hm _).sub hm')
  have W0 : ∀ N v, 0 ≤ W N v := fun N v => Real.iSup_nonneg fun j => abs_nonneg _
  have W2 : ∀ N v, |W N v| ≤ 2 := fun N v => by
    rw [abs_of_nonneg (W0 N v)]
    exact ciSup_le fun j => le2 _ _
  have Wlim : ∀ v, Tendsto (fun N => W N v) atTop (𝓝 0) := fun v => by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (lim v) (ε / 2) (by positivity)
    refine ⟨N, fun M hM => ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (W0 M v)]
    refine lt_of_le_of_lt (ciSup_le fun j => ?_) (half_lt_self hε)
    rw [← Real.dist_eq]
    exact (hN _ (hM.trans (Nat.le_add_right _ _))).le
  have Wint : Tendsto (fun N => ∫ v, W N v ∂m0) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := m0) (F := W) (f := fun _ => (0 : ℝ))
      (fun _ => 2) (fun N => (Wm N).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using W2 N v)
      (ae_of_all _ Wlim)
    simpa using this
  have T1 : Tendsto (fun n => ∫ v, h v ∂(m (k n)) - ∫ v, h v ∂m0) atTop (𝓝 0) := by
    have := ((hc h hm' ⟨1, h1⟩).comp hk').sub_const (∫ v, h v ∂m0)
    simpa only [sub_self, Function.comp_def] using this
  have T3 : Tendsto (fun n => ∫ v, (H n v - h v) ∂m0) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := m0) (F := fun n v => H n v - h v)
      (f := fun _ => (0 : ℝ)) (fun _ => 2) (fun n => ((Hm n).sub hm').aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using le2 n v)
      (ae_of_all _ fun v => by simpa only [sub_self] using (lim v).sub_const (h v))
    simpa using this
  have T2 : Tendsto (fun n => ∫ v, (H n v - h v) ∂(m (k n))) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 Wint (ε / 2) (by positivity)
    have h2 := ((hc (W N) (Wm N) ⟨2, W2 N⟩).comp hk')
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 h2 (ε / 2) (by positivity)
    refine ⟨max N M, fun n hn => ?_⟩
    have a := hN N le_rfl
    have b := hM n ((le_max_right _ _).trans hn)
    rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg (W0 N))] at a
    rw [Function.comp_apply, Real.dist_eq] at b
    rw [dist_zero_right]
    have c : ‖∫ v, (H n v - h v) ∂(m (k n))‖ ≤ ∫ v, W N v ∂(m (k n)) := by
      refine norm_integral_le_of_norm_le (bi _ (W N) (Wm N) 2 (W2 N)) (ae_of_all _ fun v => ?_)
      have e : N + (n - N) = n := Nat.add_sub_cancel' ((le_max_left _ _).trans hn)
      have := le_ciSup (bdd N v) (n - N)
      rwa [e] at this
    exact lt_of_le_of_lt c (by linarith [(abs_lt.1 b).2])
  have sum := (T1.add T2).sub T3
  rw [add_zero, sub_zero] at sum
  refine sum.congr fun n => ?_
  have i1 : Integrable (H n) (m (k n)) := bi _ _ (Hm n) 1 (H1 n)
  have i2 : Integrable (H n) m0 := bi _ _ (Hm n) 1 (H1 n)
  rw [integral_sub i1 (bi _ h hm' 1 h1), integral_sub i2 (bi _ h hm' 1 h1)]
  change _ = ∫ v, H n v ∂(m (k n)) - ∫ v, H n v ∂m0
  ring

/-- The densities of `m n Q` converge in `L¹`. -/
theorem tendsto_integral_abs_sub {m : ℕ → Measure Plane} {m0 : Measure Plane}
    (hm : ∀ n, m n univ ≤ 1) (hm0 : m0 univ ≤ 1)
    (hc : ∀ h : Plane → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      Tendsto (fun n => ∫ v, h v ∂(m n)) atTop (𝓝 (∫ v, h v ∂m0)))
    (Q : Kernel Plane Plane) (hQ : ∀ v, Q v univ ≤ 1) (hac : ∀ v, Q v ≪ volume)
    (d : ℕ → Plane → ℝ) (d0 : Plane → ℝ) (dm : ∀ n, Measurable (d n)) (dm0 : Measurable d0)
    (di : ∀ n, Integrable (d n)) (di0 : Integrable d0)
    (hd : ∀ n (g : Plane → ℝ), Measurable g → (∀ y, |g y| ≤ 1) →
      ∫ y, d n y * g y = ∫ v, ∫ y, g y ∂(Q v) ∂(m n))
    (hd0 : ∀ g : Plane → ℝ, Measurable g → (∀ y, |g y| ≤ 1) →
      ∫ y, d0 y * g y = ∫ v, ∫ y, g y ∂(Q v) ∂m0) :
    Tendsto (fun n => ∫ y, |d n y - d0 y|) atTop (𝓝 0) := by
  set g : ℕ → Plane → ℝ := fun n y => if d0 y ≤ d n y then 1 else -1 with hg
  have gm : ∀ n, Measurable (g n) := fun n =>
    Measurable.ite (measurableSet_le dm0 (dm n)) measurable_const measurable_const
  have g1 : ∀ n y, |g n y| ≤ 1 := fun n y => by
    simp only [hg]
    split <;> simp
  refine (tendsto_integral_comp hm hm0 hc Q hQ hac g gm g1).congr fun n => ?_
  rw [← hd n _ (gm n) (g1 n), ← hd0 _ (gm n) (g1 n),
    ← integral_sub ((di n).mul_bdd (c := 1) (gm n).aestronglyMeasurable (ae_of_all _ fun y => by
        simpa only [Real.norm_eq_abs] using g1 n y))
      (di0.mul_bdd (c := 1) (gm n).aestronglyMeasurable (ae_of_all _ fun y => by
        simpa only [Real.norm_eq_abs] using g1 n y))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hg]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    ring
  · rw [abs_of_neg (sub_neg.2 (not_le.1 h))]
    ring

/-- A semigroup of sub-Markov kernels in the open set `U`, strong Feller, with the bound of Nash
`K / √t` from `L²` to `L^∞`. -/
structure NashSemigroup (U : Set Plane) (κ : ℝ → Kernel Plane Plane) (K : ℝ) : Prop where
  isOpen : IsOpen U
  nonneg : 0 ≤ K
  mass : ∀ t, 0 < t → ∀ x, κ t x univ ≤ 1
  off : ∀ t, 0 < t → ∀ x ∉ U, κ t x = 0
  semigroup : ∀ s t, 0 < s → 0 < t → ∀ x ∈ U, κ (s + t) x = (κ s x).bind (κ t)
  feller : ∀ f : Plane → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
    ContinuousOn (fun q : ℝ × Plane => ∫ y, f y ∂(κ q.1 q.2)) (Ioi 0 ×ˢ U)
  nash : ∀ t, 0 < t → ∀ x ∈ U, ∀ f : Plane → ℝ, Measurable f → (∀ y, 0 ≤ f y) →
    (∃ C, ∀ y, f y ≤ C) → MemLp f 2 volume →
    ∫ y, f y ∂(κ t x) ≤ K / √t * √(∫ y, f y ^ 2)

namespace NashSemigroup

variable {U : Set Plane} {κ κ' : ℝ → Kernel Plane Plane} {K t : ℝ}

/-- The density of `κ t x`, chosen for each `x`. -/
private noncomputable def dens (κ : ℝ → Kernel Plane Plane) (t : ℝ) (x y : Plane) : ℝ :=
  ((κ t x).rnDeriv volume y).toReal

private theorem finite (h : NashSemigroup U κ K) (ht : 0 < t) (x : Plane) :
    IsFiniteMeasure (κ t x) := ⟨(h.mass t ht x).trans_lt ENNReal.one_lt_top⟩

private theorem ac (h : NashSemigroup U κ K) (ht : 0 < t) (x : Plane) : κ t x ≪ volume := by
  have := h.finite ht x
  by_cases hx : x ∈ U
  swap
  · rw [h.off t ht x hx]
    exact Measure.AbsolutelyContinuous.zero _
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hm : MemLp (A.indicator fun _ => (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 hA 1 (Or.inr (by simp [h0]))
  have h1 := h.nash t ht x hx _ (measurable_const.indicator hA)
    (fun y => indicator_nonneg (fun _ _ => zero_le_one) y)
    ⟨1, fun y => indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) y⟩ hm
  have e : ∫ y, (A.indicator fun _ => (1 : ℝ)) y ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    have : ∀ᵐ y ∂(volume : Measure Plane), y ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [this] with y hy
    simp [hy]
  rw [e, Real.sqrt_zero, mul_zero, integral_indicator_const _ hA, smul_eq_mul, mul_one] at h1
  have h2 : (κ t x).real A = 0 := le_antisymm h1 measureReal_nonneg
  exact (measureReal_eq_zero_iff).1 h2

private theorem dens_nonneg (t : ℝ) (x y : Plane) : 0 ≤ dens κ t x y := ENNReal.toReal_nonneg

private theorem dens_measurable (t : ℝ) (x : Plane) : Measurable (dens κ t x) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

private theorem dens_integrable (h : NashSemigroup U κ K) (ht : 0 < t) (x : Plane) :
    Integrable (dens κ t x) volume := by
  have := h.finite ht x
  exact Measure.integrable_toReal_rnDeriv

private theorem integral_dens_mul (h : NashSemigroup U κ K) (ht : 0 < t) (x : Plane)
    (f : Plane → ℝ) : ∫ y, dens κ t x y * f y = ∫ y, f y ∂(κ t x) := by
  have := h.finite ht x
  exact integral_rnDeriv_smul (h.ac ht x)

private theorem withDensity_dens (h : NashSemigroup U κ K) (ht : 0 < t) (x : Plane) :
    volume.withDensity (fun y => ENNReal.ofReal (dens κ t x y)) = κ t x := by
  have := h.finite ht x
  refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ (h.ac ht x))
  filter_upwards [Measure.rnDeriv_lt_top (κ t x) volume] with y hy
  exact ENNReal.ofReal_toReal hy.ne

/-- The densities are in `L²`. -/
private theorem lintegral_dens_sq (h : NashSemigroup U κ K) (ht : 0 < t) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (dens κ t x y ^ 2) ≤ ENNReal.ofReal ((K / √t) ^ 2) := by
  by_cases hx : x ∈ U
  swap
  · have : dens κ t x =ᵐ[volume] 0 := by
      have h0 : κ t x = 0 := h.off t ht x hx
      filter_upwards [Measure.rnDeriv_zero (volume : Measure Plane)] with y hy
      simp [dens, h0, hy]
    rw [lintegral_congr_ae (g := 0) (by
      filter_upwards [this] with y hy
      simp [hy])]
    simp
  set d := dens κ t x with hd
  have dm : Measurable d := dens_measurable t x
  set f : ℕ → Plane → ℝ := fun n =>
    (Metric.ball (0 : Plane) n).indicator fun y => min (d y) n with hf
  have fm : ∀ n, Measurable (f n) := fun n =>
    (dm.min measurable_const).indicator measurableSet_ball
  have f0 : ∀ n y, 0 ≤ f n y := fun n y =>
    indicator_nonneg (fun _ _ => le_min (dens_nonneg _ _ _) (Nat.cast_nonneg _)) y
  have fn : ∀ n y, f n y ≤ n := fun n y =>
    indicator_le' (fun _ _ => min_le_right _ _) (fun _ _ => Nat.cast_nonneg _) y
  have fd : ∀ n y, f n y ≤ d y := fun n y =>
    indicator_le' (fun _ _ => min_le_left _ _) (fun _ _ => dens_nonneg _ _ _) y
  have f2 : ∀ n, MemLp (f n) 2 volume := fun n => by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) n)) :=
      ⟨by simpa using measure_ball_lt_top⟩
    refine (memLp_indicator_iff_restrict measurableSet_ball).2 ?_
    exact MemLp.of_bound (dm.min measurable_const).aestronglyMeasurable n (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (le_min (dens_nonneg _ _ _) (Nat.cast_nonneg _))]
      exact min_le_right _ _)
  have key : ∀ n, ∫ y, f n y ^ 2 ≤ (K / √t) ^ 2 := by
    intro n
    have h1 := h.nash t ht x hx (f n) (fm n) (f0 n) ⟨n, fn n⟩ (f2 n)
    have i2 : Integrable (fun y => f n y ^ 2) volume := (f2 n).integrable_sq
    have i3 : Integrable (fun y => d y * f n y) volume :=
      (h.dens_integrable ht x).mul_bdd (c := n) (fm n).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (f0 n y)]
          exact fn n y)
    have h2 : ∫ y, f n y ^ 2 ≤ ∫ y, f n y ∂(κ t x) := by
      rw [← h.integral_dens_mul ht x]
      refine integral_mono i2 i3 fun y => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (fd n y) (f0 n y)
    have h3 := h2.trans h1
    set I := ∫ y, f n y ^ 2 with hI
    have I0 : 0 ≤ I := integral_nonneg fun y => sq_nonneg _
    have hc : 0 ≤ K / √t := div_nonneg h.nonneg (Real.sqrt_nonneg _)
    have h4 : √I ≤ K / √t := by
      rcases I0.eq_or_lt with h0 | h0
      · rw [← h0, Real.sqrt_zero]
        exact hc
      refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h0)
      rwa [Real.mul_self_sqrt I0]
    calc I = √I ^ 2 := (Real.sq_sqrt I0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  have mono : Monotone fun n y => ENNReal.ofReal (f n y ^ 2) := by
    intro a b hab y
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (f0 a y) ?_ 2)
    have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    simp only [hf]
    by_cases hy : y ∈ Metric.ball (0 : Plane) a
    · rw [indicator_of_mem hy, indicator_of_mem (Metric.ball_subset_ball hab' hy)]
      exact min_le_min le_rfl hab'
    · rw [indicator_of_notMem hy]
      exact f0 b y
  have sup : ∀ y, ⨆ n, ENNReal.ofReal (f n y ^ 2) = ENNReal.ofReal (d y ^ 2) := fun y => by
    refine iSup_eq_of_tendsto (fun a b hab => mono hab y) ?_
    refine (tendsto_const_nhds (x := ENNReal.ofReal (d y ^ 2))).congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max ‖y‖ (d y))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    have h1 : y ∈ Metric.ball (0 : Plane) n := by
      rw [mem_ball_zero_iff]
      exact ((le_max_left _ _).trans_lt hN).trans_le hn'
    simp only [hf]
    rw [indicator_of_mem h1, min_eq_left (((le_max_right _ _).trans hN.le).trans hn')]
  rw [← lintegral_congr sup, lintegral_iSup (fun n => ((fm n).pow_const 2).ennreal_ofReal) mono]
  refine iSup_le fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (f2 n).integrable_sq (ae_of_all _ fun y => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (key n)

private theorem dens_memLp (h : NashSemigroup U κ K) (ht : 0 < t) (x : Plane) :
    MemLp (dens κ t x) 2 volume := by
  refine (memLp_two_iff_integrable_sq (dens_measurable t x).aestronglyMeasurable).2
    ⟨((dens_measurable t x).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)]
  exact (h.lintegral_dens_sq ht x).trans_lt ENNReal.ofReal_lt_top

private theorem integral_dens_sq (h : NashSemigroup U κ K) (ht : 0 < t) (x : Plane) :
    ∫ y, dens κ t x y ^ 2 ≤ (K / √t) ^ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (h.dens_memLp ht x).integrable_sq
      (ae_of_all _ fun y => sq_nonneg _)]
  exact h.lintegral_dens_sq ht x

open scoped Classical in
/-- The density as an element of `L²`. -/
private noncomputable def curve (κ : ℝ → Kernel Plane Plane) (t : ℝ) (x : Plane) :
    Lp ℝ 2 (volume : Measure Plane) :=
  if h : MemLp (dens κ t x) 2 volume then h.toLp _ else 0

private theorem coeFn_curve (h : NashSemigroup U κ K) (ht : 0 < t) (x : Plane) :
    curve κ t x =ᵐ[volume] dens κ t x := by
  rw [curve, dite_eq_left (h.dens_memLp ht x)]
  exact MemLp.coeFn_toLp _

private theorem norm_curve (h : NashSemigroup U κ K) (ht : 0 < t) (x : Plane) :
    ‖curve κ t x‖ ≤ K / √t := by
  have hc : 0 ≤ K / √t := div_nonneg h.nonneg (Real.sqrt_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) hc).1 ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine le_of_eq_of_le (integral_congr_ae ?_) (h.integral_dens_sq ht x)
  filter_upwards [h.coeFn_curve ht x] with y hy
  rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem inner_curve (h : NashSemigroup U κ K) (h' : NashSemigroup U κ' K) (ht : 0 < t)
    (x y : Plane) :
    ⟪curve κ t x, curve κ' t y⟫ = ∫ v, dens κ t x v * dens κ' t y v := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_curve ht x, h'.coeFn_curve ht y] with v a b
  rw [a, b]
  exact mul_comm _ _

/-- The duality for functions. -/
private theorem lintegral_mul
    (dual : ∀ A B : Set Plane, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in B, κ t x A = ∫⁻ y in A, κ' t y B) {f : Plane → ℝ≥0∞} (hf : Measurable f)
    {A : Set Plane} (hA : MeasurableSet A) :
    ∫⁻ v, f v * κ t v A = ∫⁻ y in A, ∫⁻ v, f v ∂(κ' t y) := by
  have e : (volume.restrict A).bind (κ' t) = volume.withDensity (fun v => κ t v A) := by
    ext B hB
    rw [Measure.bind_apply hB (κ' t).measurable.aemeasurable, withDensity_apply _ hB]
    exact (dual A B hA hB).symm
  rw [← Measure.lintegral_bind (κ' t).measurable.aemeasurable hf.aemeasurable, e,
    lintegral_withDensity_eq_lintegral_mul _ ((κ t).measurable_coe hA) hf]
  exact lintegral_congr fun v => mul_comm _ _

private theorem lintegral_dens_mul_dens (h : NashSemigroup U κ K) (h' : NashSemigroup U κ' K)
    (ht : 0 < t) (x y : Plane) :
    ∫⁻ v, ENNReal.ofReal (dens κ t x v) ∂(κ' t y) =
      ENNReal.ofReal (∫ v, dens κ t x v * dens κ' t y v) := by
  have i : Integrable (fun v => dens κ t x v * dens κ' t y v) volume :=
    (h.dens_memLp ht x).integrable_mul (h'.dens_memLp ht y)
  rw [ofReal_integral_eq_lintegral_ofReal i
    (ae_of_all _ fun v => mul_nonneg (dens_nonneg _ _ _) (dens_nonneg _ _ _))]
  conv_lhs => rw [← h'.withDensity_dens ht y]
  rw [lintegral_withDensity_eq_lintegral_mul _ (dens_measurable t y).ennreal_ofReal
    (dens_measurable t x).ennreal_ofReal]
  refine lintegral_congr fun v => ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (dens_nonneg _ _ _), mul_comm]

/-- `κ (2 s) x A` through the densities at time `s`. -/
private theorem apply_two_mul (h : NashSemigroup U κ K) (h' : NashSemigroup U κ' K) (ht : 0 < t)
    (dual : ∀ A B : Set Plane, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in B, κ (t / 2) x A = ∫⁻ y in A, κ' (t / 2) y B) (x : Plane) {A : Set Plane}
    (hA : MeasurableSet A) :
    κ t x A = ∫⁻ y in A, ENNReal.ofReal (∫ v, dens κ (t / 2) x v * dens κ' (t / 2) y v) := by
  have h2 : 0 < t / 2 := by positivity
  by_cases hx : x ∈ U
  swap
  · have h0 : dens κ (t / 2) x =ᵐ[volume] 0 := by
      have e : κ (t / 2) x = 0 := h.off _ h2 x hx
      filter_upwards [Measure.rnDeriv_zero (volume : Measure Plane)] with y hy
      simp [dens, e, hy]
    have e : ∀ y, ∫ v, dens κ (t / 2) x v * dens κ' (t / 2) y v = 0 := fun y =>
      integral_eq_zero_of_ae (by
        filter_upwards [h0] with v hv
        simp [hv])
    simp [h.off t ht x hx, e]
  have s := h.semigroup (t / 2) (t / 2) h2 h2 x hx
  rw [add_halves] at s
  rw [s, Measure.bind_apply hA (κ (t / 2)).measurable.aemeasurable]
  conv_lhs => rw [← h.withDensity_dens h2 x]
  rw [lintegral_withDensity_eq_lintegral_mul _ (dens_measurable _ x).ennreal_ofReal
    ((κ (t / 2)).measurable_coe hA)]
  simp only [Pi.mul_apply]
  rw [lintegral_mul dual (dens_measurable _ x).ennreal_ofReal hA]
  exact lintegral_congr fun y => h.lintegral_dens_mul_dens h' h2 x y

private theorem inner_le (h : NashSemigroup U κ K) (h' : NashSemigroup U κ' K) (ht : 0 < t)
    (x y : Plane) : ⟪curve κ (t / 2) x, curve κ' (t / 2) y⟫ ≤ 2 * K ^ 2 / t := by
  have h2 : 0 < t / 2 := by positivity
  refine (real_inner_le_norm _ _).trans ((mul_le_mul (h.norm_curve h2 x) (h'.norm_curve h2 y)
    (norm_nonneg _) (div_nonneg h.nonneg (Real.sqrt_nonneg _))).trans_eq ?_)
  rw [div_mul_div_comm, Real.mul_self_sqrt h2.le]
  field_simp

/-- The densities are bounded by `2 K² / t`. -/
private theorem dens_le (h : NashSemigroup U κ K) (h' : NashSemigroup U κ' K) (ht : 0 < t)
    (dual : ∀ A B : Set Plane, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in B, κ (t / 2) x A = ∫⁻ y in A, κ' (t / 2) y B) (x : Plane) :
    ∀ᵐ y ∂volume, dens κ t x y ≤ 2 * K ^ 2 / t := by
  have := h.finite ht x
  have h2 : 0 < t / 2 := by positivity
  have le : κ t x ≤ ENNReal.ofReal (2 * K ^ 2 / t) • volume := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [h.apply_two_mul h' ht dual x hA, Measure.smul_apply, smul_eq_mul]
    refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_).trans_eq (setLIntegral_const _ _)
    rw [← h.inner_curve h' h2]
    exact h.inner_le h' ht x y
  have h1 : (κ t x).rnDeriv volume ≤ᵐ[volume] fun _ => ENNReal.ofReal (2 * K ^ 2 / t) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun A hA _ => ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le A).trans (le A)
  filter_upwards [h1] with y hy
  have hc : 0 ≤ 2 * K ^ 2 / t := by positivity
  exact ENNReal.toReal_le_of_le_ofReal hc hy

/-- The densities depend continuously on `(t, x)` in `L²`. -/
private theorem continuousOn_curve (h : NashSemigroup U κ K) (h' : NashSemigroup U κ' K)
    (dual : ∀ t, 0 < t → ∀ A B : Set Plane, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in B, κ t x A = ∫⁻ y in A, κ' t y B) :
    ContinuousOn (fun q : ℝ × Plane => curve κ q.1 q.2) (Ioi 0 ×ˢ U) := by
  rintro ⟨t0, x0⟩ ⟨ht0, hx0⟩
  have ht0' : (0 : ℝ) < t0 := ht0
  refine tendsto_iff_seq_tendsto.2 fun q hq => ?_
  set s : ℝ := t0 / 2 with hs
  have hs0 : 0 < s := by positivity
  have h1 := hq.mono_right nhdsWithin_le_nhds
  have hev : ∀ᶠ n in atTop, q n ∈ Ioi (0 : ℝ) ×ˢ U ∧ s < (q n).1 :=
    (tendsto_nhdsWithin_iff.1 hq).2.and
      ((continuous_fst.tendsto _ |>.comp h1).eventually_const_lt (by
        change s < t0
        rw [hs]; linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  set r : ℕ → ℝ × Plane := fun n => q (n + N) with hr
  have hr1 : ∀ n, (r n).2 ∈ U ∧ s < (r n).1 := fun n =>
    ⟨(hN _ (Nat.le_add_left _ _)).1.2, (hN _ (Nat.le_add_left _ _)).2⟩
  have hrt : ∀ n, 0 < (r n).1 := fun n => hs0.trans (hr1 n).2
  have hr2 : Tendsto r atTop (𝓝 (t0, x0)) := (tendsto_add_atTop_iff_nat N).2 h1
  change Tendsto (fun n => curve κ (r n).1 (r n).2) atTop (𝓝 (curve κ t0 x0))
  -- convergence in `L¹`
  have L1 : Tendsto (fun n => ∫ y, |dens κ (r n).1 (r n).2 y - dens κ t0 x0 y|) atTop (𝓝 0) := by
    have hrs : ∀ n, 0 < (r n).1 - s := fun n => sub_pos.2 (hr1 n).2
    have h0s : 0 < t0 - s := by rw [hs]; linarith
    have pt : Tendsto (fun n => ((r n).1 - s, (r n).2)) atTop
        (𝓝[Ioi 0 ×ˢ U] (t0 - s, x0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨hrs n, (hr1 n).1⟩⟩
      exact ((continuous_fst.tendsto _ |>.comp hr2).sub_const s).prodMk_nhds
        (continuous_snd.tendsto _ |>.comp hr2)
    have comp : ∀ (a : ℝ) (x : Plane), 0 < a - s → x ∈ U → ∀ g : Plane → ℝ, Measurable g →
        (∀ y, |g y| ≤ 1) →
        ∫ y, dens κ a x y * g y = ∫ v, ∫ y, g y ∂(κ s v) ∂(κ (a - s) x) := by
      intro a x ha hx g hg hg1
      have ha' : 0 < a := by linarith
      have := h.finite ha' x
      have semi := h.semigroup (a - s) s ha hs0 x hx
      rw [sub_add_cancel] at semi
      have : IsFiniteMeasure ((κ (a - s) x).bind (κ s)) := by rw [← semi]; infer_instance
      rw [h.integral_dens_mul ha', semi]
      have gi : Integrable g ((κ s ∘ₖ Kernel.const Unit (κ (a - s) x)) ()) := by
        rw [Kernel.comp_apply, Kernel.const_apply]
        exact Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun y => by
          simpa only [Real.norm_eq_abs] using hg1 y)
      have e := Kernel.integral_comp gi
      rwa [Kernel.comp_apply, Kernel.const_apply] at e
    refine tendsto_integral_abs_sub (m := fun n => κ ((r n).1 - s) (r n).2)
      (m0 := κ (t0 - s) x0) (fun n => h.mass _ (hrs n) _) (h.mass _ h0s _)
      (fun f hf hfb => (h.feller f hf hfb (t0 - s, x0) ⟨h0s, hx0⟩).tendsto.comp pt)
      (κ s) (h.mass s hs0) (h.ac hs0) _ _ (fun n => dens_measurable _ _) (dens_measurable _ _)
      (fun n => h.dens_integrable (hrt n) _) (h.dens_integrable ht0' _)
      (fun n g hg hg1 => comp _ _ (hrs n) (hr1 n).1 g hg hg1)
      (fun g hg hg1 => comp _ _ h0s hx0 g hg hg1)
  -- convergence in `L²`
  have bound : ∀ a : ℝ, 0 < a → ∀ x, ∀ᵐ y ∂volume, dens κ a x y ≤ 2 * K ^ 2 / a :=
    fun a ha x => h.dens_le h' ha (dual _ (by positivity)) x
  have M : Tendsto (fun n => 2 * K ^ 2 / (r n).1 + 2 * K ^ 2 / t0) atTop
      (𝓝 (2 * K ^ 2 / t0 + 2 * K ^ 2 / t0)) :=
    (tendsto_const_nhds.div (continuous_fst.tendsto _ |>.comp hr2) ht0'.ne').add_const _
  have prod := M.mul L1
  rw [mul_zero] at prod
  have sq : Tendsto (fun n => ‖curve κ (r n).1 (r n).2 - curve κ t0 x0‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) prod
    have a1 := h.dens_integrable (hrt n) (r n).2
    have a2 := h.dens_integrable ht0' x0
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => real_inner_self_nonneg)
      ((a1.sub a2).abs.const_mul _) ?_
    filter_upwards [Lp.coeFn_sub (curve κ (r n).1 (r n).2) (curve κ t0 x0),
      h.coeFn_curve (hrt n) (r n).2, h.coeFn_curve ht0' x0, bound _ (hrt n) (r n).2,
      bound _ ht0' x0] with y e1 e2 e3 b1 b2
    rw [e1, Pi.sub_apply, e2, e3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact abs_le.2 ⟨by linarith [dens_nonneg (κ := κ) (r n).1 (r n).2 y],
      by linarith [dens_nonneg (κ := κ) t0 x0 y]⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have := sq.sqrt
  rw [Real.sqrt_zero] at this
  exact this.congr fun n => Real.sqrt_sq (norm_nonneg _)

/-- **The densities.** -/
theorem exists_density (h : NashSemigroup U κ K) (h' : NashSemigroup U κ' K)
    (dual : ∀ t, 0 < t → ∀ A B : Set Plane, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in B, κ t x A = ∫⁻ y in A, κ' t y B) :
    ∃ p : ℝ → Plane → Plane → ℝ,
      ContinuousOn (fun q : ℝ × Plane × Plane => p q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (U ×ˢ U)) ∧
      (∀ t, 0 < t → ∀ x y, 0 ≤ p t x y ∧ p t x y ≤ 2 * K ^ 2 / t) ∧
      (∀ t, 0 < t → ∀ x y, x ∉ U ∨ y ∉ U → p t x y = 0) ∧
      (∀ t, 0 < t → ∀ x, κ t x = volume.withDensity (fun y => ENNReal.ofReal (p t x y))) ∧
      ∀ t, 0 < t → ∀ y, κ' t y = volume.withDensity (fun x => ENNReal.ofReal (p t x y)) := by
  set p : ℝ → Plane → Plane → ℝ := fun t x y => ⟪curve κ (t / 2) x, curve κ' (t / 2) y⟫ with hp
  have dual' : ∀ t, 0 < t → ∀ A B : Set Plane, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in B, κ' t x A = ∫⁻ y in A, κ t y B := fun t ht A B hA hB =>
    (dual t ht B A hB hA).symm
  have cont : ContinuousOn (fun q : ℝ × Plane × Plane => p q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ (U ×ˢ U)) := by
    refine ContinuousOn.inner
      ((continuousOn_curve h h' dual).comp (f := fun q : ℝ × Plane × Plane => (q.1 / 2, q.2.1))
        (by fun_prop) fun q hq => ⟨half_pos (show (0 : ℝ) < q.1 from hq.1), hq.2.1⟩)
      ((continuousOn_curve h' h dual').comp (f := fun q : ℝ × Plane × Plane => (q.1 / 2, q.2.2))
        (by fun_prop) fun q hq => ⟨half_pos (show (0 : ℝ) < q.1 from hq.1), hq.2.2⟩)
  -- one side; the other follows from the symmetry
  have side : ∀ {κ κ' : ℝ → Kernel Plane Plane}, NashSemigroup U κ K → NashSemigroup U κ' K →
      (∀ t, 0 < t → ∀ A B : Set Plane, MeasurableSet A → MeasurableSet B →
        ∫⁻ x in B, κ t x A = ∫⁻ y in A, κ' t y B) →
      ∀ t, 0 < t → ∀ x, κ t x = volume.withDensity
        (fun y => ENNReal.ofReal ⟪curve κ (t / 2) x, curve κ' (t / 2) y⟫) := by
    intro κ κ' h h' dual t ht x
    have h2 : 0 < t / 2 := by positivity
    ext A hA
    rw [withDensity_apply _ hA, h.apply_two_mul h' ht (dual _ h2) x hA]
    simp only [h.inner_curve h' h2]
  have off : ∀ t, 0 < t → ∀ x y, x ∉ U ∨ y ∉ U → p t x y = 0 := by
    intro t ht x y hxy
    have h2 : 0 < t / 2 := by positivity
    have zero : ∀ {κ : ℝ → Kernel Plane Plane}, NashSemigroup U κ K → ∀ x ∉ U,
        curve κ (t / 2) x = 0 := by
      intro κ h x hx
      refine norm_le_zero_iff.1 ((sq_le_sq₀ (norm_nonneg _) le_rfl).1 ?_ |>.trans le_rfl)
      rw [← real_inner_self_eq_norm_sq, h.inner_curve h h2]
      have e : κ (t / 2) x = 0 := h.off _ h2 x hx
      refine le_of_eq (by
        rw [zero_pow two_ne_zero]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Measure.rnDeriv_zero (volume : Measure Plane)] with v hv
        simp [dens, e, hv])
    rcases hxy with hx | hy
    · simp only [hp, zero h x hx, inner_zero_left]
    · simp only [hp, zero h' y hy, inner_zero_right]
  refine ⟨p, cont, fun t ht x y => ⟨?_, h.inner_le h' ht x y⟩, off, side h h' dual,
    fun t ht y => ?_⟩
  · have h2 : 0 < t / 2 := by positivity
    simp only [hp, h.inner_curve h' h2]
    exact integral_nonneg fun v => mul_nonneg (dens_nonneg _ _ _) (dens_nonneg _ _ _)
  · rw [side h' h dual' t ht y]
    simp only [hp, real_inner_comm]

end NashSemigroup

/-- The equation of Chapman and Kolmogorov at every point. -/
theorem chapman_kolmogorov {U : Set Plane} (hU : IsOpen U) {κ : ℝ → Kernel Plane Plane} {M : ℝ}
    {p : ℝ → Plane → Plane → ℝ} (mass : ∀ t, 0 < t → ∀ x, κ t x univ ≤ 1)
    (semigroup : ∀ s t, 0 < s → 0 < t → ∀ x ∈ U, κ (s + t) x = (κ s x).bind (κ t))
    (cont : ContinuousOn (fun q : ℝ × Plane × Plane => p q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (U ×ˢ U)))
    (bound : ∀ t, 0 < t → ∀ x y, 0 ≤ p t x y ∧ p t x y ≤ M / t)
    (off : ∀ t, 0 < t → ∀ x y, x ∉ U ∨ y ∉ U → p t x y = 0)
    (law : ∀ t, 0 < t → ∀ x, κ t x = volume.withDensity (fun y => ENNReal.ofReal (p t x y)))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) :
    p (s + t) x y = ∫ v, p s x v * p t v y := by
  -- measurability
  have meas : ∀ t, 0 < t → Measurable fun q : Plane × Plane => p t q.1 q.2 := by
    intro t ht
    have c : ContinuousOn (fun q : Plane × Plane => p t q.1 q.2) (U ×ˢ U) :=
      cont.comp (f := fun q : Plane × Plane => (t, q.1, q.2)) (by fun_prop) fun q hq => ⟨ht, hq⟩
    have e : (fun q : Plane × Plane => p t q.1 q.2) =
        (U ×ˢ U).indicator fun q => p t q.1 q.2 := by
      funext q
      by_cases hq : q ∈ U ×ˢ U
      · rw [indicator_of_mem hq]
      · rw [indicator_of_notMem hq]
        exact off t ht _ _ (not_and_or.1 hq)
    classical
    rw [e, ← piecewise_eq_indicator]
    exact c.measurable_piecewise continuousOn_const (hU.prod hU).measurableSet
  have m1 : ∀ t, 0 < t → ∀ x, Measurable fun y => p t x y := fun t ht x =>
    (meas t ht).comp (measurable_const.prodMk measurable_id)
  have m2 : ∀ t, 0 < t → ∀ y, Measurable fun x => p t x y := fun t ht y =>
    (meas t ht).comp (measurable_id.prodMk measurable_const)
  -- the densities are integrable
  have int : Integrable (fun v => p s x v) volume := by
    refine ⟨(m1 s hs x).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => (bound s hs x v).1)]
    refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
    have h := mass s hs x
    rwa [law s hs x, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have dom : ∀ y v, ‖p s x v * p t v y‖ ≤ M / t * p s x v := fun y v => by
    rw [Real.norm_of_nonneg (mul_nonneg (bound s hs x v).1 (bound t ht v y).1), mul_comm (M / t)]
    exact mul_le_mul_of_nonneg_left (bound t ht v y).2 (bound s hs x v).1
  have mi : ∀ y, AEStronglyMeasurable (fun v => p s x v * p t v y) volume := fun y =>
    ((m1 s hs x).mul (m2 t ht y)).aestronglyMeasurable
  have i : ∀ y, Integrable (fun v => p s x v * p t v y) volume := fun y =>
    (int.const_mul (M / t)).mono' (mi y) (ae_of_all _ (dom y))
  -- the right side is continuous
  have rc : ContinuousOn (fun y => ∫ v, p s x v * p t v y) U := by
    refine continuousOn_of_dominated (bound := fun v => M / t * p s x v) (fun y _ => mi y)
      (fun y _ => ae_of_all _ (dom y)) (int.const_mul _) (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ U
    · exact continuousOn_const.mul (cont.comp (f := fun y : Plane => (t, v, y)) (by fun_prop)
        fun y hy => ⟨ht, hv, hy⟩)
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun y _ => ?_
      rw [off t ht v y (Or.inl hv), mul_zero]
  have lc : ContinuousOn (fun y => p (s + t) x y) U :=
    cont.comp (f := fun y : Plane => (s + t, x, y)) (by fun_prop)
      fun y hy => ⟨add_pos hs ht, hx, hy⟩
  -- equality almost everywhere
  have r0 : ∀ y, 0 ≤ ∫ v, p s x v * p t v y := fun y =>
    integral_nonneg fun v => mul_nonneg (bound s hs x v).1 (bound t ht v y).1
  have e : (fun y => ENNReal.ofReal (p (s + t) x y)) =ᵐ[volume]
      fun y => ENNReal.ofReal (∫ v, p s x v * p t v y) := by
    have mr : Measurable fun y => ∫ v, p s x v * p t v y := by
      refine (StronglyMeasurable.integral_prod_left (f := fun v y => p s x v * p t v y)
        (μ := volume) ?_).measurable
      exact (((m1 s hs x).comp measurable_fst).mul (meas t ht)).stronglyMeasurable
    refine (withDensity_eq_iff_of_sigmaFinite (m1 _ (add_pos hs ht) x).ennreal_ofReal.aemeasurable
      mr.ennreal_ofReal.aemeasurable).1 ?_
    rw [← law _ (add_pos hs ht) x, semigroup s t hs ht x hx]
    ext A hA
    rw [Measure.bind_apply hA (κ t).measurable.aemeasurable, law s hs x,
      lintegral_withDensity_eq_lintegral_mul _ (m1 s hs x).ennreal_ofReal
        ((κ t).measurable_coe hA), withDensity_apply _ hA]
    simp only [Pi.mul_apply, law t ht, withDensity_apply _ hA]
    calc ∫⁻ v, ENNReal.ofReal (p s x v) * ∫⁻ y in A, ENNReal.ofReal (p t v y)
        = ∫⁻ v, ∫⁻ y in A, ENNReal.ofReal (p s x v) * ENNReal.ofReal (p t v y) :=
          lintegral_congr fun v => (lintegral_const_mul _ (m1 t ht v).ennreal_ofReal).symm
      _ = ∫⁻ y in A, ∫⁻ v, ENNReal.ofReal (p s x v) * ENNReal.ofReal (p t v y) := by
          refine lintegral_lintegral_swap ?_
          exact ((((m1 s hs x).comp measurable_fst).ennreal_ofReal).mul
            (meas t ht).ennreal_ofReal).aemeasurable
      _ = ∫⁻ y in A, ENNReal.ofReal (∫ v, p s x v * p t v y) := by
          refine lintegral_congr fun y => ?_
          rw [ofReal_integral_eq_lintegral_ofReal (i y)
            (ae_of_all _ fun v => mul_nonneg (bound s hs x v).1 (bound t ht v y).1)]
          exact lintegral_congr fun v => (ENNReal.ofReal_mul (bound s hs x v).1).symm
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae ?_) hU lc rc hy
  filter_upwards [e] with y hy
  exact (ENNReal.ofReal_eq_ofReal_iff (bound _ (add_pos hs ht) x y).1 (r0 y)).1 hy

end PlanarASD.Density
