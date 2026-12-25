module

public import PlanarASD.Statements.Background.Gauss.Noise
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.SubGaussian
import PlanarASD.Proofs.Gauss.Product.Core
import PlanarASD.Proofs.Gauss.Product.Law
import PlanarASD.Proofs.Gauss.Product.Reduction

/-! # Concentration

Proof of `Concentration.Stmt`, the first part of Lemma 4.8. First
`E exp (c F) ≤ exp (c² σ² / 2 + c E F)` for bounded `F`, from the
finite-dimensional case; then truncation, as in the proof of Lemma 4.8. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace PlanarASD

namespace GaussProduct

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {P : Measure Ω} {W : H → Ω → ℝ}

private theorem exp_sub_le {x y c B : ℝ} (hx : |x| ≤ B) :
    Real.exp (c * x) ≤ Real.exp (c * y) + |c| * Real.exp (|c| * B) * |x - y| := by
  have h1 := Real.add_one_le_exp (c * y - c * x)
  have h2 : Real.exp (c * x) ≤ Real.exp (|c| * B) := by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h3 : Real.exp (c * x) * (c * y - c * x + 1) ≤ Real.exp (c * y) := by
    calc _ ≤ Real.exp (c * x) * Real.exp (c * y - c * x) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (c * x) * (c * x - c * y) ≤ Real.exp (|c| * B) * (|c| * |x - y|) := by
    refine mul_le_mul_of_nonneg h2 ?_ (Real.exp_pos _).le (by positivity)
    rw [← abs_mul, mul_sub]; exact le_abs_self _
  linarith

/-- The exponential moment of a bounded function, with the constant of the paper. -/
theorem exp_moment_bounded (hW : IsIsonormal W P) {F : (H → ℝ) → ℝ} (hF : Measurable F) {σ : ℝ}
    (hσ : 0 ≤ σ)
    (hlip : ∀ h : H, ∀ᵐ ω ∂P, |F (noiseShift h fun g => W g ω) - F fun g => W g ω| ≤ σ * ‖h‖)
    {B : ℝ} (hB : ∀ w, |F w| ≤ B) (c : ℝ) :
    ∫ ω, Real.exp (c * F fun g => W g ω) ∂P ≤
      Real.exp (c ^ 2 * σ ^ 2 / 2) * Real.exp (c * ∫ ω, F (fun g => W g ω) ∂P) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  set m := ∫ ω, F (fun g => W g ω) ∂P with hm
  set L := |c| * Real.exp (|c| * B) with hL
  have key : ∀ ε : ℝ, 0 < ε → ∫ ω, Real.exp (c * F fun g => W g ω) ∂P ≤
      Real.exp (c ^ 2 * σ ^ 2 / 2) * Real.exp (c * m + |c| * ε) + L * ε := by
    intro ε hε
    obtain ⟨n, e, g, K, a, he, g1, g2, g3, g4⟩ := exists_model hW hF hσ hlip hB hε
    have mz : Measurable fun ω (i : Fin n) => W (e i) ω :=
      measurable_pi_iff.2 fun i => hW.measurable _
    have mr : Measurable fun (v : H → ℝ) (i : Fin n) => v (e i) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    have el : (pathLaw W P).map (fun v i => v (e i)) = P.map fun ω i => W (e i) ω := by
      rw [pathLaw, Measure.map_map mr hW.path_measurable]; rfl
    have tr : ∀ f : (Fin n → ℝ) → ℝ, Measurable f →
        ∫ v, f v ∂((pathLaw W P).map fun v i => v (e i)) = ∫ ω, f (fun i => W (e i) ω) ∂P :=
      fun f hf => by rw [el, integral_map mz.aemeasurable hf.aestronglyMeasurable]
    have core := exp_core ((stepLaw hW).map e) g1 g2 (fun α => by
      rw [tr _ ((Finset.measurable_fun_sum _ fun k _ =>
        (measurable_pi_apply k).const_mul _).pow_const 2), integral_sum_sq hW Finset.univ α e,
        ← real_inner_self_eq_norm_sq, he.inner_sum]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => by simp [sq])) c
    rw [tr (fun v => Real.exp (c * g v)) (Real.measurable_exp.comp (g1.meas.const_mul c)),
      tr _ g1.meas] at core
    have mX : Measurable fun ω => F fun g => W g ω := hF.comp hW.path_measurable
    have mY : Measurable fun ω => g fun i => W (e i) ω := g1.meas.comp mz
    have bd : ∀ {f : Ω → ℝ} {C : ℝ}, Measurable f → (∀ ω, |f ω| ≤ C) → Integrable f P :=
      fun hf hC => Integrable.of_bound hf.aestronglyMeasurable _ (ae_of_all _ hC)
    have bexp : ∀ {x : ℝ}, |x| ≤ B → |Real.exp (c * x)| ≤ Real.exp (|c| * B) := fun {x} hx => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have iX := bd mX fun ω => hB _
    have iY := bd mY fun ω => g3 _
    have iD := (iX.sub iY).abs
    have ieX := bd (Real.measurable_exp.comp (mX.const_mul c)) fun ω => bexp (hB _)
    have ieY := bd (Real.measurable_exp.comp (mY.const_mul c)) fun ω => bexp (g3 _)
    have s1 : ∫ ω, Real.exp (c * F fun g => W g ω) ∂P ≤
        ∫ ω, Real.exp (c * g fun i => W (e i) ω) ∂P + L * ε := by
      refine (integral_mono ieX (ieY.add (iD.const_mul L)) fun ω => ?_).trans ?_
      · exact exp_sub_le (hB _)
      · simp only [Pi.add_apply, Pi.sub_apply]
        have iD' : Integrable (fun ω => L * |(F fun g => W g ω) - g fun i => W (e i) ω|) P :=
          iD.const_mul L
        have hL0 : 0 ≤ L := by positivity
        rw [integral_add ieY iD', integral_const_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left g4 hL0)
    have s2 : c * ∫ ω, (g fun i => W (e i) ω) ∂P ≤ c * m + |c| * ε := by
      have h1 : |∫ ω, (g fun i => W (e i) ω) ∂P - m| ≤ ε := by
        rw [abs_sub_comm, hm, ← integral_sub iX iY]
        exact abs_integral_le_integral_abs.trans g4
      have h2 : c * (∫ ω, (g fun i => W (e i) ω) ∂P - m) ≤ |c| * ε := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      linarith
    refine s1.trans (add_le_add (core.trans ?_) le_rfl)
    gcongr
  have cont : Continuous fun ε : ℝ =>
      Real.exp (c ^ 2 * σ ^ 2 / 2) * Real.exp (c * m + |c| * ε) + L * ε := by fun_prop
  have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- The truncation of the proof of Lemma 4.8. -/
private noncomputable def trunc (M : ℕ) (x : ℝ) : ℝ := max (-(M : ℝ)) (min x M)

private theorem abs_trunc_le (M : ℕ) (x : ℝ) : |trunc M x| ≤ M := by
  have h : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem abs_trunc_le_abs (M : ℕ) (x : ℝ) : |trunc M x| ≤ |x| := by
  have h : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 := neg_abs_le x
  have h2 := le_abs_self x
  have h3 := abs_nonneg x
  exact abs_le.2 ⟨le_max_of_le_right (le_min h1 (by linarith)),
    max_le (by linarith) ((min_le_left _ _).trans h2)⟩

private theorem abs_trunc_sub_le (M : ℕ) (x y : ℝ) : |trunc M x - trunc M y| ≤ |x - y| := by
  have h1 := abs_max_sub_max_le_max (-(M : ℝ)) (min x M) (-(M : ℝ)) (min y M)
  have h2 := abs_min_sub_min_le_max x (M : ℝ) y M
  rw [sub_self, abs_zero, max_eq_right (a := (0 : ℝ)) (abs_nonneg _)] at h1
  rw [sub_self, abs_zero, max_eq_left (b := (0 : ℝ)) (abs_nonneg _)] at h2
  exact h1.trans h2

private theorem measurable_trunc (M : ℕ) : Measurable (trunc M) :=
  measurable_const.max (measurable_id.min measurable_const)

private theorem tendsto_trunc (x : ℝ) : Tendsto (fun M => trunc M x) atTop (𝓝 x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun M hM => ?_⟩)
  have h : |x| ≤ M := hN.trans (by exact_mod_cast hM)
  have h1 := abs_le.1 h
  change x = max (-(M : ℝ)) (min x M)
  rw [min_eq_left h1.2, max_eq_right h1.1]

private theorem abs_le_exp (x : ℝ) : |x| ≤ Real.exp x + Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  have h3 := Real.exp_pos x
  have h4 := Real.exp_pos (-x)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A variable whose truncations have Gaussian exponential moments is integrable, and it has the
same exponential moments, proof of Lemma 4.8. -/
private theorem of_truncations [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {σ : ℝ}
    (hσ : 0 < σ)
    (h : ∀ (M : ℕ) (c : ℝ), ∫ ω, Real.exp (c * trunc M (X ω)) ∂P ≤
      Real.exp (c ^ 2 * σ ^ 2 / 2) * Real.exp (c * ∫ ω, trunc M (X ω) ∂P)) :
    Integrable X P ∧ ∀ c : ℝ, Integrable (fun ω => Real.exp (c * X ω)) P ∧
      ∫ ω, Real.exp (c * X ω) ∂P ≤ Real.exp (c ^ 2 * σ ^ 2 / 2) * Real.exp (c * ∫ ω, X ω ∂P) := by
  have mT : ∀ M, Measurable fun ω => trunc M (X ω) := fun M => (measurable_trunc M).comp hX
  have iT : ∀ M, Integrable (fun ω => trunc M (X ω)) P := fun M =>
    Integrable.of_bound (mT M).aestronglyMeasurable M (ae_of_all _ fun ω => abs_trunc_le M _)
  have iE : ∀ (M : ℕ) (c : ℝ), Integrable (fun ω => Real.exp (c * trunc M (X ω))) P := fun M c =>
    Integrable.of_bound (Real.measurable_exp.comp ((mT M).const_mul c)).aestronglyMeasurable
      (Real.exp (|c| * M)) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_trunc_le M _) (abs_nonneg _))
  let m : ℕ → ℝ := fun M => ∫ ω, trunc M (X ω) ∂P
  set D := σ * (2 * Real.exp (1 / 2)) with hD
  -- the first centred moment of the truncations
  have dev : ∀ M, ∫ ω, |trunc M (X ω) - m M| ∂P ≤ D := by
    intro M
    have e : ∀ s : ℝ, s ^ 2 = 1 → ∫ ω, Real.exp (s * σ⁻¹ * (trunc M (X ω) - m M)) ∂P ≤
        Real.exp (1 / 2) := fun s hs => by
      have h1 := h M (s * σ⁻¹)
      have h2 : (s * σ⁻¹) ^ 2 * σ ^ 2 / 2 = 1 / 2 := by
        have : (s * σ⁻¹) ^ 2 * σ ^ 2 = s ^ 2 := by field_simp
        rw [this, hs]
      rw [h2] at h1
      have h3 : ∀ ω, Real.exp (s * σ⁻¹ * (trunc M (X ω) - m M)) =
          Real.exp (-(s * σ⁻¹ * m M)) * Real.exp (s * σ⁻¹ * trunc M (X ω)) := fun ω => by
        rw [← Real.exp_add]; congr 1; ring
      simp only [h3]
      rw [integral_const_mul]
      calc _ ≤ Real.exp (-(s * σ⁻¹ * m M)) * (Real.exp (1 / 2) * Real.exp (s * σ⁻¹ * m M)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = _ := by rw [mul_left_comm, ← Real.exp_add]; simp
    have i1 : ∀ s : ℝ, Integrable (fun ω => Real.exp (s * σ⁻¹ * (trunc M (X ω) - m M))) P :=
      fun s => by
        refine ((iE M (s * σ⁻¹)).const_mul (Real.exp (-(s * σ⁻¹ * m M)))).congr
          (ae_of_all _ fun ω => ?_)
        simp only [← Real.exp_add]; congr 1; ring
    have pt : ∀ ω, |trunc M (X ω) - m M| ≤ σ * (Real.exp (1 * σ⁻¹ * (trunc M (X ω) - m M)) +
        Real.exp (-1 * σ⁻¹ * (trunc M (X ω) - m M))) := fun ω => by
      have h1 := abs_le_exp (σ⁻¹ * (trunc M (X ω) - m M))
      rw [abs_mul, abs_of_pos (inv_pos.2 hσ), inv_mul_le_iff₀ hσ] at h1
      refine h1.trans (le_of_eq ?_)
      congr 3 <;> ring
    refine (integral_mono ((iT M).sub (integrable_const _)).abs
      (((i1 1).add (i1 (-1))).const_mul σ) pt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (i1 1) (i1 (-1)), hD]
    refine mul_le_mul_of_nonneg_left ?_ hσ.le
    linarith [e 1 (by norm_num), e (-1) (by norm_num)]
  have iA : ∀ M, Integrable (fun ω => |trunc M (X ω) - m M|) P := fun M =>
    ((iT M).sub (integrable_const _)).abs
  -- a level `a` that is not exceeded with probability at least one half
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 1 / 2 ≤ P.real {ω | |X ω| ≤ a} := by
    have h1 : Monotone fun a : ℕ => {ω | |X ω| ≤ a} := fun a b hab ω hω =>
      le_trans (Set.mem_ofPred_eq ▸ hω) (by exact_mod_cast hab)
    have h2 : ⋃ a : ℕ, {ω | |X ω| ≤ a} = Set.univ :=
      Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 (exists_nat_ge |X ω|)
    have h3 := tendsto_measure_iUnion_atTop (μ := P) h1
    rw [h2] at h3
    have h4 := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp h3
    rw [show (P Set.univ).toReal = 1 by simp] at h4
    obtain ⟨a, ha⟩ := ((tendsto_order.1 h4).1 (1 / 2) (by norm_num)).exists
    exact ⟨a, ha.le⟩
  have mb : ∀ M, |m M| ≤ 2 * (D + a) := by
    intro M
    have mA : MeasurableSet {ω | |X ω| ≤ a} := measurableSet_le hX.abs measurable_const
    have pt : ∀ ω, {ω | |X ω| ≤ a}.indicator (fun _ => |m M|) ω ≤
        |trunc M (X ω) - m M| + a := fun ω => by
      by_cases hω : ω ∈ {ω | |X ω| ≤ a}
      · rw [Set.indicator_of_mem hω]
        have h1 : |trunc M (X ω)| ≤ a := (abs_trunc_le_abs M _).trans hω
        have h2 := abs_sub_abs_le_abs_sub (m M) (trunc M (X ω))
        rw [abs_sub_comm] at h2
        linarith
      · rw [Set.indicator_of_notMem hω]; positivity
    have h1 := integral_mono ((integrable_const |m M|).indicator mA)
      ((iA M).add (integrable_const (a : ℝ))) pt
    rw [integral_indicator_const _ mA, integral_add' (iA M) (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right ha (abs_nonneg (m M))
    linarith [dev M]
  have l1 : ∀ M, ∫⁻ ω, ENNReal.ofReal |trunc M (X ω)| ∂P ≤
      ENNReal.ofReal (D + 2 * (D + a)) := fun M => by
    rw [← ofReal_integral_eq_lintegral_ofReal (iT M).abs (ae_of_all _ fun _ => abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := integral_mono (iT M).abs ((iA M).add (integrable_const |m M|)) fun ω => by
      have := abs_add_le (trunc M (X ω) - m M) (m M)
      rwa [sub_add_cancel] at this
    rw [integral_add' (iA M) (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith [dev M, mb M]
  -- Fatou's lemma in the form that is used twice
  have fatou : ∀ (φ : ℝ → ℝ), Continuous φ → (∀ x, 0 ≤ φ x) → ∀ (b : ℕ → ℝ) (b' : ℝ),
      Tendsto b atTop (𝓝 b') → (∀ M, ∫⁻ ω, ENNReal.ofReal (φ (trunc M (X ω))) ∂P ≤
        ENNReal.ofReal (b M)) → ∫⁻ ω, ENNReal.ofReal (φ (X ω)) ∂P ≤ ENNReal.ofReal b' := by
    intro φ h1 h2 b b' h3 h4
    have h5 : ∀ ω, ENNReal.ofReal (φ (X ω)) =
        liminf (fun M => ENNReal.ofReal (φ (trunc M (X ω)))) atTop := fun ω =>
      (((ENNReal.continuous_ofReal.comp h1).tendsto _).comp (tendsto_trunc (X ω))).liminf_eq.symm
    simp only [h5]
    refine (lintegral_liminf_le fun M => ((h1.measurable.comp (mT M)).ennreal_ofReal)).trans ?_
    rw [← ((ENNReal.continuous_ofReal.tendsto _).comp h3).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall h4)
  have iX : Integrable X P := by
    refine ⟨hX.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact (fatou (fun x => |x|) continuous_abs abs_nonneg _ _ tendsto_const_nhds l1).trans_lt
      ENNReal.ofReal_lt_top
  refine ⟨iX, fun c => ?_⟩
  have lm : Tendsto m atTop (𝓝 (∫ ω, X ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω => |X ω|)
      (fun M => (mT M).aestronglyMeasurable) iX.abs
      (fun M => ae_of_all _ fun ω => abs_trunc_le_abs M _) (ae_of_all _ fun ω => tendsto_trunc _)
  have hc : Continuous fun x : ℝ => Real.exp (c * x) := by fun_prop
  have f1 := fatou (fun x => Real.exp (c * x)) hc (fun _ => (Real.exp_pos _).le)
    (fun M => Real.exp (c ^ 2 * σ ^ 2 / 2) * Real.exp (c * m M))
    (Real.exp (c ^ 2 * σ ^ 2 / 2) * Real.exp (c * ∫ ω, X ω ∂P))
    (((hc.tendsto _).comp lm).const_mul _) fun M => by
      rw [← ofReal_integral_eq_lintegral_ofReal (iE M c) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (h M c)
  have iX' : Integrable (fun ω => Real.exp (c * X ω)) P := by
    refine ⟨(hc.measurable.comp hX).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact f1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨iX', ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal iX' (ae_of_all _ fun _ => (Real.exp_pos _).le)] at f1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 f1

/-- Gaussian exponential moments give the two-sided tail bound. -/
private theorem tail_of_moments [IsProbabilityMeasure P] {X : Ω → ℝ} {σ : ℝ} {m : ℝ}
    (h : ∀ c : ℝ, Integrable (fun ω => Real.exp (c * X ω)) P ∧
      ∫ ω, Real.exp (c * X ω) ∂P ≤ Real.exp (c ^ 2 * σ ^ 2 / 2) * Real.exp (c * m))
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t ≤ |X ω - m|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
  have sub : ∀ s : ℝ, s ^ 2 = 1 →
      HasSubgaussianMGF (fun ω => s * (X ω - m)) ⟨σ ^ 2, sq_nonneg σ⟩ P := fun s hs => by
    have e : ∀ c ω, Real.exp (c * (s * (X ω - m))) =
        Real.exp (-(c * s * m)) * Real.exp (c * s * X ω) := fun c ω => by
      rw [← Real.exp_add]; congr 1; ring
    refine ⟨fun c => ?_, fun c => ?_⟩
    · simp only [e]; exact (h (c * s)).1.const_mul _
    · simp only [mgf, e]
      rw [integral_const_mul]
      calc _ ≤ Real.exp (-(c * s * m)) *
            (Real.exp ((c * s) ^ 2 * σ ^ 2 / 2) * Real.exp (c * s * m)) :=
            mul_le_mul_of_nonneg_left (h (c * s)).2 (Real.exp_pos _).le
        _ = _ := by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, mul_pow, hs]
            change Real.exp (c ^ 2 * 1 * σ ^ 2 / 2) = Real.exp (σ ^ 2 * c ^ 2 / 2)
            congr 1; ring
  have h1 : P.real {ω | t ≤ 1 * (X ω - m)} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    (sub 1 (by norm_num)).measure_ge_le ht
  have h2 : P.real {ω | t ≤ -1 * (X ω - m)} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    (sub (-1) (by norm_num)).measure_ge_le ht
  have hs : {ω | t ≤ |X ω - m|} ⊆ {ω | t ≤ 1 * (X ω - m)} ∪ {ω | t ≤ -1 * (X ω - m)} := by
    intro ω hω
    rcases le_abs.1 (show t ≤ |X ω - m| from hω) with h | h
    · exact Or.inl (show t ≤ 1 * (X ω - m) by linarith)
    · exact Or.inr (show t ≤ -1 * (X ω - m) by linarith)
  have h3 := (measureReal_mono hs (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
  linarith

/-- The first part of Lemma 4.8, in any universe. -/
theorem concentration (hW : IsIsonormal W P) {F : (H → ℝ) → ℝ} (hF : Measurable F) {σ : ℝ}
    (hσ : 0 < σ)
    (hlip : ∀ h : H, ∀ᵐ ω ∂P, |F (noiseShift h fun g => W g ω) - F fun g => W g ω| ≤ σ * ‖h‖) :
    Integrable (fun ω => F fun g => W g ω) P ∧ ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |F (fun g => W g ω) - ∫ ω', F (fun g => W g ω') ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := of_truncations (P := P) (hF.comp hW.path_measurable) hσ fun M c =>
    exp_moment_bounded hW (F := fun w => trunc M (F w)) ((measurable_trunc M).comp hF) hσ.le
      (fun h => (hlip h).mono fun ω hω => (abs_trunc_sub_le M _ _).trans hω)
      (fun w => abs_trunc_le M _) c
  exact ⟨h1, fun t ht => tail_of_moments h2 ht⟩

end GaussProduct

/-- The first part of Lemma 4.8. -/
theorem Concentration.proof : Concentration.Stmt := by
  intro H Ω _ _ _ _ _ P W hW F hF σ hσ hlip
  exact GaussProduct.concentration hW hF hσ hlip

end PlanarASD
