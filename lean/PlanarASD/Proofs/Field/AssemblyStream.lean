module

public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Statements.Field.Shells
public import PlanarASD.Statements.Field.Stream
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Gauss.Isonormal.Basic

/-! # Lemma 4.1 for one shell, and Lemma 4.3(i)

Proofs of `ShellRestriction` and `ShellsLaw`, `StreamHolder` and `StreamOscMoments`. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

/-! ## One shell -/

/-- The scales `u` of almost every noise point lie in `[1/3, 1]`. -/
theorem IsScaleMeasure.ae_mem {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : IsScaleMeasure μ) :
    ∀ᵐ p ∂noiseMeasure μ, p.2.1 ∈ Icc (1 / 3 : ℝ) 1 := by
  have h : ∀ᵐ u ∂μ, u ∈ Icc (1 / 3 : ℝ) 1 := hμ.concentrated
  exact (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae h

/-- A sum of shells uses only the noise near its points, Lemma 4.1; this is used in the proof of
Lemma 4.6 and in §10.4. No background statement is needed. -/
theorem ShellRestriction.proof : ShellRestriction.Stmt := by
  intro φ μ _ hμ γ A₀ hφ Ω _ P _ W hW J S Ψ Y hΨ hY
  constructor
  · intro K hK
    refine hΨ.ae_eqOn hY fun x hx => ?_
    filter_upwards [hμ.ae_mem] with p hp
    by_cases hpJ : p ∈ shells J
    · by_cases h0 : shellKernel γ φ x p = 0
      · rw [partKernel, partKernel, indicator_apply_eq_zero.2 fun _ => h0,
          indicator_apply_eq_zero.2 fun _ => h0]
      · have hpS := hK p hpJ ⟨x, hx, ShellLocality.proof φ γ A₀ hφ x p hp h0⟩
        rw [partKernel, partKernel, indicator_of_mem hpJ,
          indicator_of_mem (mem_inter hpJ hpS)]
    · rw [partKernel, partKernel, indicator_of_notMem hpJ, indicator_of_notMem fun h => hpJ h.1]
  · intro K hK
    have h0 : IsFieldOf (fun _ _ => (0 : ℝ)) W P fun _ => (0 : C(Plane, ℝ)) := by
      refine ⟨measurable_const, fun x => ⟨0, Lp.coeFn_zero _ _ _, ?_⟩⟩
      filter_upwards [hW.sub_ae 0 0] with ω hω
      simpa using hω.symm
    refine hY.ae_eqOn h0 fun x hx => ?_
    filter_upwards [hμ.ae_mem] with p hp
    refine indicator_apply_eq_zero.2 fun h => ?_
    by_contra h1
    exact absurd (ShellLocality.proof φ γ A₀ hφ x p hp h1) (not_lt.2 (hK p h.2 h.1 x hx))

/-- Multiples of the noise. -/
theorem IsIsonormal.smul_ae {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {P : Measure Ω} {W : H → Ω → ℝ} (hW : IsIsonormal W P) (a : ℝ) (g : H) :
    W (a • g) =ᵐ[P] fun ω => a * W g ω := by
  have i : ∀ a b : H, Integrable (fun ω => W a ω * W b ω) P := fun a b =>
    (hW.memLp a).integrable_mul (hW.memLp b)
  have m : MemLp (fun ω => W (a • g) ω - a * W g ω) 2 P :=
    (hW.memLp _).sub ((hW.memLp g).const_mul a)
  have h0 : ∫ ω, (W (a • g) ω - a * W g ω) ^ 2 ∂P = 0 := by
    have e : (fun ω => (W (a • g) ω - a * W g ω) ^ 2) = fun ω =>
        W (a • g) ω * W (a • g) ω - 2 * a * (W (a • g) ω * W g ω) + a ^ 2 * (W g ω * W g ω) := by
      funext ω; ring
    have i1 := i (a • g) (a • g)
    have i2 := (i (a • g) g).const_mul (2 * a)
    have s := i1.sub i2
    rw [e, integral_add (by exact s) ((i g g).const_mul _), integral_sub i1 i2]
    simp only [integral_const_mul, hW.integral_mul, real_inner_smul_left, real_inner_smul_right]
    ring
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) m.integrable_sq).1 h0
  filter_upwards [this] with ω hω
  have := pow_eq_zero_iff (two_ne_zero) |>.1 hω
  linarith

/-- The field after an affine change of the variable and multiplication by a number. -/
theorem IsFieldOf.affine {μ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : NoiseSpace μ → Ω → ℝ} {k : Plane → NoisePoint → ℝ} {ψ : Ω → C(Plane, ℝ)}
    (hW : IsIsonormal W P) (h : IsFieldOf k W P ψ) (a : ℝ) (T : C(Plane, Plane)) :
    IsFieldOf (fun x p => a * k (T x) p) W P fun ω => a • (ψ ω).comp T := by
  refine ⟨ContinuousMap.measurable_iff_eval.2 fun x => ?_, fun x => ?_⟩
  · exact (ContinuousMap.measurable_iff_eval.1 h.measurable (T x)).const_mul a
  · obtain ⟨g, hg, hx⟩ := h.eval (T x)
    refine ⟨a • g, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul a g, hg] with p h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    · filter_upwards [hx, hW.smul_ae a g] with ω h1 h2
      rw [h2, ← h1]; rfl

/-- The change of the noise point that belongs to `x ↦ z + 3 ^ n x`. -/
private noncomputable def moveNoise (n : ℤ) (z : Plane) (p : NoisePoint) : NoisePoint :=
  (p.1 + n, p.2.1, p.2.2 + ((3 : ℝ) ^ n * scale p)⁻¹ • z)

private theorem measurePreserving_moveNoise (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℤ)
    (z : Plane) : MeasurePreserving (moveNoise n z) (noiseMeasure μ) (noiseMeasure μ) := by
  have h1 : MeasurePreserving (fun j : ℤ => j + n) Measure.count Measure.count :=
    measurePreserving_add_right _ n
  have hs : ∀ j : ℤ, Measurable fun u : ℝ => ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * u))⁻¹ • z := fun j => by
    fun_prop
  refine h1.skew_product (g := fun (j : ℤ) (q : ℝ × Plane) =>
    (q.1, q.2 + ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * q.1))⁻¹ • z)) ?_
    (Filter.Eventually.of_forall fun j => ?_)
  · refine measurable_from_prod_countable_right fun j => ?_
    exact measurable_fst.prodMk (measurable_snd.add ((hs j).comp measurable_fst))
  · have h2 : MeasurePreserving (fun q : ℝ × Plane =>
        (q.1, q.2 + ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * q.1))⁻¹ • z)) (μ.prod volume)
        (μ.prod volume) :=
      (MeasurePreserving.id μ).skew_product
        (g := fun u y => y + ((3 : ℝ) ^ n * ((3 : ℝ) ^ j * u))⁻¹ • z)
        (measurable_snd.add ((hs j).comp measurable_fst))
        (Filter.Eventually.of_forall fun u => (measurePreserving_add_right volume _).map_eq)
    exact h2.map_eq

/-- Lemma 4.1: stationarity and scaling of sums of shells. -/
theorem ShellsLaw.proof_of (hL : FieldLaw.Stmt) : ShellsLaw.Stmt := by
  intro φ μ _ hφ hμ γ Ω Ω' _ _ P P' _ _ W W' hW hW' J n z Ψ Ψ' hΨ hΨ'
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have hF := hΨ.affine hW ((3 : ℝ) ^ (-(γ * n))) ⟨fun x : Plane => z + (3 : ℝ) ^ n • x, by fun_prop⟩
  refine hL μ Ω Ω' P P' W W' hW hW' _ _ _ Ψ' hF hΨ' fun x y => ?_
  have hT := measurePreserving_moveNoise μ n z
  have hker : ∀ x : Plane, ∀ᵐ p ∂noiseMeasure μ,
      (3 : ℝ) ^ (-(γ * n)) * partKernel (shells J) (shellKernel γ φ) (z + (3 : ℝ) ^ n • x)
        (moveNoise n z p) = partKernel (shells {j | j + n ∈ J}) (shellKernel γ φ) x p := by
    intro x
    filter_upwards [hμ.ae_mem] with p hp
    have hs : 0 < scale p := mul_pos (by positivity) (by linarith [hp.1])
    have hsc : scale (moveNoise n z p) = 3 ^ n * scale p := by
      simp only [scale, moveNoise]
      rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; ring
    have hk : (3 : ℝ) ^ (-(γ * n)) * shellKernel γ φ (z + (3 : ℝ) ^ n • x) (moveNoise n z p) =
        shellKernel γ φ x p := by
      have e1 : (3 ^ n * scale p)⁻¹ • (z + (3 : ℝ) ^ n • x) - (moveNoise n z p).2.2 =
          (scale p)⁻¹ • x - p.2.2 := by
        simp only [moveNoise, smul_add, smul_smul]
        rw [show (3 ^ n * scale p)⁻¹ * (3 : ℝ) ^ n = (scale p)⁻¹ by field_simp]
        abel
      have e2 : ((3 : ℝ) ^ n * scale p) ^ γ = (3 : ℝ) ^ (γ * n) * scale p ^ γ := by
        rw [Real.mul_rpow h3.le hs.le, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
          mul_comm γ]
      rw [shellKernel, hsc, e1, e2, shellKernel, Real.rpow_neg (by norm_num)]
      have : (3 : ℝ) ^ (γ * n) ≠ 0 := by positivity
      field_simp
    by_cases hJ : p.1 + n ∈ J
    · rw [partKernel, partKernel, indicator_of_mem (show moveNoise n z p ∈ shells J from hJ),
        indicator_of_mem (show p ∈ shells {j | j + n ∈ J} from hJ), hk]
    · rw [partKernel, partKernel, indicator_of_notMem (show moveNoise n z p ∉ shells J from hJ),
        indicator_of_notMem (show p ∉ shells {j | j + n ∈ J} from hJ), mul_zero]
  have hm := ((hF.memLp x).integrable_mul (hF.memLp y)).aestronglyMeasurable
  nth_rw 1 [← hT.map_eq]
  rw [integral_map hT.aemeasurable (by rw [hT.map_eq]; exact hm)]
  refine integral_congr_ae ?_
  filter_upwards [hker x, hker y] with p hx hy
  exact congrArg₂ (· * ·) hx hy

/-! ## The Hölder bound in every disk -/

/-- A measurable functional that is the best Hölder constant on the unit disk. -/
private theorem exists_holderFunctional {β : ℝ} (hβ : 0 < β) :
    ∃ L : C(Plane, ℝ) → ℝ≥0∞, Measurable L ∧
      (∀ (f : C(Plane, ℝ)) (M : ℝ), 0 ≤ M → (∀ x ∈ Metric.closedBall (0 : Plane) 1,
        ∀ y ∈ Metric.closedBall (0 : Plane) 1, |f x - f y| ≤ M * ‖x - y‖ ^ β) →
        L f ≤ ENNReal.ofReal M) ∧
      ∀ f : C(Plane, ℝ), L f ≠ ∞ → ∀ x ∈ Metric.closedBall (0 : Plane) 1,
        ∀ y ∈ Metric.closedBall (0 : Plane) 1, |f x - f y| ≤ (L f).toReal * ‖x - y‖ ^ β := by
  obtain ⟨D, hDc, hDB, hD⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Metric.closedBall (0 : Plane) 1)
  have := hDc.to_subtype
  have ev : ∀ x : Plane, Measurable fun f : C(Plane, ℝ) => f x :=
    fun x => ContinuousMap.measurable_iff_eval.1 measurable_id x
  refine ⟨fun f => ⨆ q : D × D, ENNReal.ofReal (|f q.1 - f q.2| / ‖(q.1 : Plane) - q.2‖ ^ β),
    ?_, ?_, ?_⟩
  · refine Measurable.iSup fun q => ENNReal.measurable_ofReal.comp ?_
    exact (((ev _).sub (ev _)).norm).div_const _
  · intro f M hM h
    refine iSup_le fun q => ENNReal.ofReal_le_ofReal ?_
    exact div_le_of_le_mul₀ (by positivity) hM (h _ (hDB q.1.2) _ (hDB q.2.2))
  · intro f hf
    set M := (⨆ q : D × D, ENNReal.ofReal (|f q.1 - f q.2| / ‖(q.1 : Plane) - q.2‖ ^ β)).toReal
    have h1 : ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ M * ‖x - y‖ ^ β := by
      intro x hx y hy
      rcases eq_or_ne x y with rfl | hxy
      · simp [Real.zero_rpow hβ.ne']
      have hp : 0 < ‖x - y‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) _
      rw [← div_le_iff₀ hp]
      refine (ENNReal.ofReal_le_iff_le_toReal hf).1 ?_
      exact le_iSup (fun q : D × D =>
        ENNReal.ofReal (|f q.1 - f q.2| / ‖(q.1 : Plane) - q.2‖ ^ β)) (⟨x, hx⟩, ⟨y, hy⟩)
    have hc : Continuous fun q : Plane × Plane => M * ‖q.1 - q.2‖ ^ β :=
      continuous_const.mul ((continuous_fst.sub continuous_snd).norm.rpow_const
        fun _ => .inr hβ.le)
    have hcl : IsClosed {q : Plane × Plane | |f q.1 - f q.2| ≤ M * ‖q.1 - q.2‖ ^ β} :=
      isClosed_le (by fun_prop) hc
    intro x hx y hy
    have : (x, y) ∈ closure (D ×ˢ D) := by
      rw [closure_prod_eq]; exact ⟨hD hx, hD hy⟩
    exact closure_minimal (fun q hq => h1 _ hq.1 _ hq.2) hcl this

/-- Lemma 4.3(i), first sentence. -/
theorem StreamHolder.proof_of (hH : FieldHolderTail.Stmt) (hS : StreamInvariance.Stmt) :
    StreamHolder.Stmt := by
  intro φ μ _ hφ hμ b hb
  obtain ⟨c, C, hc, hmain⟩ := hH φ μ hφ hμ b hb
  refine ⟨c / 9, C, by positivity, ?_⟩
  intro β γ hβ hβγ hγ Ω _ P _ ψ hψ z R hR
  have hγ' : γ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hβ0 : 0 < β := by linarith
  obtain ⟨L, hLm, hL1, hL2⟩ := exists_holderFunctional hβ0
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hR (by norm_num : (1 : ℝ) < 3)
  set r : ℝ := (3 : ℝ) ^ (n + 1) with hr
  have hr0 : 0 < r := by positivity
  have hr3 : r ≤ 3 * R := by
    rw [hr, zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]; linarith
  have hlaw := ((hS φ μ hφ hμ γ hγ' Ω P ψ hψ).1 z (n + 1))
  rw [← hr] at hlaw
  obtain ⟨W, hW, hψW⟩ := hψ
  have hψm := hψW.measurable
  have hrm : Measurable fun ω => rebase γ z r (ψ ω) := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact ((ContinuousMap.measurable_iff_eval.1 hψm _).sub
      (ContinuousMap.measurable_iff_eval.1 hψm _)).const_mul _
  have e : partKernel univ (streamKernel γ φ) = streamKernel γ φ := by
    funext x; exact indicator_univ _
  obtain ⟨N, hN, hNψ, hNe⟩ := hmain β γ hβ hβγ hγ _ (.inl rfl) univ MeasurableSet.univ Ω P W ψ hW
    (by rw [e]; exact hψW)
  have h0 : (0 : Plane) ∈ Metric.closedBall (0 : Plane) 1 := by simp
  have hLψ : ∀ᵐ ω ∂P, 0 ≤ N ω ∧ L (ψ ω) ≤ ENNReal.ofReal (N ω) := by
    filter_upwards [hNψ] with ω hω
    have hN0 := (abs_nonneg _).trans (hω 0 h0 0 h0).1
    exact ⟨hN0, hL1 _ _ hN0 fun x hx y hy => (hω x hx y hy).2⟩
  have hfin : ∀ᵐ ω ∂P, L (rebase γ z r (ψ ω)) ≠ ∞ := by
    have h : ∀ᵐ f ∂P.map ψ, L f ≠ ∞ :=
      (ae_map_iff hψm.aemeasurable (hLm (measurableSet_singleton ∞).compl)).2
        (hLψ.mono fun ω hω => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hω.2)
    rw [← hlaw] at h
    exact ae_of_ae_map hrm.aemeasurable h
  refine ⟨fun ω => 3 * (L (rebase γ z r (ψ ω))).toReal,
    ((hLm.comp hrm).ennreal_toReal).const_mul 3, ?_, ?_⟩
  · filter_upwards [hfin] with ω hω x hx y hy
    have hu : ∀ x ∈ Metric.closedBall z R, r⁻¹ • (x - z) ∈ Metric.closedBall (0 : Plane) 1 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
        inv_mul_le_iff₀ hr0, mul_one]
      exact hx.trans hn2
    have h := hL2 _ hω _ (hu x hx) _ (hu y hy)
    set M := (L (rebase γ z r (ψ ω))).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have e1 : rebase γ z r (ψ ω) (r⁻¹ • (x - z)) - rebase γ z r (ψ ω) (r⁻¹ • (y - z)) =
        r ^ (-γ) * (ψ ω x - ψ ω y) := by
      simp only [rebase, ContinuousMap.coe_mk, smul_inv_smul₀ hr0.ne', add_sub_cancel]
      ring
    have e2 : ‖r⁻¹ • (x - z) - r⁻¹ • (y - z)‖ ^ β = r ^ (-β) * ‖x - y‖ ^ β := by
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
        Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hr0.le, Real.rpow_neg hr0.le]
    rw [e1, e2, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)] at h
    have hrR : r ^ (γ - β) ≤ 3 * R ^ (γ - β) := by
      calc r ^ (γ - β) ≤ (3 * R) ^ (γ - β) := by
            gcongr; linarith
        _ = 3 ^ (γ - β) * R ^ (γ - β) := Real.mul_rpow (by norm_num) hR.le
        _ ≤ 3 ^ (1 : ℝ) * R ^ (γ - β) := by
            gcongr
            · norm_num
            · linarith
        _ = _ := by rw [Real.rpow_one]
    calc |ψ ω x - ψ ω y| = r ^ γ * (r ^ (-γ) * |ψ ω x - ψ ω y|) := by
          rw [← mul_assoc, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ r ^ γ * (M * (r ^ (-β) * ‖x - y‖ ^ β)) := by gcongr
      _ = M * r ^ (γ - β) * ‖x - y‖ ^ β := by
          rw [sub_eq_add_neg γ, Real.rpow_add hr0]; ring
      _ ≤ M * (3 * R ^ (γ - β)) * ‖x - y‖ ^ β := by gcongr
      _ = _ := by ring
  · let G : C(Plane, ℝ) → ℝ≥0∞ := fun f => ENNReal.ofReal (Real.exp (c * (L f).toReal ^ 2))
    have hG : Measurable G := ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((hLm.ennreal_toReal.pow_const 2).const_mul c))
    calc _ = ∫⁻ ω, G (rebase γ z r (ψ ω)) ∂P := by
          refine lintegral_congr fun ω => ?_
          simp only [G]
          rw [show c / 9 * (3 * (L (rebase γ z r (ψ ω))).toReal) ^ 2 =
            c * (L (rebase γ z r (ψ ω))).toReal ^ 2 by ring]
      _ = ∫⁻ ω, G (ψ ω) ∂P := by
          rw [← lintegral_map hG hrm, hlaw, lintegral_map hG hψm]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c * N ω ^ 2)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hLψ] with ω hω
          have : (L (ψ ω)).toReal ≤ N ω := ENNReal.toReal_le_of_le_ofReal hω.1 hω.2
          simp only [G]
          gcongr
      _ ≤ _ := hNe

/-- Lemma 4.3(i), second sentence. -/
theorem StreamOscMoments.proof_of (hH : StreamHolder.Stmt) : StreamOscMoments.Stmt := by
  intro φ μ _ hφ hμ b hb k hk
  obtain ⟨c, C, hc, hmain⟩ := hH φ μ hφ hμ (b / 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge k
  set A : ℝ := 2 ^ k * (1 + m.factorial / c ^ m) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A * max C 0, fun γ hγ Ω _ P _ ψ hψ z l hl => ?_⟩
  obtain ⟨N, hN, hNψ, hNe⟩ := hmain (b / 2) γ le_rfl (by linarith [hγ.1]) (by linarith [hγ.2]) Ω P ψ
    hψ z l hl
  have hsub : closedSquare z l ⊆ Metric.closedBall z l := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left hl.le,
      Fin.sum_univ_two]
    have h0 := abs_le.1 (hx 0)
    have h1 := abs_le.1 (hx 1)
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith
  -- powers are bounded by the exponential
  have hexp : ∀ t : ℝ, 0 ≤ t → t ^ k ≤ (1 + m.factorial / c ^ m) * Real.exp (c * t ^ 2) := by
    intro t ht
    have h1 : 1 ≤ Real.exp (c * t ^ 2) := Real.one_le_exp (by positivity)
    have h2 := Real.pow_div_factorial_le_exp (c * t ^ 2) (by positivity) m
    have h3 : t ^ (2 * m) ≤ m.factorial / c ^ m * Real.exp (c * t ^ 2) := by
      calc t ^ (2 * m) = m.factorial / c ^ m * ((c * t ^ 2) ^ m / m.factorial) := by
            rw [mul_pow, ← pow_mul]; field_simp
        _ ≤ _ := by gcongr
    have h4 : t ^ k ≤ 1 + t ^ (2 * m) := by
      rcases le_total t 1 with h | h
      · linarith [Real.rpow_le_one ht h hk.le, pow_nonneg ht (2 * m)]
      · have : t ^ k ≤ t ^ ((2 * m : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h (by push_cast; linarith)
        rw [Real.rpow_natCast] at this
        linarith
    linarith
  have hosc : ∀ᵐ ω ∂P, ENNReal.ofReal (osc (ψ ω) (closedSquare z l) ^ k) ≤
      ENNReal.ofReal (A * l ^ (k * γ)) * ENNReal.ofReal (Real.exp (c * N ω ^ 2)) := by
    filter_upwards [hNψ] with ω hω
    have h1 : osc (ψ ω) (closedSquare z l) ≤ 2 * |N ω| * l ^ γ := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hxy : ‖x - y‖ ≤ 2 * l := by
        have a := Metric.mem_closedBall.1 (hsub hx)
        have b := Metric.mem_closedBall.1 (hsub hy)
        rw [← dist_eq_norm]
        linarith [dist_triangle_right x y z]
      have h2 : (2 : ℝ) ^ (b / 2) ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one 2]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ.1, hγ.2])
      calc |ψ ω x - ψ ω y| ≤ N ω * l ^ (γ - b / 2) * ‖x - y‖ ^ (b / 2) :=
            hω x (hsub hx) y (hsub hy)
        _ ≤ |N ω| * l ^ (γ - b / 2) * (2 * l) ^ (b / 2) := by
            gcongr
            exact le_abs_self _
        _ = 2 ^ (b / 2) * |N ω| * l ^ γ := by
            rw [Real.mul_rpow (by norm_num) hl.le]
            rw [show l ^ γ = l ^ (γ - b / 2) * l ^ (b / 2) by
              rw [← Real.rpow_add hl]; congr 1; ring]
            ring
        _ ≤ _ := by gcongr
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ osc (ψ ω) (closedSquare z l) := Metric.diam_nonneg
    calc osc (ψ ω) (closedSquare z l) ^ k ≤ (2 * |N ω| * l ^ γ) ^ k := by gcongr
      _ = 2 ^ k * |N ω| ^ k * l ^ (k * γ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) (abs_nonneg _), ← Real.rpow_mul hl.le, mul_comm γ]
      _ ≤ 2 ^ k * ((1 + m.factorial / c ^ m) * Real.exp (c * |N ω| ^ 2)) * l ^ (k * γ) := by
          gcongr
          exact hexp _ (abs_nonneg _)
      _ = _ := by rw [sq_abs, hA]; ring
  refine (lintegral_mono_ae hosc).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ENNReal.ofReal (A * l ^ (k * γ)) * ENNReal.ofReal (max C 0) := by
        gcongr
        exact hNe.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end PlanarASD
