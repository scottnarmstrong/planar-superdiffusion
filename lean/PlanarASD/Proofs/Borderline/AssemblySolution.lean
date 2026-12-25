module

public import PlanarASD.Statements.Borderline.Solution
public import PlanarASD.Statements.Background.PDE.Equations
public import PlanarASD.Statements.Background.PDE.Spaces
public import PlanarASD.Proofs.Inverse.AssemblyBasic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! The facts of §11.1 on the solution in the ring, `RingSolution.Stmt`, from the background
statements, and the value of `ringEnergy`. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD

open InverseAsm

/-! ## The ring -/

theorem isOpen_ringDomain : IsOpen ringDomain :=
  (isOpen_openSquare 0 3).sdiff (isCompact_closedSquare 0 1).isClosed

theorem isBounded_ringDomain : Bornology.IsBounded ringDomain :=
  (isBounded_openSquare 0 3).subset sdiff_subset

theorem memLp_top_ring (f : C(Plane, ℝ)) : MemLp f ∞ (volume.restrict ringDomain) :=
  (memLp_top_of_continuousOn f.continuous.continuousOn).mono_measure
    (Measure.restrict_mono sdiff_subset le_rfl)

theorem memLp_top_ring_neg (f : C(Plane, ℝ)) :
    MemLp (fun x => -f x) ∞ (volume.restrict ringDomain) := memLp_top_ring (-f)

theorem norm_lt_one_of_mem {x : Plane} (h : x ∈ closedSquare 0 1) : ‖x‖ < 0.74 := by
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  simp only [PiLp.zero_apply, sub_zero] at h0 h1
  have := norm_sq_eq x
  by_contra hx
  push Not at hx
  nlinarith

theorem mem_openSquare_of_norm {x : Plane} (h : ‖x‖ < 3 / 2) : x ∈ openSquare 0 3 := fun i => by
  have := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at this
  simpa using this.trans_lt h

/-- A smooth function with the boundary values of `u`. -/
theorem exists_ringCutoff : ∃ V : Plane → ℝ, IsTest (openSquare 0 3) V ∧
    ∀ᶠ x in 𝓝ˢ (closedSquare 0 1), V x = 1 := by
  let g : Plane → ℝ := fun x => Real.smoothTransition (2 - ‖x‖ ^ 2)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hs : tsupport g ⊆ Metric.closedBall 0 (1.42) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h
    push Not at h
    exact hx (Real.smoothTransition.zero_of_nonpos (by nlinarith))
  refine ⟨g, ⟨hg, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g) hs, ?_⟩, ?_⟩
  · intro x hx
    exact mem_openSquare_of_norm ((mem_closedBall_zero_iff.1 (hs hx)).trans_lt (by norm_num))
  · refine mem_nhdsSet_iff_exists.2 ⟨Metric.ball 0 1, Metric.isOpen_ball, fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [mem_ball_zero_iff]; linarith [norm_lt_one_of_mem hx]
    · rw [mem_ball_zero_iff] at hx
      exact Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])

/-- Two smooth functions with the same boundary values differ by a test function in `Λ`. -/
theorem isTest_ring_sub {V V' : Plane → ℝ} (h : IsTest (openSquare 0 3) V)
    (h1 : ∀ᶠ x in 𝓝ˢ (closedSquare 0 1), V x = 1) (h' : IsTest (openSquare 0 3) V')
    (h1' : ∀ᶠ x in 𝓝ˢ (closedSquare 0 1), V' x = 1) :
    IsTest ringDomain ((1 : ℝ) • V + (-1 : ℝ) • V') := by
  have ht := IsTest.lin h h' 1 (-1)
  refine ⟨ht.contDiff, ht.compact, fun x hx => ⟨ht.support hx, fun hx' => ?_⟩⟩
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
  filter_upwards [Eventually.filter_mono (nhds_le_nhdsSet hx') h1,
    Eventually.filter_mono (nhds_le_nhdsSet hx') h1'] with y hy hy'
  simp [hy, hy']

/-- The boundary values of a ring solution are those of any function as in the definition. -/
theorem IsRingSolution.isH10_sub {ν : ℝ} {f u V : Plane → ℝ} {p : Plane → Plane}
    (h : IsRingSolution ν f u p) (hV : IsTest (openSquare 0 3) V)
    (hV1 : ∀ᶠ x in 𝓝ˢ (closedSquare 0 1), V x = 1) :
    IsH10 ringDomain (u - V) (p - ∇ V) := by
  obtain ⟨V', ht, h1, h10⟩ := h.boundary
  have h2 := IsH10.lin h10 (IsTest.isH10 (isTest_ring_sub ht h1 hV hV1)) 1 1
  convert h2 using 1
  · ext x; simp; ring
  · ext1 x
    have hg := grad_lin ht hV 1 (-1) x
    change p x - ∇ V x = (1 : ℝ) • (p x - ∇ V' x) + (1 : ℝ) • ∇ ((1 : ℝ) • V' + (-1 : ℝ) • V) x
    rw [hg, one_smul, one_smul, one_smul, neg_smul, one_smul]
    abel

theorem IsRingSolution.eqn {ν : ℝ} {f u : Plane → ℝ} {p : Plane → Plane}
    (h : IsRingSolution ν f u p) {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH10 ringDomain w r) :
    ∫ x in ringDomain, ⟪flux ν (fun x => -f x) p x, r x⟫ = 0 := by
  rw [h.isWeakSolution.eqn w r hw]; simp

/-! ## Existence and uniqueness -/

theorem ringSolution_exists_unique (hD : DirichletProblem.Stmt) {ν : ℝ} (hν : 0 < ν)
    (f : C(Plane, ℝ)) : ∃ u p, IsRingSolution ν f u p ∧ ∀ u' p', IsRingSolution ν f u' p' →
      u' =ᵐ[volume.restrict ringDomain] u ∧ p' =ᵐ[volume.restrict ringDomain] p := by
  obtain ⟨V, hV, hV1⟩ := exists_ringCutoff
  have hsub : ringDomain ⊆ openSquare 0 3 := sdiff_subset
  have hVH : IsH1 ringDomain V (∇ V) := by
    have h := (IsTest.isH10 hV).toIsH1
    have hm : volume.restrict ringDomain ≤ volume.restrict (openSquare 0 3) :=
      Measure.restrict_mono sdiff_subset le_rfl
    refine ⟨h.memLp.mono_measure hm, h.gradMemLp.mono_measure hm, fun φ hφ i => ?_⟩
    have h2 := h.weakGrad φ ⟨hφ.contDiff, hφ.compact, hφ.support.trans sdiff_subset⟩ i
    have hz : ∀ x ∉ ringDomain, φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφ.support h)
    have hz' : ∀ x ∉ ringDomain, fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := fun x hx => by
      rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hφ.support h)]; rfl
    have e1 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x => V x * fderiv ℝ φ x (EuclideanSpace.single i 1))
      (measurableSet_openSquare 0 3) hsub fun x hx => by simp only [hz' x hx.2, mul_zero]
    have e2 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x => ∇ V x i * φ x)
      (measurableSet_openSquare 0 3) hsub fun x hx => by simp only [hz x hx.2, mul_zero]
    rw [← e1, ← e2]
    exact h2
  obtain ⟨u, p, h1, h2, h3, h4⟩ := hD ringDomain isOpen_ringDomain isBounded_ringDomain ν hν
    (fun x => -f x) (memLp_top_ring_neg f) V (∇ V) hVH 0 0 MemLp.zero' MemLp.zero'
  refine ⟨u, p, ⟨⟨V, hV, hV1, h1⟩, h2, fun w r hw => ?_⟩, fun u' p' h' => ?_⟩
  · rw [h3 w r hw]; simp
  · refine h4 u' p' (h'.isH10_sub hV hV1) fun w r hw => ?_
    rw [h'.eqn hw]; simp

/-! ## The mean gradient in the unit square -/

/-- The unit square `S` of §11.1. -/
theorem ringSquare_subset : openSquare (EuclideanSpace.single 0 1) 1 ⊆ ringDomain := by
  intro x hx
  have h0 := abs_lt.1 (hx 0)
  have h1 := abs_lt.1 (hx 1)
  simp at h0 h1
  refine ⟨fun i => ?_, fun h => ?_⟩
  · rw [abs_lt]
    fin_cases i <;> simp <;> constructor <;> linarith
  · have := abs_le.1 (h 0)
    simp at this
    linarith

/-- Fubini and the fundamental theorem of calculus in `S`. -/
theorem integral_ringSquare_grad {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) {a : ℝ}
    (h1 : ∀ y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), φ !₂[1 / 2, y] = a)
    (h2 : ∀ y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), φ !₂[3 / 2, y] = 0) :
    ∫ x in openSquare (EuclideanSpace.single 0 1) 1, ∇ φ x 0 = -a := by
  let e : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hex : ∀ z, e z = (z 0, z 1) := fun z => rfl
  let G : ℝ × ℝ → ℝ := fun q => fderiv ℝ φ !₂[q.1, q.2] (EuclideanSpace.single 0 1)
  have hG : Continuous G := by
    have h3 : Continuous fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    exact ((hφ.continuous_fderiv one_ne_zero).comp h3).clm_apply continuous_const
  have hS : openSquare (EuclideanSpace.single 0 1) 1 =
      e ⁻¹' (Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
    ext x
    have s0 : (EuclideanSpace.single 0 1 : Plane) 0 = 1 := by simp
    have s1 : (EuclideanSpace.single 0 1 : Plane) 1 = 0 := by simp
    simp only [openSquare, mem_ofPred_eq, Fin.forall_fin_two, mem_preimage, hex, mem_prod, mem_Ioo,
      abs_lt, s0, s1]
    constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hgr : ∀ x, ∇ φ x 0 = G (e x) := fun x => by
    have hx : (!₂[x 0, x 1] : Plane) = x := by ext i; fin_cases i <;> rfl
    have h1 : ⟪∇ φ x, EuclideanSpace.single 0 1⟫ = fderiv ℝ φ x (EuclideanSpace.single 0 1) := by
      simp [gradient]
    simp only [G, hex, hx, ← h1]
    rw [EuclideanSpace.inner_single_right]; simp
  have hI : IntegrableOn G (Ioo (1 / 2 : ℝ) (3 / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  simp only [hgr]
  rw [hS, he.setIntegral_preimage_emb e.measurableEmbedding G]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hI]
  have hin : ∀ y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), ∫ x in Ioo (1 / 2 : ℝ) (3 / 2), G (x, y) = -a := by
    intro y hy
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => φ !₂[x, y]) (G (x, y)) x := fun x => by
      have hl : HasDerivAt (fun x : ℝ => (!₂[x, y] : Plane)) (EuclideanSpace.single 0 1) x := by
        have h3 : (fun x : ℝ => (!₂[x, y] : Plane)) =
            fun x : ℝ => !₂[0, y] + x • (EuclideanSpace.single 0 1 : Plane) := by
          ext x i; fin_cases i <;> simp
        rw [h3]
        simpa using ((hasDerivAt_id x).smul_const (EuclideanSpace.single 0 1 : Plane)).const_add
          (!₂[0, y] : Plane)
      exact ((hφ.differentiable one_ne_zero) !₂[x, y]).hasFDerivAt.comp_hasDerivAt x hl
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((hG.comp (by fun_prop)).intervalIntegrable _ _), h1 y hy, h2 y hy, zero_sub]
  rw [setIntegral_congr_fun measurableSet_Ioo hin]
  simp
  norm_num

theorem IsRingSolution.integral_square {ν : ℝ} {f u : Plane → ℝ} {p : Plane → Plane}
    (h : IsRingSolution ν f u p) :
    ∫ x in openSquare (EuclideanSpace.single 0 1) 1, p x 0 = -1 := by
  obtain ⟨V, hV, hV1⟩ := exists_ringCutoff
  have h10 := h.isH10_sub hV hV1
  set S := openSquare (EuclideanSpace.single 0 1) 1 with hS
  have hSm : MeasurableSet S := measurableSet_openSquare _ _
  have hle : volume.restrict S ≤ volume.restrict ringDomain :=
    Measure.restrict_mono ringSquare_subset le_rfl
  have hin : ∀ y : ℝ, y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      (!₂[1 / 2, y] : Plane) ∈ closedSquare 0 1 := by
    intro y hy i
    have h3 : (!₂[1 / 2, y] : Plane) 0 = 1 / 2 := rfl
    have h4 : (!₂[1 / 2, y] : Plane) 1 = y := rfl
    revert i
    rw [Fin.forall_fin_two, h3, h4, abs_le, abs_le]
    simp only [PiLp.zero_apply]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hy.1, hy.2]
  have hout : ∀ y : ℝ, (!₂[3 / 2, y] : Plane) ∉ openSquare 0 3 := by
    intro y h3
    have := abs_lt.1 (h3 0)
    norm_num at this
  have hoff : ∀ {U : Set Plane} {φ : Plane → ℝ}, IsTest U φ → ∀ x ∉ U, φ x = 0 :=
    fun hφ x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφ.support h)
  have e1 : ∫ x in S, ∇ V x 0 = -1 := integral_ringSquare_grad (hV.contDiff.of_le (by simp))
    (fun y hy => (Eventually.self_of_nhdsSet hV1) _ (hin y hy)) fun y _ => hoff hV _ (hout y)
  have hfin : IsFiniteMeasure (volume.restrict ringDomain) :=
    ⟨by simpa using isBounded_ringDomain.measure_lt_top⟩
  have hfin' : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_of_le _ hle
  have hg : MemLp (S.indicator fun _ => (EuclideanSpace.single 0 1 : Plane)) 2
      (volume.restrict ringDomain) := (memLp_const _).indicator hSm
  have key : ∀ r : Plane → Plane, ∫ x in ringDomain,
      ⟪S.indicator (fun _ => (EuclideanSpace.single 0 1 : Plane)) x, r x⟫ = ∫ x in S, r x 0 := by
    intro r
    have h3 : (fun x => ⟪S.indicator (fun _ => (EuclideanSpace.single 0 1 : Plane)) x, r x⟫) =
        S.indicator fun x => r x 0 := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx, inner_eq]
      · simp [hx]
    rw [h3, setIntegral_indicator hSm, inter_eq_right.2 ringSquare_subset]
  have e2 := inner_H10_eq_zero hg (fun φ hφ => by
    rw [key, integral_ringSquare_grad (a := 0) (hφ.contDiff.of_le (by simp))
      (fun y hy => hoff hφ _ fun h3 => h3.2 (hin y hy))
      fun y _ => hoff hφ _ fun h3 => hout y h3.1, neg_zero]) h10
  rw [key] at e2
  have i1 : IntegrableOn (fun x => p x 0) S :=
    ((memLp_coord h.isWeakSolution.gradMemLp 0).mono_measure hle).integrable one_le_two
  have i2 : IntegrableOn (fun x => ∇ V x 0) S :=
    ((memLp_coord (test_memLp_grad (U := univ) ⟨hV.contDiff, hV.compact, subset_univ _⟩)
      0).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)).integrable one_le_two
  simp only [Pi.sub_apply, PiLp.sub_apply] at e2
  rw [integral_sub i1 i2, e1] at e2
  linarith

/-! ## The energy -/

theorem energyOn_eq {ν : ℝ} (hν : 0 ≤ ν) {p : Plane → Plane} {E : Set Plane}
    (hp : MemLp p 2 (volume.restrict E)) :
    energyOn ν p E = ENNReal.ofReal (ν * ∫ x in E, ‖p x‖ ^ 2) := by
  rw [energyOn, ENNReal.ofReal_mul hν, ofReal_integral_eq_lintegral_ofReal (integrable_sq hp)
    (Eventually.of_forall fun x => by positivity)]
  congr 2
  ext x
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- `ringEnergy` is the energy of any solution. -/
theorem ringEnergy_eq (h : RingSolution.Stmt) {ν : ℝ} (hν : 0 < ν) {f : C(Plane, ℝ)}
    {u : Plane → ℝ} {p : Plane → Plane} (hu : IsRingSolution ν f u p) (E : Set Plane) :
    ringEnergy ν f E = energyOn ν p (E ∩ ringDomain) := by
  refine le_antisymm (iSup_le fun u' => iSup_le fun p' => iSup_le fun h' => ?_)
    (le_iSup_of_le u (le_iSup_of_le p (le_iSup_of_le hu le_rfl)))
  refine le_of_eq ?_
  unfold energyOn
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
    ((h ν hν f).2.1 u' p' u p h' hu).2] with x hx
  rw [hx]

/-- **§11.1** from the background statements. -/
theorem RingSolution.proof_of (hD : DirichletProblem.Stmt) (hC : ConstantSkew.Stmt) :
    RingSolution.Stmt := by
  intro ν hν f
  obtain ⟨u, p, hu, hun⟩ := ringSolution_exists_unique hD hν f
  have hE : ringEnergy ν f univ = energyOn ν p ringDomain := by
    refine le_antisymm (iSup_le fun u' => iSup_le fun p' => iSup_le fun h' => ?_)
      (le_iSup_of_le u (le_iSup_of_le p (le_iSup_of_le hu (by rw [univ_inter]))))
    rw [univ_inter]
    refine le_of_eq ?_
    unfold energyOn
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [(hun u' p' h').2] with x hx
    rw [hx]
  have hp := hu.isWeakSolution.gradMemLp
  refine ⟨⟨u, p, hu⟩, fun u₁ p₁ u₂ p₂ h1 h2 => ⟨(hun _ _ h1).1.trans (hun _ _ h2).1.symm,
    (hun _ _ h1).2.trans (hun _ _ h2).2.symm⟩, fun u p h => h.integral_square, ?_, ?_, ?_⟩
  · rw [hE, energyOn_eq hν.le hp, ENNReal.ofReal_pos]
    refine mul_pos hν (lt_of_le_of_ne (integral_nonneg fun x => by positivity) fun h0 => ?_)
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) (integrable_sq hp)).1
      h0.symm
    have h2 := hu.integral_square
    rw [integral_eq_zero_of_ae] at h2
    · norm_num at h2
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset ringSquare_subset h1] with x hx
      have : p x = 0 := by simpa using hx
      simp [this]
  · rw [hE, energyOn_eq hν.le hp]; exact ENNReal.ofReal_lt_top
  · intro a u p h
    refine ⟨h.boundary, h.isWeakSolution.toIsH1, fun w r hw => ?_⟩
    have hp := h.isWeakSolution.gradMemLp
    have h1 := h.eqn hw
    have h2 := hC ringDomain isOpen_ringDomain u w p r h.isWeakSolution.toIsH1 hw
    have h3 : ∀ x, ⟪flux ν (fun x => -(f x + a)) p x, r x⟫ =
        ⟪flux ν (fun x => -f x) p x, r x⟫ - a * ⟪rot (p x), r x⟫ := fun x => by
      simp only [flux, inner_add_left, real_inner_smul_left]; ring
    simp only [h3]
    rw [integral_sub (integrable_inner (memLp_flux (memLp_top_ring_neg f) hp) hw.gradMemLp)
      ((integrable_inner (memLp_rot hp) hw.gradMemLp).const_mul a), integral_const_mul, h1, h2]
    simp

end PlanarASD
