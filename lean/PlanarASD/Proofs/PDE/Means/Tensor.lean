module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-! Test functions on intervals: a function on a rectangle that is orthogonal to all products
of test functions vanishes. -/

public section

open MeasureTheory Set Filter

namespace PlanarASD.Means

/-- Smooth test functions of one variable with compact support in `(a, b)`. -/
structure IsTest1 (a b : ℝ) (ψ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) ψ
  compact : HasCompactSupport ψ
  support : tsupport ψ ⊆ Ioo a b

lemma IsTest1.continuous {a b : ℝ} {ψ : ℝ → ℝ} (h : IsTest1 a b ψ) : Continuous ψ :=
  h.contDiff.continuous

lemma IsTest1.bounded {a b : ℝ} {ψ : ℝ → ℝ} (h : IsTest1 a b ψ) :
    ∃ C, ∀ x, ‖ψ x‖ ≤ C :=
  h.compact.exists_bound_of_continuous h.continuous

lemma IsTest1.eq_zero_of_notMem {a b : ℝ} {ψ : ℝ → ℝ} (h : IsTest1 a b ψ) {x : ℝ}
    (hx : x ∉ Ioo a b) : ψ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hc => hx (h.support hc)

lemma IsTest1.setIntegral_eq {a b : ℝ} {ψ : ℝ → ℝ} (h : IsTest1 a b ψ) (G : ℝ → ℝ) :
    ∫ x in Ioo a b, G x * ψ x = ∫ x, ψ x • G x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])
  · intro x hx
    rw [h.eq_zero_of_notMem hx, mul_zero]

/-- A test function with integral one. -/
lemma exists_isTest1_integral_eq_one {a b : ℝ} (hab : a < b) :
    ∃ ρ, IsTest1 a b ρ ∧ ∫ x, ρ x = 1 := by
  let f : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  refine ⟨f.normed volume, ⟨f.contDiff_normed, f.hasCompactSupport_normed, ?_⟩,
    f.integral_normed⟩
  rw [f.tsupport_normed_eq]
  intro x hx
  have hx' : |x - (a + b) / 2| ≤ (b - a) / 4 := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  rw [abs_le] at hx'
  exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

/-- The primitive of a test function with mean zero is a test function. -/
lemma IsTest1.primitive {a b : ℝ} (hab : a < b) {χ : ℝ → ℝ} (h : IsTest1 a b χ)
    (h0 : ∫ x, χ x = 0) :
    IsTest1 a b (fun x => ∫ t in a..x, χ t) ∧
      deriv (fun x => ∫ t in a..x, χ t) = χ := by
  have hc := h.continuous
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in a..x, χ t) (χ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hderiv : deriv (fun x => ∫ t in a..x, χ t) = χ := funext fun x => (hd x).deriv
  set K : Set ℝ := insert ((a + b) / 2) (tsupport χ) with hK
  have hKc : IsCompact K := IsCompact.insert h.compact _
  have hKne : K.Nonempty := insert_nonempty _ _
  have hKs : K ⊆ Ioo a b :=
    insert_subset ⟨by linarith, by linarith⟩ h.support
  have ha' : a < sInf K := (hKs (hKc.sInf_mem hKne)).1
  have hb' : sSup K < b := (hKs (hKc.sSup_mem hKne)).2
  have hsupp : ∀ x, x ∉ Icc (sInf K) (sSup K) → χ x = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport fun hc => hx ?_
    have hxK : x ∈ K := mem_insert_of_mem _ hc
    exact ⟨csInf_le hKc.bddBelow hxK, le_csSup hKc.bddAbove hxK⟩
  have hle : sInf K ≤ sSup K :=
    csInf_le_csSup hKne hKc.bddBelow hKc.bddAbove
  have hzero : ∀ x, x ∉ Icc (sInf K) (sSup K) → ∫ t in a..x, χ t = 0 := by
    intro x hx
    rcases lt_or_ge x (sInf K) with hxl | hxl
    · refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht => hsupp t ?_)
      intro htK
      have : t ≤ max a x := ht.2
      exact absurd htK.1 (not_le.2 (this.trans_lt (max_lt ha' hxl)))
    · have hxr : sSup K < x := by
        by_contra hcon
        exact hx ⟨hxl, not_lt.1 hcon⟩
      have hax : a ≤ x := (ha'.le.trans hle).trans hxr.le
      rw [intervalIntegral.integral_of_le hax,
        setIntegral_eq_integral_of_forall_compl_eq_zero, h0]
      intro t ht
      refine hsupp t fun htK => ht ⟨ha'.trans_le htK.1, htK.2.trans hxr.le⟩
  have hsub : tsupport (fun x => ∫ t in a..x, χ t) ⊆ Icc (sInf K) (sSup K) := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    by_contra hcon
    exact hx (hzero x hcon)
  refine ⟨⟨?_, ?_, ?_⟩, hderiv⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩
    rw [hderiv]
    exact h.contDiff
  · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub
  · exact hsub.trans (Icc_subset_Ioo ha' hb')

section Product

variable {a b d e : ℝ}

/-- A product with a bounded measurable function of one variable stays integrable. -/
lemma integrable_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable (fun x => f x * g x) μ :=
  hf.mul_bdd hg (Eventually.of_forall hC)

/-- A function on a rectangle that is orthogonal to the products of test functions is zero. -/
theorem ae_eq_zero_of_tensor {g : ℝ × ℝ → ℝ}
    (hg : Integrable g ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e))))
    (h : ∀ ψ ζ, IsTest1 a b ψ → IsTest1 d e ζ →
      ∫ q, g q * (ψ q.1 * ζ q.2)
        ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e))) = 0) :
    g =ᵐ[(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo d e))] 0 := by
  set μ := volume.restrict (Ioo a b) with hμ
  set ν := volume.restrict (Ioo d e) with hν
  have hstep1 : ∀ ζ, IsTest1 d e ζ → ∀ᵐ x ∂μ, ∫ y, g (x, y) * ζ y ∂ν = 0 := by
    intro ζ hζ
    obtain ⟨C, hC⟩ := hζ.bounded
    have hgζ : Integrable (fun q => g q * ζ q.2) (μ.prod ν) :=
      integrable_mul_bdd hg (hζ.continuous.comp continuous_snd).aestronglyMeasurable
        (fun q => hC q.2)
    have hG : Integrable (fun x => ∫ y, g (x, y) * ζ y ∂ν) μ := hgζ.integral_prod_left
    have key := (isOpen_Ioo (a := a) (b := b)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := volume) (f := fun x => ∫ y, g (x, y) * ζ y ∂ν)
      (IntegrableOn.locallyIntegrableOn hG) (fun ψ h1 h2 h3 => by
        have hψ : IsTest1 a b ψ := ⟨h1, h2, h3⟩
        rw [← hψ.setIntegral_eq]
        obtain ⟨D, hD⟩ := hψ.bounded
        have hint : Integrable (fun q => g q * (ψ q.1 * ζ q.2)) (μ.prod ν) := by
          refine integrable_mul_bdd hg ?_ (C := D * C) (fun q => ?_)
          · exact ((hψ.continuous.comp continuous_fst).mul
              (hζ.continuous.comp continuous_snd)).aestronglyMeasurable
          · rw [norm_mul]
            exact mul_le_mul (hD q.1) (hC q.2) (norm_nonneg _) ((norm_nonneg _).trans (hD q.1))
        have := h ψ ζ hψ hζ
        rw [integral_prod _ hint] at this
        rw [← this]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring))
    exact (ae_restrict_iff' measurableSet_Ioo).2 key
  have hstep2 : ∀ A : Set ℝ, MeasurableSet A → ∀ᵐ y ∂ν, ∫ x in A, g (x, y) ∂μ = 0 := by
    intro A hA
    have hgA : Integrable g ((μ.restrict A).prod ν) := by
      have := hg.restrict (s := A ×ˢ univ)
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at this
    have hH : Integrable (fun y => ∫ x in A, g (x, y) ∂μ) ν := hgA.integral_prod_right
    have key := (isOpen_Ioo (a := d) (b := e)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := volume) (f := fun y => ∫ x in A, g (x, y) ∂μ)
      (IntegrableOn.locallyIntegrableOn hH) (fun ζ h1 h2 h3 => by
        have hζ : IsTest1 d e ζ := ⟨h1, h2, h3⟩
        rw [← hζ.setIntegral_eq]
        obtain ⟨C, hC⟩ := hζ.bounded
        have hint : Integrable (fun q => g q * ζ q.2) ((μ.restrict A).prod ν) :=
          integrable_mul_bdd hgA (hζ.continuous.comp continuous_snd).aestronglyMeasurable
            (fun q => hC q.2)
        have h1 : ∫ y, (∫ x in A, g (x, y) ∂μ) * ζ y ∂ν =
            ∫ q, g q * ζ q.2 ∂((μ.restrict A).prod ν) := by
          rw [integral_prod_symm _ hint]
          exact integral_congr_ae (Eventually.of_forall fun y => (integral_mul_const _ _).symm)
        rw [← hν, h1, integral_prod _ hint]
        exact integral_eq_zero_of_ae (ae_restrict_of_ae (hstep1 ζ hζ)))
    exact (ae_restrict_iff' measurableSet_Ioo).2 key
  have hrect : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      ∫ q in A ×ˢ B, g q ∂(μ.prod ν) = 0 := by
    intro A B hA hB
    have hint : Integrable g ((μ.restrict A).prod (ν.restrict B)) := by
      rw [Measure.prod_restrict]
      exact hg.restrict
    rw [← Measure.prod_restrict, integral_prod_symm _ hint]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae (hstep2 A hA))
  have htot : ∫ q, g q ∂(μ.prod ν) = 0 := by
    have := hrect univ univ .univ .univ
    rwa [univ_prod_univ, Measure.restrict_univ] at this
  have hall : ∀ s : Set (ℝ × ℝ), MeasurableSet s → ∫ q in s, g q ∂(μ.prod ν) = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
      (generateFrom_prod (α := ℝ) (β := ℝ)).symm isPiSystem_prod with
    | empty => simp
    | basic t ht =>
      obtain ⟨A, hA, B, hB, rfl⟩ := ht
      exact hrect A B hA hB
    | compl t ht ih =>
      rw [setIntegral_compl ht hg, ih, htot, sub_zero]
    | iUnion f hdisj hm ih =>
      rw [integral_iUnion hm hdisj hg.integrableOn]
      simp [ih]
  exact hg.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => hall s hs

end Product

end PlanarASD.Means

end
