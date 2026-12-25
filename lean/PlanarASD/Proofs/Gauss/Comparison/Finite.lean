module

public import PlanarASD.Defs.Field
public import PlanarASD.Proofs.Gauss.Comparison.StdNormal
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import PlanarASD.Proofs.Gauss.Comparison.Density
import PlanarASD.Proofs.Gauss.Comparison.Moments
import PlanarASD.Proofs.Gauss.Comparison.TwoMeasures
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration

/-! # Lemma 6.6 for finitely many variables

Tool for `Comparison`: the two bounds for events of finitely many
variables `W (e i)`, where the vectors `e i` are orthonormal in each of the `k` spaces. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace PlanarASD.Comparison

variable {k N : ℕ} {κ : Fin k × Fin N → Type} [∀ s, Fintype (κ s)]
  {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω}
  {W : H → Ω → ℝ}

/-- The values of an isonormal family on finitely many vectors are a Gaussian vector. -/
theorem hasGaussianLaw_family (hW : IsIsonormal W P) {ι : Type*} [Fintype ι] (e : ι → H) :
    HasGaussianLaw (fun ω i => W (e i) ω) P := by
  classical
  have h : HasGaussianLaw (fun ω (i : (Finset.univ : Finset ι)) => W (e i) ω) P :=
    (hW.isGaussianProcess.comp_right e).hasGaussianLaw Finset.univ
  exact h.map_fun (ContinuousLinearMap.pi fun i : ι =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Finset.univ : Finset ι) => ℝ)
      ⟨i, Finset.mem_univ i⟩)

/-- The values on finitely many orthonormal vectors are a standard normal vector. -/
theorem map_family_eq (hW : IsIsonormal W P) {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → H)
    (he : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) :
    P.map (fun ω i => W (e i) ω) = stdNormal ι :=
  map_eq_pi_of_diagonal (hasGaussianLaw_family hW e) (fun i => hW.integral_eq_zero _) (fun _ => 1)
    fun i j => by rw [hW.integral_mul, he]; simp

private theorem hasGaussianLaw_product [IsProbabilityMeasure P] (hW : IsIsonormal W P)
    (e : (Σ s, κ s) → H) :
    HasGaussianLaw (fun (ω : Fin k → Ω) i => W (e i) (ω i.1.1)) (Measure.pi fun _ => P) := by
  classical
  let G : Fin k → Ω → (Σ s, κ s) → ℝ := fun a ω i => if i.1.1 = a then W (e i) ω else 0
  have hGm : ∀ a, Measurable (G a) := fun a => measurable_pi_iff.2 fun i => by
    by_cases h : i.1.1 = a
    · simp only [G, h, ite_true]; exact hW.measurable _
    · simp only [G, h, ite_false]; exact measurable_const
  have hG : ∀ a, HasGaussianLaw (G a) P := fun a => by
    have h := (hasGaussianLaw_family hW e).map_fun (ContinuousLinearMap.pi fun i : Σ s, κ s =>
      if i.1.1 = a then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Σ s, κ s => ℝ) i else 0)
    refine h.congr (.of_forall fun ω => funext fun i => ?_)
    by_cases h : i.1.1 = a <;> simp [G, h]
  have hG' : ∀ a, HasGaussianLaw (fun ω : Fin k → Ω => G a (ω a)) (Measure.pi fun _ => P) :=
    fun a => by
      refine ⟨((hGm a).comp (measurable_pi_apply a)).aemeasurable, ?_⟩
      have := (hG a).isGaussian_map
      rw [← (measurePreserving_eval (fun _ : Fin k => P) a).map_eq,
        Measure.map_map (hGm a) (measurable_pi_apply a)] at this
      exact this
  have hind : iIndepFun (fun a (ω : Fin k → Ω) => G a (ω a)) (Measure.pi fun _ => P) :=
    iIndepFun_pi (X := G) fun a => (hGm a).aemeasurable
  refine (hind.hasGaussianLaw_fun_sum hG').congr (.of_forall fun ω => funext fun i => ?_)
  simp [G, Finset.sum_apply]

private theorem map_product_eq [IsProbabilityMeasure P] [∀ s, DecidableEq (κ s)]
    (hW : IsIsonormal W P) (e : (Σ s, κ s) → H)
    (he : ∀ i j, i.1.1 = j.1.1 → ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) :
    (Measure.pi fun _ : Fin k => P).map (fun ω i => W (e i) (ω i.1.1)) = stdNormal (Σ s, κ s) := by
  have hev : ∀ (a : Fin k) (g : Ω → ℝ), Measurable g →
      ∫ ω : Fin k → Ω, g (ω a) ∂(Measure.pi fun _ => P) = ∫ ω, g ω ∂P := fun a g hg => by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin k => P) a).map_eq]
    exact (integral_map (measurable_pi_apply a).aemeasurable hg.aestronglyMeasurable).symm
  refine map_eq_pi_of_diagonal (hasGaussianLaw_product hW e)
    (fun i => (hev _ _ (hW.measurable _)).trans (hW.integral_eq_zero _)) (fun _ => 1) fun i j => ?_
  by_cases h : i.1.1 = j.1.1
  · rw [h, hev j.1.1 (fun ω => W (e i) ω * W (e j) ω) ((hW.measurable _).mul (hW.measurable _)),
      hW.integral_mul, he i j h]
    simp
  · have hind : iIndepFun (fun a (ω : Fin k → Ω) => ω a) (Measure.pi fun _ => P) :=
      iIndepFun_pi (X := fun _ : Fin k => id) fun _ => aemeasurable_id
    have h2 := (hind.indepFun h).comp (hW.measurable (e i)) (hW.measurable (e j))
    have h3 := h2.integral_fun_mul_eq_mul_integral
      ((hW.measurable _).comp (measurable_pi_apply _)).aestronglyMeasurable
      ((hW.measurable _).comp (measurable_pi_apply _)).aestronglyMeasurable
    simp only [Function.comp_apply] at h3
    rw [h3, hev _ _ (hW.measurable _), hW.integral_eq_zero, zero_mul, ite_eq_right]
    rintro rfl
    exact h rfl

/-- The densities of pairs of blocks under a product law, proof of Lemma 6.6. -/
private theorem pair_bound (hW : IsIsonormal W P) (e : (Σ s, κ s) → H) {A : ℝ}
    (Q : Fin k → Measure Ω) [∀ a, IsProbabilityMeasure (Q a)]
    (hQ : ∀ s : Fin k × Fin N, (Q s.1).map (fun ω m => W (e ⟨s, m⟩) ω) ≤
      ENNReal.ofReal (Real.exp (A * (1 + (s.2 : ℕ)))) • stdNormal (κ s))
    (s s' : Fin k × Fin N) (h : s.1 ≠ s'.1) (F : (κ s → ℝ) × (κ s' → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ y, F (fun m => y ⟨s, m⟩, fun n => y ⟨s', n⟩)
        ∂(Measure.pi Q).map (fun (ω : Fin k → Ω) (i : Σ s, κ s) => W (e i) (ω i.1.1)) ≤
      ENNReal.ofReal (Real.exp (A * (2 + (s.2 : ℕ) + (s'.2 : ℕ)))) *
        ∫⁻ q, F q ∂(stdNormal (κ s)).prod (stdNormal (κ s')) := by
  let Y : ∀ s, Ω → κ s → ℝ := fun s ω m => W (e ⟨s, m⟩) ω
  have hY : ∀ s, Measurable (Y s) := fun s => measurable_pi_iff.2 fun m => hW.measurable _
  have hYd : Measurable fun (ω : Fin k → Ω) (i : Σ s, κ s) => W (e i) (ω i.1.1) :=
    measurable_pi_iff.2 fun i => (hW.measurable _).comp (measurable_pi_apply _)
  have hm : ∀ s, Measurable fun ω : Fin k → Ω => Y s (ω s.1) :=
    fun s => (hY s).comp (measurable_pi_apply _)
  have hFm : Measurable fun y : (Σ s, κ s) → ℝ =>
      F (fun m => y ⟨s, m⟩, fun n => y ⟨s', n⟩) := hF.comp (by fun_prop)
  rw [lintegral_map hFm hYd]
  have hind : iIndepFun (fun a (ω : Fin k → Ω) => ω a) (Measure.pi Q) :=
    iIndepFun_pi (X := fun _ : Fin k => id) fun _ => aemeasurable_id
  have h2 : IndepFun (fun ω : Fin k → Ω => Y s (ω s.1)) (fun ω => Y s' (ω s'.1)) (Measure.pi Q) :=
    (hind.indepFun h).comp (hY s) (hY s')
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (hm s).aemeasurable (hm s').aemeasurable).1 h2
  have h4 : ∀ s, (Measure.pi Q).map (fun ω => Y s (ω s.1)) = (Q s.1).map (Y s) := fun s => by
    rw [← (measurePreserving_eval Q s.1).map_eq, Measure.map_map (hY s) (measurable_pi_apply _)]
    rfl
  rw [h4, h4] at h3
  calc _ = ∫⁻ q, F q ∂((Q s.1).map (Y s)).prod ((Q s'.1).map (Y s')) := by
        rw [← h3, lintegral_map hF ((hm s).prodMk (hm s'))]
    _ ≤ ∫⁻ q, F q ∂(ENNReal.ofReal (Real.exp (A * (1 + (s.2 : ℕ)))) • stdNormal (κ s)).prod
          (ENNReal.ofReal (Real.exp (A * (1 + (s'.2 : ℕ)))) • stdNormal (κ s')) := by
        have : SFinite (ENNReal.ofReal (Real.exp (A * (1 + (s'.2 : ℕ)))) • stdNormal (κ s')) := by
          infer_instance
        exact lintegral_mono' (Measure.prod_mono (hQ s) (hQ s')) le_rfl
    _ = _ := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, lintegral_smul_measure,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, smul_eq_mul]
        congr 4
        ring

/-- The product law on the product event is a multiple of the product of the conditional laws. -/
private theorem restrict_pi_eq [IsProbabilityMeasure P] {E : Fin k → Set Ω}
    (hE : ∀ a, P (E a) ≠ 0) :
    (Measure.pi fun _ : Fin k => P).restrict (Set.univ.pi E) =
      (∏ a, P (E a)) • Measure.pi fun a => P[|E a] := by
  rw [Measure.restrict_pi_pi]
  have : ∀ a, IsProbabilityMeasure P[|E a] := fun a => cond_isProbabilityMeasure (hE a)
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (hE a) (measure_ne_top _ _), one_mul]

/-- Lemma 6.6 for finitely many variables, before the passage to all variables. -/
theorem exists_finite_comparison (k : ℕ) {K₀ θ : ℝ} (hK : 0 < K₀) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : H → Ω → ℝ),
      IsIsonormal W P → ∀ (N : ℕ) (κ : Fin k × Fin N → Type) [∀ s, Fintype (κ s)]
      [∀ s, DecidableEq (κ s)] (e : (Σ s, κ s) → H) (A δ : ℝ), 1 ≤ A → 0 < δ → A * δ ≤ c →
      (∀ i j, i.1.1 = j.1.1 → ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) →
      (∀ s s', s.1 ≠ s'.1 → ∑ m, ∑ n, ⟪e ⟨s, m⟩, e ⟨s', n⟩⟫_ℝ ^ 2 ≤
        (K₀ * (δ * θ ^ (s.2 : ℕ) * θ ^ (s'.2 : ℕ))) ^ 2) →
      ∀ E : Fin k → Set Ω, (∀ a, MeasurableSet (E a)) → (∀ a, P (E a) ≠ 0) →
      (∀ (s : Fin k × Fin N) (S : Set (κ s → ℝ)), MeasurableSet S →
        P ({ω | (fun m => W (e ⟨s, m⟩) ω) ∈ S} ∩ E s.1) ≤
          ENNReal.ofReal (Real.exp (A * (1 + (s.2 : ℕ)))) *
            P {ω | (fun m => W (e ⟨s, m⟩) ω) ∈ S} * P (E s.1)) →
      ∀ U : Set ((Σ s, κ s) → ℝ), MeasurableSet U →
        let D := ∏ a, P (E a)
        let p := P {ω | (fun i => W (e i) ω) ∈ U}
        let V := {ω : Fin k → Ω | (fun i : Σ s, κ s => W (e i) (ω i.1.1)) ∈ U}
        let π := Measure.pi fun _ : Fin k => P
        π (V ∩ Set.univ.pi E) ^ 2 ≤ ENNReal.ofReal C * D * p ∧
          p ≤ (ENNReal.ofReal C * D * π (V ∩ Set.univ.pi E)) ^ (1 / 2 : ℝ) +
            (ENNReal.ofReal C * π (V ∩ (Set.univ.pi E)ᶜ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨c, C, hc, hC, main⟩ := exists_moment_bound k hK hθ hθ1
  refine ⟨c, C, hc, hC, ?_⟩
  intro H Ω _ _ _ P _ W hW N κ _ _ e A δ hA hδ hAδ he hHS E hE hE0 hdens U hU D p V π
  classical
  let T : Matrix (Σ s, κ s) (Σ s, κ s) ℝ :=
    fun i j => if i.1.1 = j.1.1 then 0 else ⟪e i, e j⟫_ℝ
  obtain ⟨hT4, hmom⟩ := main N κ T A δ hA hδ hAδ
    (fun s s' h m n => by simp [T, h])
    (fun s s' h => by simpa only [T, h, ite_false] using hHS s s' h)
  obtain ⟨f, hf, hlaw, hbound⟩ := exists_density (P := P) (T := T)
    (Matrix.IsSymm.ext fun i j => by
      by_cases h : i.1.1 = j.1.1
      · simp [T, h]
      · simp only [T, h, Ne.symm h, ite_false]; exact real_inner_comm _ _)
    (fun i => by simp [T]) hT4 (hasGaussianLaw_family hW e) (fun i => hW.integral_eq_zero _)
    (fun i j => by
      rw [hW.integral_mul]
      by_cases h : i.1.1 = j.1.1
      · simp [T, h, he i j h]
      · have : i ≠ j := fun h' => h (by rw [h'])
        simp [T, h, this])
  let Yd : (Fin k → Ω) → (Σ s, κ s) → ℝ := fun ω i => W (e i) (ω i.1.1)
  have hYd : Measurable Yd :=
    measurable_pi_iff.2 fun i => (hW.measurable _).comp (measurable_pi_apply _)
  have hYm : Measurable fun ω i => W (e i) ω := measurable_pi_iff.2 fun i => hW.measurable _
  have hπ : π.map Yd = stdNormal (Σ s, κ s) := map_product_eq hW e he
  have hblock : ∀ s, P.map (fun ω m => W (e ⟨s, m⟩) ω) = stdNormal (κ s) := fun s =>
    map_family_eq hW (fun m => e ⟨s, m⟩) fun m n => by
      rw [he ⟨s, m⟩ ⟨s, n⟩ rfl]; simp
  have hYs : ∀ s, Measurable fun ω (m : κ s) => W (e ⟨s, m⟩) ω :=
    fun s => measurable_pi_iff.2 fun m => hW.measurable _
  -- the moments under a product law
  have hmom' : ∀ Q : Fin k → Measure Ω, (∀ a, IsProbabilityMeasure (Q a)) →
      (∀ s : Fin k × Fin N, (Q s.1).map (fun ω m => W (e ⟨s, m⟩) ω) ≤
        ENNReal.ofReal (Real.exp (A * (1 + (s.2 : ℕ)))) • stdNormal (κ s)) →
      ∫⁻ y, ENNReal.ofReal (Real.exp (2 * |f y|)) ∂(Measure.pi Q).map Yd ≤ ENNReal.ofReal C := by
    intro Q hQp hQ
    refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (hbound y))) ?_
    exact hmom _ ((Measure.isProbabilityMeasure_map_iff hYd.aemeasurable).2 inferInstance)
      fun s s' h F hF => pair_bound hW e Q hQ s s' h F hF
  have hEm : MeasurableSet (Set.univ.pi E) := MeasurableSet.univ_pi hE
  have hM1 : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * |f y|))
      ∂(π.restrict (Set.univ.pi E)).map Yd ≤ ENNReal.ofReal C * D := by
    rw [restrict_pi_eq hE0, Measure.map_smul _ hYd.aemeasurable,
      lintegral_smul_measure, smul_eq_mul, mul_comm]
    refine mul_le_mul_left (hmom' _ (fun a => cond_isProbabilityMeasure (hE0 a)) fun s => ?_) _
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.map_apply (hYs s) hS, Measure.smul_apply, smul_eq_mul, ← hblock,
      Measure.map_apply (hYs s) hS, cond_apply (hE s.1)]
    calc _ ≤ (P (E s.1))⁻¹ * (ENNReal.ofReal (Real.exp (A * (1 + (s.2 : ℕ)))) *
            P {ω | (fun m => W (e ⟨s, m⟩) ω) ∈ S} * P (E s.1)) := by
          rw [Set.inter_comm]; exact mul_le_mul_right (hdens s S hS) _
      _ = _ := by
          rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel (hE0 s.1) (measure_ne_top _ _), mul_one]
          rfl
  have hM2 : ∫⁻ y, ENNReal.ofReal (Real.exp (2 * |f y|))
      ∂(π.restrict (Set.univ.pi E)ᶜ).map Yd ≤ ENNReal.ofReal C := by
    refine le_trans (lintegral_mono' (Measure.map_mono Measure.restrict_le_self hYd) le_rfl) ?_
    refine hmom' (fun _ => P) (fun _ => inferInstance) fun s => ?_
    rw [hblock]
    refine Measure.le_iff.2 fun S _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    refine le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    positivity
  have hsum : (π.restrict (Set.univ.pi E)).map Yd + (π.restrict (Set.univ.pi E)ᶜ).map Yd =
      stdNormal (Σ s, κ s) := by
    rw [← Measure.map_add _ _ hYd, Measure.restrict_add_restrict_compl hEm, hπ]
  have hval : ∀ B : Set (Fin k → Ω), (π.restrict B).map Yd U = π (V ∩ B) := fun B => by
    rw [Measure.map_apply hYd hU, Measure.restrict_apply (hYd hU)]; rfl
  have hp : p = ((π.restrict (Set.univ.pi E)).map Yd +
      (π.restrict (Set.univ.pi E)ᶜ).map Yd).withDensity
        (fun y => ENNReal.ofReal (Real.exp (f y))) U := by
    rw [hsum, ← hlaw, Measure.map_apply hYm hU]; rfl
  rw [hp, ← hval, ← hval]
  exact ⟨sq_le_withDensity hf hM1 hU, withDensity_le hf hM1 hM2 hU⟩

end PlanarASD.Comparison
