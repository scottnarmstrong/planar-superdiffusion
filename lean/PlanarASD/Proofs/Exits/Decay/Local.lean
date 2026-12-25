module

public import PlanarASD.Defs.Units
public import PlanarASD.Defs.Cost
public import PlanarASD.Proofs.Process.Square.Space
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.PDE.Spaces.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The bounds in the mesh squares

Tool for Proposition 13.7: the fluctuations of a solution in the mesh squares, summed
over the squares; the flux tested with the pair `(V, q)`; the mean of a function in a square. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarASD.Decay

open SquareSemi

variable {U : Set Plane}

theorem sq_norm_HU {a : HU U} {f : Plane → ℝ} (ha : a =ᵐ[volume.restrict U] f) :
    ‖a‖ ^ 2 = ∫ x in U, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_HU ha ha]
  simp only [sq]

theorem sq_norm_KU {a : KU U} {f : Plane → Plane} (ha : a =ᵐ[volume.restrict U] f) :
    ‖a‖ ^ 2 = ∫ x in U, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_KU ha ha]
  simp only [real_inner_self_eq_norm_sq]

theorem integrable_inner {p q : Plane → Plane} (hp : MemLp p 2 (volume.restrict U))
    (hq : MemLp q 2 (volume.restrict U)) :
    Integrable (fun x => ⟪p x, q x⟫) (volume.restrict U) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hp.toLp p) (hq.toLp q)).congr ?_
  filter_upwards [hp.coeFn_toLp, hq.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- The inequality of Cauchy and Schwarz for fields. -/
theorem sq_integral_inner_le {p q : Plane → Plane} (hp : MemLp p 2 (volume.restrict U))
    (hq : MemLp q 2 (volume.restrict U)) :
    (∫ x in U, ⟪p x, q x⟫) ^ 2 ≤ (∫ x in U, ‖p x‖ ^ 2) * ∫ x in U, ‖q x‖ ^ 2 := by
  rw [← sq_norm_KU hp.coeFn_toLp, ← sq_norm_KU hq.coeFn_toLp,
    ← inner_KU hp.coeFn_toLp hq.coeFn_toLp, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem sq_integral_mul_le {p q : Plane → ℝ} (hp : MemLp p 2 (volume.restrict U))
    (hq : MemLp q 2 (volume.restrict U)) :
    (∫ x in U, p x * q x) ^ 2 ≤ (∫ x in U, p x ^ 2) * ∫ x in U, q x ^ 2 := by
  rw [← sq_norm_HU hp.coeFn_toLp, ← sq_norm_HU hq.coeFn_toLp,
    ← inner_HU hp.coeFn_toLp hq.coeFn_toLp, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

variable {ν M : ℝ} {ψ : Plane → ℝ}

/-- A solution in `U` is a solution in a smaller set. -/
theorem isWeakSolution_mono (hs : Stream U ψ M) (hU : IsOpen U) {S : Set Plane} (hS : IsOpen S)
    (hSU : S ⊆ U) {x : HU U × KU U} (hx : x ∈ V U) {f : HU U}
    (he : ∀ y ∈ V U, form ν hs x.2 y.2 = ⟪f, y.1⟫) : IsWeakSolution S ν ψ f x.1 x.2 where
  toIsH1 := (mem_V.1 hx).toIsH1.mono hS hSU
  eqn w p hw := by
    have h1 := hw.extend hS hU hSU
    have h2 := he _ (mk_mem_V h1)
    rw [← integral_flux hs (ae_eq_refl _) h1.gradMemLp.coeFn_toLp,
      inner_HU (ae_eq_refl _) h1.memLp.coeFn_toLp] at h2
    have hm := hS.measurableSet
    have e1 : ∀ y, ⟪flux ν ψ x.2 y, S.indicator p y⟫ =
        S.indicator (fun y => ⟪flux ν ψ x.2 y, p y⟫) y := fun y => by
      by_cases hy : y ∈ S <;> simp [hy]
    have e2 : ∀ y, f y * S.indicator w y = S.indicator (fun y => f y * w y) y := fun y => by
      by_cases hy : y ∈ S <;> simp [hy]
    simp only [e1, e2] at h2
    rwa [setIntegral_indicator hm, setIntegral_indicator hm, inter_eq_self_of_subset_right hSU]
      at h2

/-- (13.7) summed over the mesh squares, proof of Proposition 13.7. -/
theorem sum_fluct_le {γ α ξ r l : ℝ} (hs : Stream (bigSquare r) ψ M)
    (hrel : RelaxesAt γ α ξ r ν ψ) (hl : IsTriadic l) (hl1 : l ≤ 1) {K : Finset (Fin 2 → ℤ)}
    (hK : ∀ k ∈ K, meshSquare l k ⊆ closedSquare 0 (2 * (r ^ 2)⁻¹) ∧
      openSquare (meshCentre l k) l ⊆ bigSquare r)
    (hsum : ∀ f : Plane → ℝ, IntegrableOn f (bigSquare r) →
      ∫ x in bigSquare r, f x = ∑ k ∈ K, ∫ x in openSquare (meshCentre l k) l, f x)
    {x : HU (bigSquare r) × KU (bigSquare r)} (hx : x ∈ V (bigSquare r)) {f : HU (bigSquare r)}
    (he : ∀ y ∈ V (bigSquare r), form ν hs x.2 y.2 = ⟪f, y.1⟫) :
    ∑ k ∈ K, ∫ y in openSquare (meshCentre l k) l,
        (x.1 y - ⨍ y' in openSquare (meshCentre l k) l, x.1 y') ^ 2 ≤
      r ^ (-ξ) * (relaxTime γ α r l * (ν * ‖x.2‖ ^ 2) + relaxTime γ α r l ^ 2 * ‖f‖ ^ 2) := by
  have hU : IsOpen (bigSquare r) := InverseAsm.isOpen_openSquare _ _
  rw [sq_norm_KU (ae_eq_refl x.2), sq_norm_HU (ae_eq_refl f),
    hsum _ ((Lp.memLp x.2).integrable_norm_pow two_ne_zero),
    hsum _ (Lp.memLp f).integrable_sq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  exact hrel l k hl hl1 (hK k hk).1 f x.1 x.2
    ((Lp.memLp f).mono_measure (Measure.restrict_mono (hK k hk).2 le_rfl))
    (isWeakSolution_mono hs hU (InverseAsm.isOpen_openSquare _ _) (hK k hk).2 hx he)

/-- A bounded field with compact support in `U` and without divergence is orthogonal to the
gradients of `H¹₀(U)`, proof of Proposition 13.7. -/
theorem integral_inner_eq_zero {q : Plane → Plane}
    (hq : MemLp q 2 (volume.restrict U)) (hq0 : ∀ x ∉ U, q x = 0)
    (hdiv : ∀ φ, IsTest univ φ → ∫ x, ⟪q x, ∇ φ x⟫ = 0) {x : HU U × KU U} (hx : x ∈ V U) :
    ∫ y in U, ⟪x.2 y, q y⟫ = 0 := by
  rw [← inner_KU (ae_eq_refl _) hq.coeFn_toLp]
  refine V_induction (P := fun x => ⟪x.2, hq.toLp q⟫ = 0)
    (isClosed_eq (continuous_snd.inner continuous_const) continuous_const) (fun φ hφ => ?_) hx
  rw [inner_KU (coeFn_testGrad hφ) hq.coeFn_toLp,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hq0 y hy, inner_zero_right],
    ← hdiv φ ⟨hφ.contDiff, hφ.compact, subset_univ _⟩]
  exact integral_congr_ae (Eventually.of_forall fun y => real_inner_comm _ _)

/-- (13.29), proof of Proposition 13.7: the flux of an element of `H¹₀(U)` tested with `V`, for a
pair `(V, q)` in `S` with the cost at most `κ`. -/
theorem sq_form_test_le {f : C(Plane, ℝ)} (hν : 0 < ν) (hs : Stream U (fun y => -f y) M)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) {S : Set Plane} (hSU : S ⊆ U)
    {W : Plane → ℝ} {q : Plane → Plane}
    (hW : IsTest S W) (hqm : Measurable q) (hqb : ∃ C, ∀ x, ‖q x‖ ≤ C) (hqs : tsupport q ⊆ S)
    (hdiv : ∀ φ, IsTest univ φ → ∫ x, ⟪q x, ∇ φ x⟫ = 0) {κ : ℝ}
    (hκ : ∫ x in S, costDensity ν f (∇ W) q x ≤ κ) {x : HU U × KU U} (hx : x ∈ V U) :
    form ν hs x.2 (testGrad (hW.mono hSU)) ^ 2 ≤ 2 * κ * (ν * ∫ y in S, ‖x.2 y‖ ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have hfinS : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using (hb.subset hSU).measure_lt_top⟩
  have hq0 : ∀ y ∉ S, q y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hqs h)
  obtain ⟨C, hC⟩ := hqb
  have hqL : ∀ (μ : Measure Plane) [IsFiniteMeasure μ], MemLp q 2 μ := fun μ _ =>
    MemLp.of_bound hqm.aestronglyMeasurable C (Eventually.of_forall hC)
  set A : Plane → Plane := fun y => ν • ∇ W y + f y • rot (∇ W y) with hA
  have hAc : Continuous A := (hW.continuous_gradient.const_smul ν).add
    (f.continuous.smul (continuous_rot'.comp hW.continuous_gradient))
  have hA0 : ∀ y ∉ S, A y = 0 := fun y hy => by
    have : rot (0 : Plane) = 0 := by ext i; fin_cases i <;> simp [rot]
    rw [hA]
    simp only [hW.gradient_eq_zero_of_notMem hy, this, smul_zero, add_zero]
  have hAcs : HasCompactSupport A := by
    refine HasCompactSupport.of_support_subset_isCompact hW.compact fun y hy => ?_
    by_contra h
    have : rot (0 : Plane) = 0 := by ext i; fin_cases i <;> simp [rot]
    refine hy ?_
    have h0 : ∇ W y = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) h, map_zero]
    simp only [hA, h0, this, smul_zero, add_zero]
  obtain ⟨C', hC'⟩ := hAcs.exists_bound_of_continuous hAc
  have hAL : ∀ (μ : Measure Plane) [IsFiniteMeasure μ], MemLp A 2 μ := fun μ _ =>
    MemLp.of_bound hAc.aestronglyMeasurable C' (Eventually.of_forall hC')
  have hp : MemLp x.2 2 (volume.restrict S) :=
    (Lp.memLp x.2).mono_measure (Measure.restrict_mono hSU le_rfl)
  -- the flux
  have e1 : form ν hs x.2 (testGrad (hW.mono hSU)) = ∫ y in S, ⟪x.2 y, A y - q y⟫ := by
    rw [← integral_flux hs (ae_eq_refl x.2) (coeFn_testGrad (hW.mono hSU))]
    have h0 := integral_inner_eq_zero (hqL _) (fun y hy => hq0 y fun h => hy (hSU h)) hdiv hx
    have h1 : ∀ y, ⟪flux ν (fun y => -f y) x.2 y, ∇ W y⟫ = ⟪x.2 y, A y⟫ := fun y => by
      rw [flux, hA]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [inner_rot_swap, real_inner_comm (x.2 y) (rot (∇ W y))]
      ring
    have h2 : ∫ y in U, ⟪x.2 y, A y - q y⟫ = ∫ y in U, ⟪x.2 y, A y⟫ := by
      simp only [inner_sub_right]
      rw [integral_sub (integrable_inner (Lp.memLp x.2) (hAL _))
        (integrable_inner (Lp.memLp x.2) (hqL _)), h0, sub_zero]
    simp only [h1]
    rw [← h2]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hSU
      fun y hy => ?_)
    rw [hA0 y hy.2, hq0 y hy.2, sub_zero, inner_zero_right]
  -- the cost
  have hcost : ∀ y, ‖A y - q y‖ ^ 2 ≤ 2 * ν * costDensity ν f (∇ W) q y := fun y => by
    have h1 : A y - q y = ν • ∇ W y - (q y - f y • rot (∇ W y)) := by rw [hA]; module
    have h2 := norm_sub_le (ν • ∇ W y) (q y - f y • rot (∇ W y))
    rw [norm_smul, Real.norm_of_nonneg hν.le] at h2
    rw [h1, costDensity]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have e : 2 * ν * (ν * ‖∇ W y‖ ^ 2 + ν⁻¹ * ‖q y - f y • rot (∇ W y)‖ ^ 2) =
        2 * (ν * ‖∇ W y‖) ^ 2 + 2 * ‖q y - f y • rot (∇ W y)‖ ^ 2 := by field_simp
    rw [e]
    nlinarith [sq_nonneg (ν * ‖∇ W y‖ - ‖q y - f y • rot (∇ W y)‖)]
  have hci : IntegrableOn (costDensity ν f (∇ W) q) S := by
    have a1 : MemLp (∇ W) 2 (volume.restrict S) := by
      obtain ⟨c, hc⟩ := hW.hasCompactSupport_gradient.exists_bound_of_continuous
        hW.continuous_gradient
      exact MemLp.of_bound hW.continuous_gradient.aestronglyMeasurable c (Eventually.of_forall hc)
    have a2 : MemLp (fun y => q y - f y • rot (∇ W y)) 2 (volume.restrict S) := by
      refine ((hqL (volume.restrict S)).sub
        ((hAL (volume.restrict S)).sub (a1.const_smul ν))).ae_eq
        (Eventually.of_forall fun y => ?_)
      simp [hA]
    exact ((a1.integrable_norm_pow two_ne_zero).const_mul ν).add
      ((a2.integrable_norm_pow two_ne_zero).const_mul ν⁻¹)
  have h3 : ∫ y in S, ‖A y - q y‖ ^ 2 ≤ 2 * ν * κ := by
    refine (integral_mono (((hAL _).sub (hqL _)).integrable_norm_pow two_ne_zero)
      (hci.const_mul (2 * ν)) hcost).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
  rw [e1]
  refine (sq_integral_inner_le hp ((hAL _).sub (hqL _))).trans ?_
  calc (∫ y in S, ‖x.2 y‖ ^ 2) * ∫ y in S, ‖A y - q y‖ ^ 2
      ≤ (∫ y in S, ‖x.2 y‖ ^ 2) * (2 * ν * κ) :=
        mul_le_mul_of_nonneg_left h3 (integral_nonneg fun y => sq_nonneg _)
    _ = _ := by ring

/-- The mean of `w` in a square is controlled by `∫ V w` and the fluctuation, proof of
Proposition 13.7. -/
theorem integral_sq_le_of_test {z : Plane} {l a : ℝ} (hl : 0 < l) (ha : 0 < a) (ha1 : a ≤ 1)
    {W w : Plane → ℝ} (hW : Continuous W) (hW1 : ∀ x, W x ∈ Icc (0 : ℝ) 1)
    (hWa : a * l ^ 2 ≤ ∫ x in openSquare z l, W x)
    (hw : MemLp w 2 (volume.restrict (openSquare z l))) :
    ∫ x in openSquare z l, w x ^ 2 ≤
      (a ^ 2)⁻¹ * (2 * (l ^ 2)⁻¹ * (∫ x in openSquare z l, w x * W x) ^ 2 +
        3 * ∫ x in openSquare z l, (w x - ⨍ y in openSquare z l, w y) ^ 2) := by
  have hfin := InverseAsm.isFiniteMeasure_square z hl
  set S := openSquare z l
  set m := ⨍ y in S, w y with hm
  have hS : volume.real S = l ^ 2 := InverseAsm.volume_real_openSquare z hl
  have hwi : IntegrableOn w S := hw.integrable one_le_two
  have hc : MemLp (fun _ : Plane => m) 2 (volume.restrict S) := memLp_const m
  have hd : MemLp (fun x => w x - m) 2 (volume.restrict S) := hw.sub hc
  have hWL : MemLp W 2 (volume.restrict S) :=
    MemLp.of_bound hW.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hW1 x).1]; exact (hW1 x).2)
  have hWi : IntegrableOn W S := hWL.integrable one_le_two
  have hm' : ∫ x in S, w x = l ^ 2 * m := by
    rw [hm, setAverage_eq, hS, smul_eq_mul]
    field_simp
  set Q := ∫ x in S, (w x - m) ^ 2 with hQ
  have e1 : ∫ x in S, w x ^ 2 = l ^ 2 * m ^ 2 + Q := by
    have : ∀ x, (w x - m) ^ 2 = w x ^ 2 - 2 * m * w x + m ^ 2 := fun x => by ring
    rw [hQ]
    simp only [this]
    have i1 : Integrable (fun x => w x ^ 2 - 2 * m * w x) (volume.restrict S) :=
      hw.integrable_sq.sub (hwi.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub hw.integrable_sq (hwi.const_mul _),
      integral_const_mul, hm', setIntegral_const, hS, smul_eq_mul]
    ring
  set J := ∫ x in S, w x * W x with hJ
  set R := ∫ x in S, (w x - m) * W x with hR
  have e2 : m * ∫ x in S, W x = J - R := by
    have i1 : Integrable (fun x => w x * W x) (volume.restrict S) := hw.integrable_mul hWL
    have i2 : Integrable (fun x => (w x - m) * W x) (volume.restrict S) := hd.integrable_mul hWL
    rw [hJ, hR, ← integral_sub i1 i2, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  have h1 : R ^ 2 ≤ Q * l ^ 2 := by
    refine (sq_integral_mul_le hd hWL).trans (mul_le_mul_of_nonneg_left ?_
      (integral_nonneg fun x => sq_nonneg _))
    have : ∫ x in S, W x ^ 2 ≤ ∫ _ in S, (1 : ℝ) :=
      integral_mono hWL.integrable_sq (integrable_const _) fun x =>
        pow_le_one₀ (hW1 x).1 (hW1 x).2
    rwa [setIntegral_const, hS, smul_eq_mul, mul_one] at this
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => sq_nonneg _
  have h2 : (a * l ^ 2) ^ 2 * m ^ 2 ≤ 2 * J ^ 2 + 2 * (Q * l ^ 2) := by
    have h3 : (a * l ^ 2) ^ 2 * m ^ 2 ≤ (m * ∫ x in S, W x) ^ 2 := by
      rw [mul_pow m, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hWa 2) (sq_nonneg _)
    rw [e2] at h3
    nlinarith [sq_nonneg (J + R)]
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
  rw [e1, le_inv_mul_iff₀ (by positivity)]
  have h4 : a ^ 2 * (l ^ 2 * m ^ 2) ≤ (l ^ 2)⁻¹ * (2 * J ^ 2 + 2 * (Q * l ^ 2)) := by
    rw [le_inv_mul_iff₀ (by positivity)]
    linarith
  have h5 : (l ^ 2)⁻¹ * (2 * J ^ 2 + 2 * (Q * l ^ 2)) = 2 * (l ^ 2)⁻¹ * J ^ 2 + 2 * Q := by
    field_simp
  rw [h5] at h4
  nlinarith [mul_le_mul_of_nonneg_right ha2 hQ0]

end PlanarASD.Decay
