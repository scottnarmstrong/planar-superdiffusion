module

public import PlanarASD.Defs.Cells
public import PlanarASD.Defs.Particle
public import PlanarASD.Defs.Sobolev
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.PDE.Resolvent.Properties

/-! # The recursion in one square of side one

Tool for `DensityRecursion.Stmt`: the application of Lemma 5.7 in the small squares,
proof of Lemma 12.8. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace PlanarASD.RandomTime

open InverseAsm

variable {ν lam : ℝ} {ψ f u : Plane → ℝ} {p : Plane → Plane} {z c : Plane} {L l : ℝ}

theorem setIntegral_indicator_of_subset {S U : Set Plane} (hS : MeasurableSet S) (h : S ⊆ U)
    (g : Plane → ℝ) : ∫ x in U, S.indicator g x = ∫ x in S, g x := by
  rw [setIntegral_indicator hS, inter_eq_right.2 h]

/-- The equation (12.24) in a smaller square. -/
theorem weakSolution_on (hψ : Continuous ψ) (hf : MemLp f 2 (volume.restrict (openSquare z L)))
    (hu : IsH10 (openSquare z L) u p)
    (h : ∀ φ, IsTest (openSquare z L) φ → lam * (∫ x in openSquare z L, u x * φ x) +
      ∫ x in openSquare z L, ⟪flux ν ψ p x, ∇ φ x⟫ = ∫ x in openSquare z L, f x * φ x)
    (hsub : openSquare c l ⊆ openSquare z L) :
    IsWeakSolution (openSquare c l) ν ψ (fun x => f x - lam * u x) u p := by
  have hSm := InverseAsm.measurableSet_openSquare c l
  refine ⟨H1Restrict.proof _ _ (InverseAsm.isOpen_openSquare c l) hsub u p hu.toIsH1,
    fun w r hw => ?_⟩
  have hw' := H10Extend.proof _ _ (InverseAsm.isOpen_openSquare c l)
    (InverseAsm.isOpen_openSquare z L) hsub w r hw
  have h1 := Resolvent.solution_eqn hψ hf hu h hw'
  have e1 : ∀ g : Plane → ℝ, ∫ x in openSquare z L, g x * (openSquare c l).indicator w x =
      ∫ x in openSquare c l, g x * w x := fun g => by
    rw [← setIntegral_indicator_of_subset hSm hsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ openSquare c l <;> simp [hx]
  have e2 : ∫ x in openSquare z L, ⟪flux ν ψ p x, (openSquare c l).indicator r x⟫ =
      ∫ x in openSquare c l, ⟪flux ν ψ p x, r x⟫ := by
    rw [← setIntegral_indicator_of_subset hSm hsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ openSquare c l <;> simp [hx]
  rw [e1, e1, e2] at h1
  have hle : volume.restrict (openSquare c l) ≤ volume.restrict (openSquare z L) :=
    Measure.restrict_mono hsub le_rfl
  have i1 := Resolvent.integrable_mul_of_memLp (hf.mono_measure hle) hw.memLp
  have i2 := Resolvent.integrable_mul_of_memLp (hu.memLp.mono_measure hle) hw.memLp
  have e3 : ∫ x in openSquare c l, (f x - lam * u x) * w x =
      (∫ x in openSquare c l, f x * w x) - lam * ∫ x in openSquare c l, u x * w x := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul lam)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
  rw [e3]
  linarith

/-- The variance identity in a square. -/
theorem integral_sq_eq (hl : 0 < l) (hu : MemLp u 2 (volume.restrict (openSquare c l))) :
    ∫ x in openSquare c l, u x ^ 2 =
      (∫ x in openSquare c l, (u x - ⨍ y in openSquare c l, u y) ^ 2) +
        (l ^ 2)⁻¹ * (∫ x in openSquare c l, u x) ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (openSquare c l)) :=
    ⟨by simpa using (InverseAsm.volume_openSquare_ne_top c hl).lt_top⟩
  have h1 : ⨍ y in openSquare c l, u y = (l ^ 2)⁻¹ * ∫ y in openSquare c l, u y := by
    rw [setAverage_square c hl, smul_eq_mul]
  have hui : Integrable u (volume.restrict (openSquare c l)) := hu.integrable one_le_two
  set m := ⨍ y in openSquare c l, u y with hm
  have h2 : ∫ x in openSquare c l, (u x - m) ^ 2 =
      (∫ x in openSquare c l, u x ^ 2) - 2 * m * (∫ x in openSquare c l, u x) + l ^ 2 * m ^ 2 := by
    have e : ∀ x, (u x - m) ^ 2 = u x ^ 2 - 2 * m * u x + m ^ 2 := fun x => by ring
    simp only [e]
    have i1 : Integrable (fun x => u x ^ 2 - 2 * m * u x) (volume.restrict (openSquare c l)) :=
      hu.integrable_sq.sub (hui.const_mul _)
    rw [integral_add i1 (integrable_const _),
      integral_sub hu.integrable_sq (hui.const_mul _), integral_const_mul, integral_const,
      measureReal_restrict_apply_univ, volume_real_openSquare c hl, smul_eq_mul]
  rw [h2, h1]
  field_simp
  ring

/-- One small square, proof of Lemma 12.8. -/
theorem exists_cell_bound : ∃ C : ℝ, 0 < C ∧ ∀ (c : Plane) (l ν ε : ℝ) (ψ g u : Plane → ℝ)
    (p : Plane → Plane), 0 < l → 0 < ν → Continuous ψ →
    MemLp g 2 (volume.restrict (openSquare c l)) →
    IsWeakSolution (openSquare c l) ν (fun x => -ψ x) g u p →
    (l * cellSumK c l ν ψ) ^ 2 ≤ ε →
    ∫ x in openSquare c l, u x ^ 2 ≤ C * ε * (ν * ∫ x in openSquare c l, ‖p x‖ ^ 2) +
      C * ε ^ 2 * (∫ x in openSquare c l, g x ^ 2) +
      (l ^ 2)⁻¹ * (∫ x in openSquare c l, u x) ^ 2 := by
  obtain ⟨C, hC, h⟩ := SourceOsc.proof
  refine ⟨2 * C ^ 2, by positivity, fun c l ν ε ψ g u p hl hν hψ hg hu hε => ?_⟩
  have h1 := h c l ν hl hν (fun x => -ψ x) g hψ.neg.continuousOn hg u p hu
  rw [(BKBounds.proof c l ν hl hν ψ hψ.continuousOn).2.2.2.2.2.2.2] at h1
  rw [integral_sq_eq hl hu.memLp]
  refine add_le_add ?_ le_rfl
  set m := ⨍ y in openSquare c l, u y
  rw [setAverage_square c hl, setAverage_square c hl, setAverage_square c hl] at h1
  simp only [smul_eq_mul] at h1
  set K := cellSumK c l ν ψ
  set V := ∫ x in openSquare c l, (u x - m) ^ 2
  have hV0 : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  have hG0 : 0 ≤ ∫ x in openSquare c l, ‖p x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hF0 : 0 ≤ ∫ x in openSquare c l, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  set G := ∫ x in openSquare c l, ‖p x‖ ^ 2
  set F := ∫ x in openSquare c l, g x ^ 2
  have hl2 : 0 < (l ^ 2)⁻¹ := by positivity
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (by positivity)] at h2
  have h3 : (C * l * K * √(ν * ((l ^ 2)⁻¹ * G)) + C * l ^ 2 * K ^ 2 * √((l ^ 2)⁻¹ * F)) ^ 2 ≤
      2 * (C * l * K * √(ν * ((l ^ 2)⁻¹ * G))) ^ 2 +
        2 * (C * l ^ 2 * K ^ 2 * √((l ^ 2)⁻¹ * F)) ^ 2 := add_sq_le.trans (by linarith)
  have e1 : (C * l * K * √(ν * ((l ^ 2)⁻¹ * G))) ^ 2 =
      (l ^ 2)⁻¹ * (C ^ 2 * (l * K) ^ 2 * (ν * G)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have e2 : (C * l ^ 2 * K ^ 2 * √((l ^ 2)⁻¹ * F)) ^ 2 =
      (l ^ 2)⁻¹ * (C ^ 2 * ((l * K) ^ 2) ^ 2 * F) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [e1, e2] at h3
  have h4 : V ≤ 2 * (C ^ 2 * (l * K) ^ 2 * (ν * G)) + 2 * (C ^ 2 * ((l * K) ^ 2) ^ 2 * F) := by
    refine le_of_mul_le_mul_left ?_ hl2
    linarith
  have h5 : C ^ 2 * (l * K) ^ 2 * (ν * G) ≤ C ^ 2 * ε * (ν * G) := by gcongr
  have h6 : C ^ 2 * ((l * K) ^ 2) ^ 2 * F ≤ C ^ 2 * ε ^ 2 * F := by gcongr
  linarith

/-- The side of the small squares, (12.26). -/
theorem exists_side {A κ θ lam : ℝ} (hA : 1 ≤ A) (hκ : κ ∈ Ioc (0 : ℝ) 1) (hθ : 0 < θ)
    (hlam : 1 ≤ lam) : ∃ j : ℕ, A ^ 2 * ((3 : ℝ) ^ j) ^ (-θ) ≤ κ / lam ∧
      (9 : ℝ) ^ j ≤ 9 * (A ^ 2 * lam / κ) ^ (2 / θ) := by
  classical
  have hκ0 := hκ.1
  have hlam0 : 0 < lam := by linarith
  have hB : 1 ≤ A ^ 2 * lam / κ := by
    rw [le_div_iff₀ hκ0, one_mul]
    have h1 : 1 ≤ A ^ 2 := one_le_pow₀ hA
    nlinarith [hκ.2]
  have hex : ∃ j : ℕ, A ^ 2 * ((3 : ℝ) ^ j) ^ (-θ) ≤ κ / lam := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((A ^ 2 * lam / κ) ^ (1 / θ))
      (by norm_num : (1 : ℝ) < 3)
    refine ⟨j, ?_⟩
    have h1 := Real.rpow_le_rpow (by positivity) hj.le hθ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg (by positivity), le_div_iff₀ hlam0, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hκ0] at h1
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | i
  · have := Real.one_le_rpow hB (by positivity : 0 ≤ 2 / θ)
    rw [pow_zero]
    linarith
  · have h1 := Nat.find_min hex (m := i) (by omega)
    rw [not_le, Real.rpow_neg (by positivity), div_lt_iff₀ hlam0, ← div_eq_mul_inv,
      div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h1
    have h2 : ((3 : ℝ) ^ i) ^ θ ≤ A ^ 2 * lam / κ := by
      rw [le_div_iff₀ hκ0, mul_comm]
      exact h1.le
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 2 / θ)
    rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hθ.ne', Real.rpow_two] at h3
    have h4 : (9 : ℝ) ^ (i + 1) = 9 * ((3 : ℝ) ^ i) ^ 2 := by
      rw [pow_succ, ← pow_mul, mul_comm i 2, pow_mul]; norm_num [mul_comm]
    rw [h4]
    linarith

/-- One square of side one, proof of Lemma 12.8. -/
theorem exists_square_bound : ∃ C : ℝ, 0 < C ∧ ∀ (z c : Plane) (L ν lam κ A α : ℝ)
    (ψ f u : Plane → ℝ) (p : Plane → Plane), 0 < ν → 1 ≤ lam → κ ∈ Ioc (0 : ℝ) 1 → 1 ≤ A →
    0 < 2 - 2 * α → Continuous ψ → MemLp f 2 (volume.restrict (openSquare z L)) →
    IsH10 (openSquare z L) u p →
    (∀ φ, IsTest (openSquare z L) φ → lam * (∫ x in openSquare z L, u x * φ x) +
      ∫ x in openSquare z L, ⟪flux ν (fun x => -ψ x) p x, ∇ φ x⟫ =
        ∫ x in openSquare z L, f x * φ x) →
    openSquare c 1 ⊆ openSquare z L → 0 ≤ᵐ[volume.restrict (openSquare c 1)] u →
    ∫ x in openSquare c 1, u x ≤ 1 →
    (∀ (j : ℕ) (k : Fin 2 → Fin (3 ^ j)),
      cellSumK (subCentre c 1 (3 ^ j) k) (1 / 3 ^ j) ν ψ ≤ A * ((3 : ℝ) ^ j) ^ α) →
    ∫ x in openSquare c 1, u x ^ 2 ≤ C * (κ / lam) * (ν * ∫ x in openSquare c 1, ‖p x‖ ^ 2) +
      C * (κ / lam) ^ 2 * (∫ x in openSquare c 1, (f x - lam * u x) ^ 2) +
      9 * (A ^ 2 * lam / κ) ^ (2 / (2 - 2 * α)) * ∫ x in openSquare c 1, u x := by
  obtain ⟨C, hC, h⟩ := exists_cell_bound
  refine ⟨C, hC, fun z c L ν lam κ A α ψ f u p hν hlam hκ hA hα hψ hf hu heq hsub hu0 hu1 hK => ?_⟩
  obtain ⟨j, hj1, hj2⟩ := exists_side hA hκ hα hlam
  have hle : volume.restrict (openSquare c 1) ≤ volume.restrict (openSquare z L) :=
    Measure.restrict_mono hsub le_rfl
  have hfin : IsFiniteMeasure (volume.restrict (openSquare c 1)) :=
    ⟨by simpa using (InverseAsm.volume_openSquare_ne_top c one_pos).lt_top⟩
  have hgL : MemLp (fun x => f x - lam * u x) 2 (volume.restrict (openSquare z L)) :=
    hf.sub (hu.memLp.const_mul lam)
  have huL := hu.memLp.mono_measure hle
  have hui : IntegrableOn u (openSquare c 1) := huL.integrable one_le_two
  have hs : (0 : ℝ) < 1 / 3 ^ j := by positivity
  -- one small square
  have hcell : ∀ k : Fin 2 → Fin (3 ^ j), ∫ x in cell c 1 j k, u x ^ 2 ≤
      C * (κ / lam) * (ν * ∫ x in cell c 1 j k, ‖p x‖ ^ 2) +
      C * (κ / lam) ^ 2 * (∫ x in cell c 1 j k, (f x - lam * u x) ^ 2) +
      9 ^ j * ∫ x in cell c 1 j k, u x := by
    intro k
    have hks := cell_subset one_pos k (z := c)
    have hsk : openSquare (subCentre c 1 (3 ^ j) k) (1 / 3 ^ j) ⊆ openSquare z L := hks.trans hsub
    have hK0 : 0 ≤ cellSumK (subCentre c 1 (3 ^ j) k) (1 / 3 ^ j) ν ψ := by
      have h1 := (BKBounds.proof (subCentre c 1 (3 ^ j) k) (1 / 3 ^ j) ν hs hν ψ
        hψ.continuousOn).2.2
      exact (Real.sqrt_nonneg _).trans (h1.1.trans h1.2.1)
    have hε : (1 / 3 ^ j * cellSumK (subCentre c 1 (3 ^ j) k) (1 / 3 ^ j) ν ψ) ^ 2 ≤ κ / lam := by
      refine le_trans ?_ hj1
      have h1 : 1 / 3 ^ j * cellSumK (subCentre c 1 (3 ^ j) k) (1 / 3 ^ j) ν ψ ≤
          1 / 3 ^ j * (A * ((3 : ℝ) ^ j) ^ α) := mul_le_mul_of_nonneg_left (hK j k) hs.le
      refine (pow_le_pow_left₀ (mul_nonneg hs.le hK0) h1 2).trans (le_of_eq ?_)
      have e : ((3 : ℝ) ^ j) ^ (-(2 - 2 * α)) = (1 / 3 ^ j) ^ 2 * (((3 : ℝ) ^ j) ^ α) ^ 2 := by
        rw [show -(2 - 2 * α) = -2 + α * 2 by ring, Real.rpow_add (by positivity),
          Real.rpow_neg (by positivity), Real.rpow_mul (by positivity), Real.rpow_two,
          Real.rpow_two, one_div, inv_pow]
      rw [e]
      ring
    have h2 := h _ _ ν (κ / lam) ψ _ u p hs hν hψ (hgL.mono_measure
      (Measure.restrict_mono hsk le_rfl)) (weakSolution_on hψ.neg hf hu heq hsk) hε
    have h3 : 0 ≤ ∫ x in cell c 1 j k, u x :=
      integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hks hu0)
    have h4 : ∫ x in cell c 1 j k, u x ≤ 1 :=
      (setIntegral_mono_set hui hu0 hks.eventuallyLE).trans hu1
    refine h2.trans (add_le_add le_rfl ?_)
    have e : (((1 : ℝ) / 3 ^ j) ^ 2)⁻¹ = 9 ^ j := by
      rw [one_div, inv_pow, inv_inv, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change (∫ x in cell c 1 j k, u x) ^ 2 ≤ ∫ x in cell c 1 j k, u x
    rw [sq]
    exact mul_le_of_le_one_left h3 h4
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hcell k
  have i1 : IntegrableOn (fun x => ‖p x‖ ^ 2) (openSquare c 1) :=
    (hu.gradMemLp.mono_measure hle).integrable_norm_pow two_ne_zero
  have i2 : IntegrableOn (fun x => (f x - lam * u x) ^ 2) (openSquare c 1) :=
    (hgL.mono_measure hle).integrable_sq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← integral_cells one_pos j huL.integrable_sq,
    ← integral_cells one_pos j i1, ← integral_cells one_pos j i2,
    ← integral_cells one_pos j hui] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right hj2 (integral_nonneg_of_ae hu0)

end PlanarASD.RandomTime
