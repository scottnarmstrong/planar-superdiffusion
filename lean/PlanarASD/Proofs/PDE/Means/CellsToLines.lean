module

public import PlanarASD.Proofs.PDE.Means.Jumps
public import PlanarASD.Proofs.PDE.Means.LinesToSquare

/-! Proof of `CellsToLines.Stmt`: from the oscillations in the squares of `𝒟_j(S)` to the fractional
energies on the horizontal and vertical lines. It replaces (5.7) and the first half of Lemma 5.6,
without the Fourier series of the proof of Lemma 5.5. The translation of length
`τ ∈ (3^{-(m+1)}, 3^{-m}]` is estimated by the two errors of the means of generation `m` and by
their jumps, `Jumps.lean`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.Means

variable {α β : ℝ}

lemma cm_congr_ae {f f' : ℝ × ℝ → ℝ} (h : f =ᵐ[volume.restrict (box α β 1)] f') (j : ℕ) :
    cm α β 1 j f = cm α β 1 j f' := by
  funext q
  unfold cm
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ⨍ y in qcell α β 1 j k, f y = ⨍ y in qcell α β 1 j k, f' y := by
    refine average_congr (ae_restrict_of_ae_restrict_of_subset ?_ h)
    exact qcell_subset zero_le_one k
  rw [this]

/-- The translation estimate. -/
lemma incr_le_of_cells {A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθ2 : θ ≠ 1 / 2)
    {f g : ℝ × ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (volume.restrict (box α β 1)))
    (hg : MemLp g 2 (volume.restrict (box α β 1)))
    (hor : ∀ᵐ y ∂volume.restrict (Ioo β (β + 1)),
      LineAC α (α + 1) (fun x => f (x, y)) (fun x => g (x, y)))
    (hosc : ∀ j, l2 (volume.restrict (box α β 1)) (f - cm α β 1 j f) ≤
      A * ((3 : ℝ) ^ (-θ)) ^ j) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    incr α 1 (Ioo β (β + 1)) f τ ≤
      ENNReal.ofReal (9 * (6 + 3 * jumpC ((3 : ℝ) ^ (-θ)) ^ 2) * A ^ 2 * τ ^ (2 * θ)) := by
  set ρ : ℝ := (3 : ℝ) ^ (-θ) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hr : √3 * ρ ≠ 1 := by
    have e : √3 * ρ = (3 : ℝ) ^ (1 / 2 - θ) := by
      rw [Real.sqrt_eq_rpow, hρ, ← Real.rpow_add (by norm_num), ← sub_eq_add_neg]
    rw [e]
    intro h
    have h1 := congrArg Real.log h
    rw [Real.log_rpow (by norm_num), Real.log_one] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hθ2 (by linarith)
    · exact (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne' h2
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one hτ.1 hτ.2.le
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  have hτm : τ ≤ 1 / 3 ^ m := by rwa [div_pow, one_pow] at hm2
  set S := cm α β 1 m f with hS
  set E := f - S with hE
  have hSm : Measurable S := measurable_cm f
  have hEm : Measurable E := hfm.sub hSm
  have hEL : MemLp E 2 (volume.restrict (box α β 1)) := hf.sub (memLp_cm α β 1 m f _ 2)
  set D := dom α β τ with hD
  have hDbox : D ⊆ box α β 1 := dom_subset hτ.1.le
  -- the translation
  set T : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ => x + τ) id with hT
  have hTq : ∀ q : ℝ × ℝ, T q = (q.1 + τ, q.2) := fun q => rfl
  have hmp : MeasurePreserving T volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume τ).prod (MeasurePreserving.id volume)
  have hemb : MeasurableEmbedding T :=
    (measurableEmbedding_addRight τ).prodMap MeasurableEmbedding.id
  set D' : Set (ℝ × ℝ) := Ioo (α + τ) (α + 1) ×ˢ Ioo β (β + 1) with hD'
  have hpre : T ⁻¹' D' = D := by
    rw [hT, hD', preimage_prod_map_prod, preimage_add_const_Ioo, preimage_id, add_sub_cancel_right,
      hD, dom]
  have hD'box : D' ⊆ box α β 1 :=
    Set.prod_mono (Ioo_subset_Ioo (by linarith [hτ.1]) le_rfl) Subset.rfl
  -- the three terms
  have hE2 : Integrable (fun q => E q ^ 2) (volume.restrict (box α β 1)) := hEL.integrable_sq
  have hX : ∫ q in box α β 1, E q ^ 2 ≤ (A * ρ ^ m) ^ 2 := by
    rw [← sq_l2]
    exact pow_le_pow_left₀ (l2_nonneg _ _) (hosc m) 2
  have i1 : IntegrableOn (fun q => E (T q) ^ 2) D := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).2 (IntegrableOn.mono_set hE2 hD'box)
  have i2 : IntegrableOn (fun q => E q ^ 2) D := IntegrableOn.mono_set hE2 hDbox
  have b1 : ∫ q in D, E (T q) ^ 2 ≤ (A * ρ ^ m) ^ 2 := by
    rw [← hpre]
    refine (hmp.setIntegral_preimage_emb hemb (fun q => E q ^ 2) D').le.trans (le_trans ?_ hX)
    exact setIntegral_mono_set hE2 (Filter.Eventually.of_forall fun q => sq_nonneg _)
      (LE.le.eventuallySubset hD'box)
  have b2 : ∫ q in D, E q ^ 2 ≤ (A * ρ ^ m) ^ 2 :=
    (setIntegral_mono_set hE2 (Filter.Eventually.of_forall fun q => sq_nonneg _)
      (LE.le.eventuallySubset hDbox)).trans hX
  set B : ℝ := ∑ k : Idx m, |⨍ y in qcell α β 1 m k, f y| with hB
  have hSb : ∀ q, |S q| ≤ B := fun q => abs_cm_le f q
  have i3 : IntegrableOn (fun q => (S (T q) - S q) ^ 2) D := by
    refine (memLp_of_bdd ((hSm.comp hemb.measurable).sub hSm) (B := B + B)
      fun q => ?_).integrable_sq
    exact (abs_sub _ _).trans (add_le_add (hSb _) (hSb _))
  have b3 : ∫ q in D, (S (T q) - S q) ^ 2 ≤ (jumpC ρ * A * ρ ^ m) ^ 2 := by
    have hstep := setIntegral_dom_step (α := α) (β := β) hSm hSb
      (c := fun K => ⨍ y in qcell α β 1 m K, f y) (fun K q hq => cm_of_mem zero_le_one f hq)
      hτ.1.le hτm
    simp only [hTq]
    rw [hD, hstep]
    refine le_trans ?_ (jumpSq_le hA hρ0 hρ1 hr hfm hgm hf hg hor hosc m)
    rw [jumpSq]
    refine Finset.sum_le_sum fun K _ => ?_
    have h0 : (0 : ℝ) ≤ 1 / 3 ^ m := by positivity
    rw [mul_pow, sq (1 / 3 ^ m : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτm h0) (sq_nonneg _)
  -- together
  have hpt : ∀ q, (f (q.1 + τ, q.2) - f q) ^ 2 ≤
      3 * (E (T q) ^ 2) + 3 * (E q ^ 2) + 3 * ((S (T q) - S q) ^ 2) := by
    intro q
    have e : f (q.1 + τ, q.2) - f q = E (T q) - E q + (S (T q) - S q) := by
      simp only [hE, Pi.sub_apply, hTq]
      ring
    rw [e]
    nlinarith [sq_nonneg (E (T q) + E q), sq_nonneg (E (T q) - (S (T q) - S q)),
      sq_nonneg (E q + (S (T q) - S q))]
  have j1 : Integrable (fun q => 3 * (E (T q) ^ 2)) (volume.restrict D) := i1.const_mul 3
  have j2 : Integrable (fun q => 3 * (E q ^ 2)) (volume.restrict D) := i2.const_mul 3
  have j3 : Integrable (fun q => 3 * ((S (T q) - S q) ^ 2)) (volume.restrict D) := i3.const_mul 3
  have hint : Integrable (fun q => 3 * (E (T q) ^ 2) + 3 * (E q ^ 2) +
      3 * ((S (T q) - S q) ^ 2)) (volume.restrict D) := (j1.add j2).add j3
  have hfi : Integrable (fun q => (f (q.1 + τ, q.2) - f q) ^ 2) (volume.restrict D) := by
    refine hint.mono'
      (((hfm.comp hemb.measurable).sub hfm).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt q
  have hmain : ∫ q in D, (f (q.1 + τ, q.2) - f q) ^ 2 ≤
      (6 + 3 * jumpC ρ ^ 2) * A ^ 2 * (ρ ^ m) ^ 2 := by
    refine (integral_mono hfi hint hpt).trans ?_
    have j12 : Integrable (fun q => 3 * (E (T q) ^ 2) + 3 * (E q ^ 2)) (volume.restrict D) :=
      j1.add j2
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul]
    rw [mul_pow] at b1 b2
    rw [mul_pow, mul_pow] at b3
    nlinarith [b1, b2, b3]
  have hρm : ρ ^ m ≤ 3 * τ ^ θ := by
    have h1 : (1 / 3 : ℝ) ^ m ≤ 3 * τ := by
      rw [pow_succ] at hm1
      linarith
    have e : ρ ^ m = ((1 / 3 : ℝ) ^ m) ^ θ := by
      rw [hρ, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), one_div,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [e]
    refine (Real.rpow_le_rpow (by positivity) h1 hθ.le).trans ?_
    rw [Real.mul_rpow (by norm_num) hτ.1.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hτ.1.le _)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1).trans (Real.rpow_one 3).le
  have hfin : ∫ q in D, (f (q.1 + τ, q.2) - f q) ^ 2 ≤
      9 * (6 + 3 * jumpC ρ ^ 2) * A ^ 2 * τ ^ (2 * θ) := by
    have e : τ ^ (2 * θ) = (τ ^ θ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le]
      congr 1
      push_cast
      ring
    refine hmain.trans ?_
    have h1 := pow_le_pow_left₀ (pow_nonneg hρ0 m) hρm 2
    have h2 : 0 ≤ (6 + 3 * jumpC ρ ^ 2) * A ^ 2 := by positivity
    refine (mul_le_mul_of_nonneg_left h1 h2).trans (le_of_eq ?_)
    rw [e]
    ring
  have hincr : incr α 1 (Ioo β (β + 1)) f τ =
      ENNReal.ofReal (∫ q in D, (f (q.1 + τ, q.2) - f q) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall fun q => sq_nonneg _)]
    unfold incr
    simp only [sq_abs]
    rfl
  rw [hincr]
  exact ENNReal.ofReal_le_ofReal hfin

/-- The energy on the horizontal lines. -/
lemma lines_le_of_cells {s A θ : ℝ} (hsθ : s < θ) (hA : 0 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hθ2 : θ ≠ 1 / 2) {f g : ℝ × ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (volume.restrict (box α β 1)))
    (hg : MemLp g 2 (volume.restrict (box α β 1)))
    (hor : ∀ᵐ y ∂volume.restrict (Ioo β (β + 1)),
      LineAC α (α + 1) (fun x => f (x, y)) (fun x => g (x, y)))
    (hosc : ∀ j, l2 (volume.restrict (box α β 1)) (f - cm α β 1 j f) ≤
      A * ((3 : ℝ) ^ (-θ)) ^ j) :
    ∫⁻ y in Ioo β (β + 1), ∫⁻ x in Ioo α (α + 1), ∫⁻ x' in Ioo α (α + 1),
        ENNReal.ofReal (|f (x, y) - f (x', y)| ^ 2 / |x - x'| ^ (1 + 2 * s)) ≤
      ENNReal.ofReal (9 * (6 + 3 * jumpC ((3 : ℝ) ^ (-θ)) ^ 2) / (θ - s) * A ^ 2) := by
  have h := lintegral_lines_le (a := α) (l := 1) (s := s)
    (M := 9 * (6 + 3 * jumpC ((3 : ℝ) ^ (-θ)) ^ 2) * A ^ 2) (q := 2 * θ) one_pos
    (by positivity) (by linarith) (J := Ioo β (β + 1)) hfm
    (fun τ hτ => incr_le_of_cells hA hθ hθ1 hθ2 hfm hgm hf hg hor hosc hτ)
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [Real.one_rpow, mul_one]
  have : θ - s ≠ 0 := by linarith
  have : 2 * θ - 2 * s ≠ 0 := by linarith
  field_simp

/-! ### The exchange of the two coordinates -/

lemma measurePreserving_swap_box (α β : ℝ) :
    MeasurePreserving Prod.swap (volume.restrict (box β α 1)) (volume.restrict (box α β 1)) := by
  rw [restrict_box, restrict_box]
  exact Measure.measurePreserving_swap

lemma cm_swap (f : ℝ × ℝ → ℝ) (j : ℕ) (q : ℝ × ℝ) :
    cm β α 1 j (fun q => f q.swap) q = cm α β 1 j f q.swap := by
  set σ : Idx j ≃ Idx j := Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _) with hσ
  have h0 : ∀ k : Idx j, σ k 0 = k 1 := by
    intro k
    simp [hσ]
  have h1 : ∀ k : Idx j, σ k 1 = k 0 := by
    intro k
    simp [hσ]
  have hq : ∀ k : Idx j, qcell β α 1 j (σ k) = Prod.swap ⁻¹' qcell α β 1 j k := by
    intro k
    simp only [qcell, box, h0, h1, preimage_swap_prod]
  have hav : ∀ k : Idx j, ⨍ y in qcell β α 1 j (σ k), f y.swap = ⨍ y in qcell α β 1 j k, f y := by
    intro k
    have hsw : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
      Measure.measurePreserving_swap
    have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
      MeasurableEquiv.prodComm.measurableEmbedding
    rw [setAverage_eq, setAverage_eq, measureReal_qcell zero_le_one,
      measureReal_qcell zero_le_one, hq, hsw.setIntegral_preimage_emb hemb f]
  unfold cm
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hav, hq]
  rfl

lemma l2_osc_swap {f : ℝ × ℝ → ℝ} (j : ℕ) :
    l2 (volume.restrict (box β α 1))
        ((fun q => f q.swap) - cm β α 1 j (fun q => f q.swap)) =
      l2 (volume.restrict (box α β 1)) (f - cm α β 1 j f) := by
  unfold l2
  congr 1
  have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  rw [← (measurePreserving_swap_box α β).integral_comp hemb
    (fun q => (f - cm α β 1 j f) q ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [Pi.sub_apply, cm_swap]

end PlanarASD.Means

namespace PlanarASD

open Means

/-- From the oscillations in the squares to the energies on the lines. -/
theorem CellsToLines.proof : CellsToLines.Stmt := by
  intro s θ₀ hs hsθ₀ hθ₀1
  obtain ⟨θ, hsθ, hθθ₀, hθ2⟩ : ∃ θ : ℝ, s < θ ∧ θ ≤ θ₀ ∧ θ ≠ 1 / 2 := by
    by_cases h : θ₀ = 1 / 2
    · exact ⟨(s + θ₀) / 2, by linarith, by linarith, fun h' => by linarith⟩
    · exact ⟨θ₀, hsθ₀, le_rfl, h⟩
  have hθ : 0 < θ := hs.trans hsθ
  have hθ1 : θ ≤ 1 := hθθ₀.trans hθ₀1
  set K : ℝ := 9 * (6 + 3 * jumpC ((3 : ℝ) ^ (-θ)) ^ 2) / (θ - s) with hK
  have hK0 : 0 < K := div_pos (by positivity) (by linarith)
  refine ⟨2 * K, by positivity, fun z A u p hA h hosc => ?_⟩
  set α := z 0 - 1 / 2 with hα
  set β := z 1 - 1 / 2 with hβ
  have hS := (sqH1_of_isH1 one_pos h).1
  rw [← hα, ← hβ] at hS
  set μ := volume.restrict (box α β 1) with hμ
  have hu : AEStronglyMeasurable (fun q => u (pt q)) μ := hS.memLp.aestronglyMeasurable
  set f := hu.mk _ with hf
  set g₁ := hS.memLp₁.aestronglyMeasurable.mk _ with hg₁
  set g₂ := hS.memLp₂.aestronglyMeasurable.mk _ with hg₂
  have hfm : Measurable f := hu.stronglyMeasurable_mk.measurable
  have hg1m : Measurable g₁ := hS.memLp₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg2m : Measurable g₂ := hS.memLp₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfe : (fun q => u (pt q)) =ᵐ[μ] f := hu.ae_eq_mk
  have h1e : (fun q => p (pt q) 0) =ᵐ[μ] g₁ := hS.memLp₁.aestronglyMeasurable.ae_eq_mk
  have h2e : (fun q => p (pt q) 1) =ᵐ[μ] g₂ := hS.memLp₂.aestronglyMeasurable.ae_eq_mk
  have hfL : MemLp f 2 μ := hS.memLp.ae_eq hfe
  have hg1L : MemLp g₁ 2 μ := hS.memLp₁.ae_eq h1e
  have hg2L : MemLp g₂ 2 μ := hS.memLp₂.ae_eq h2e
  set I := volume.restrict (Ioo α (α + 1)) with hI
  set J := volume.restrict (Ioo β (β + 1)) with hJ
  have hbox : μ = I.prod J := restrict_box α β 1
  have hsw : MeasurePreserving Prod.swap (J.prod I) (I.prod J) := Measure.measurePreserving_swap
  have hfe' : ∀ᵐ q ∂I.prod J, u (pt q) = f q := hbox ▸ hfe
  have h1e' : ∀ᵐ q ∂I.prod J, p (pt q) 0 = g₁ q := hbox ▸ h1e
  have h2e' : ∀ᵐ q ∂I.prod J, p (pt q) 1 = g₂ q := hbox ▸ h2e
  have hhor : ∀ᵐ y ∂J, LineAC α (α + 1) (fun x => f (x, y)) (fun x => g₁ (x, y)) := by
    have e1 : ∀ᵐ y ∂J, ∀ᵐ x ∂I, u (pt (x, y)) = f (x, y) :=
      Measure.ae_ae_of_ae_prod (hsw.quasiMeasurePreserving.ae hfe')
    have e2 : ∀ᵐ y ∂J, ∀ᵐ x ∂I, p (pt (x, y)) 0 = g₁ (x, y) :=
      Measure.ae_ae_of_ae_prod (hsw.quasiMeasurePreserving.ae h1e')
    filter_upwards [hS.hor, e1, e2] with y hy h1 h2
    exact hy.congr h1 h2
  have hver : ∀ᵐ x ∂I, LineAC β (β + 1) (fun y => f (x, y)) (fun y => g₂ (x, y)) := by
    have e1 : ∀ᵐ x ∂I, ∀ᵐ y ∂J, u (pt (x, y)) = f (x, y) := Measure.ae_ae_of_ae_prod hfe'
    have e2 : ∀ᵐ x ∂I, ∀ᵐ y ∂J, p (pt (x, y)) 1 = g₂ (x, y) := Measure.ae_ae_of_ae_prod h2e'
    filter_upwards [hS.ver, e1, e2] with x hx h1 h2
    exact hx.congr h1 h2
  -- the oscillations in coordinates
  have hoscf : ∀ j, l2 μ (f - cm α β 1 j f) ≤ A * ((3 : ℝ) ^ (-θ)) ^ j := by
    intro j
    have h1 := hosc j
    rw [setIntegral_openSquare, ← hα, ← hβ, ← hμ] at h1
    have h2 : ∫ q in box α β 1, (f - cm α β 1 j f) q ^ 2 =
        ∫ q in box α β 1, (u (pt q) - cellMean z 1 j u (pt q)) ^ 2 := by
      refine integral_congr_ae (hfe.mono fun q hq => ?_)
      simp only [Pi.sub_apply]
      rw [cellMean_pt, ← hα, ← hβ, cm_congr_ae hfe, show u (pt q) = f q from hq]
    have h3 : (3 : ℝ) ^ (-(2 * θ₀ * j)) ≤ (((3 : ℝ) ^ (-θ)) ^ j) ^ 2 := by
      rw [← pow_mul, ← Real.rpow_natCast ((3 : ℝ) ^ (-θ)), ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have := mul_le_mul_of_nonneg_right hθθ₀ (Nat.cast_nonneg (α := ℝ) j)
      nlinarith
    rw [l2, Real.sqrt_le_iff]
    refine ⟨mul_nonneg hA (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _), ?_⟩
    rw [hμ, h2, mul_pow]
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg A))
  have H := lines_le_of_cells (α := α) (β := β) hsθ hA hθ hθ1 hθ2 hfm hg1m hfL hg1L hhor hoscf
  have hemb := measurePreserving_swap_box α β
  have V := lines_le_of_cells (α := β) (β := α) (f := fun q => f q.swap)
    (g := fun q => g₂ q.swap) hsθ hA hθ hθ1 hθ2 (hfm.comp measurable_swap)
    (hg2m.comp measurable_swap) (hfL.comp_measurePreserving hemb)
    (hg2L.comp_measurePreserving hemb) hver
    (fun j => (l2_osc_swap (α := α) (β := β) (f := f) j).le.trans (hoscf j))
  simp only [Prod.swap_prod_mk] at V
  rw [sideInterval_eq, sideInterval_eq, ← hα, ← hβ, horizontalEnergy_congr hfe',
    verticalEnergy_congr hfe']
  rw [← hK] at H V
  refine (add_le_add H V).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hK0.le (sq_nonneg A)) (mul_nonneg hK0.le (sq_nonneg A))]
  congr 1
  ring

end PlanarASD

end
