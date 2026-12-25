module

public import PlanarASD.Proofs.Borderline.AssemblyLittle
public import PlanarASD.Statements.Borderline.Amplitude

/-! The loss at one depth, proof of Proposition 11.1, from Lemma 11.4 and the change of the law. -/

public section

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

/-! ## Geometry of one cell -/

theorem depthLen_add_three (j : ℕ) : depthLen (j + 3) = depthLen j / 27 := by
  simp only [depthLen, pow_add]; norm_num; ring

/-- §11.3: `|x - z_Q| ≤ l/30` for `x ∈ Q`. -/
theorem norm_sub_ringCentre_le {j : ℕ} {k : Fin 2 → ℤ} {x : Plane} (h : x ∈ ringCell j k) :
    ‖x - ringCentre j k‖ ≤ depthLen j / 30 := by
  have hl := depthLen_pos j
  have h0 := h 0
  have h1 := h 1
  rw [depthLen_add_three] at h0 h1
  rw [← abs_of_nonneg (by positivity : 0 ≤ depthLen j / 30), ← abs_of_nonneg (norm_nonneg _),
    ← sq_le_sq, InverseAsm.norm_sq_eq]
  simp only [PiLp.sub_apply, ringCentre, depthLen_add_three]
  have h2 := sq_le_sq' (by linarith [(abs_le.1 h0).1]) (abs_le.1 h0).2
  have h3 := sq_le_sq' (by linarith [(abs_le.1 h1).1]) (abs_le.1 h1).2
  nlinarith [sq_nonneg (depthLen j)]

theorem ringBump_apply (γ : ℝ) (χ : C(Plane, ℝ)) (K : ℝ) (j : ℕ) (k : Fin 2 → ℤ) (y : Plane) :
    ringBump γ χ K j k y =
      K * depthLen j ^ γ * χ ((depthLen j)⁻¹ • (y - ringCentre j k)) := rfl

theorem norm_inv_smul_sub {l : ℝ} (hl : 0 < l) (y z : Plane) : ‖l⁻¹ • (y - z)‖ = ‖y - z‖ / l := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le]; ring

section Bump
variable {γ : ℝ} {χ : C(Plane, ℝ)} {N : ℕ} {b : Fin N → Plane} {K : ℝ} {j : ℕ} {k : Fin 2 → ℤ}

theorem ringBump_eq_zero (hχ : IsRingShape χ b) {y : Plane}
    (h : 5 / 2 * depthLen j < ‖y - ringCentre j k‖) : ringBump γ χ K j k y = 0 := by
  have hl := depthLen_pos j
  rw [ringBump_apply, hχ.eq_zero _ fun h' => ?_, mul_zero]
  rw [norm_inv_smul_sub hl] at h'
  exact absurd ((div_le_iff₀ hl).1 h'.2) (not_le.2 h)

theorem ringBump_eq_top (hχ : IsRingShape χ b) {y : Plane}
    (h : |‖y - ringCentre j k‖ - 2 * depthLen j| ≤ depthLen j / 4) :
    ringBump γ χ K j k y = K * depthLen j ^ γ := by
  have hl := depthLen_pos j
  rw [ringBump_apply, hχ.eq_one _ ?_, mul_one]
  rw [norm_inv_smul_sub hl]
  have h1 : ‖y - ringCentre j k‖ / depthLen j - 2 =
      (‖y - ringCentre j k‖ - 2 * depthLen j) / depthLen j := by field_simp
  rw [h1, abs_div, abs_of_pos hl, div_le_iff₀ hl]
  linarith

/-- (11.22), proof of Proposition 11.1: the change does not affect the depths before `j`. -/
theorem isSeparatedAt_add_bump (hχ : IsRingShape χ b) {x : Plane} (hx : x ∈ ringCell j k) {i : ℕ}
    (hi : i < j) (f : C(Plane, ℝ)) (t : ℝ) :
    IsSeparatedAt ⇑(f + t • ringBump γ χ K j k) i x ↔ IsSeparatedAt f i x := by
  have hl := depthLen_pos j
  have hli : 3 * depthLen j ≤ depthLen i := by
    have h1 : depthLen (i + 1) = depthLen i / 3 := by simp only [depthLen, pow_succ]; ring
    linarith [depthLen_anti (show i + 1 ≤ j from hi)]
  have hc := norm_sub_ringCentre_le hx
  have key : ∀ a, 2 * depthLen i ≤ a →
      ⇑(f + t • ringBump γ χ K j k) '' Metric.sphere x a = f '' Metric.sphere x a := by
    intro a ha
    refine image_congr fun y hy => ?_
    rw [mem_sphere_iff_norm] at hy
    have h1 := norm_sub_le_norm_sub_add_norm_sub y (ringCentre j k) x
    rw [norm_sub_rev (ringCentre j k) x] at h1
    simp [ringBump_eq_zero (γ := γ) (K := K) hχ (show 5 / 2 * depthLen j < ‖y - ringCentre j k‖ by
      linarith)]
  rw [IsSeparatedAt, IsSeparatedAt, key _ le_rfl, key _ (by linarith [depthLen_pos i])]

/-- Towards (11.23): after the change with `|t| ≥ 1` the points of `Q` are separated at depth
`j`. -/
theorem isSeparatedAt_of_osc (hχ : IsRingShape χ b) {x : Plane} (hx : x ∈ ringCell j k)
    {f : C(Plane, ℝ)} (hosc : osc f (goodRing j k) < K * depthLen j ^ γ) {t : ℝ} (ht : 1 ≤ |t|) :
    IsSeparatedAt ⇑(f + t • ringBump γ χ K j k) j x := by
  have hl := depthLen_pos j
  have hc := norm_sub_ringCentre_le hx
  have hbd : Bornology.IsBounded (f '' goodRing j k) := by
    refine ((isCompact_closedBall (ringCentre j k) (5 * depthLen j)).image
      f.continuous).isBounded.subset (image_mono fun y hy => ?_)
    rw [mem_closedBall_iff_norm]; exact hy.2
  have hA0 : 0 < K * depthLen j ^ γ := lt_of_le_of_lt Metric.diam_nonneg hosc
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
  rw [mem_sphere_iff_norm] at hy hz
  have y1 := norm_sub_le_norm_sub_add_norm_sub y (ringCentre j k) x
  have y2 := norm_sub_le_norm_sub_add_norm_sub y x (ringCentre j k)
  have z1 := norm_sub_le_norm_sub_add_norm_sub z (ringCentre j k) x
  have z2 := norm_sub_le_norm_sub_add_norm_sub z x (ringCentre j k)
  rw [norm_sub_rev (ringCentre j k) x] at y1 z1
  have hd : dist (f z) (f y) ≤ osc f (goodRing j k) := Metric.dist_le_diam_of_mem hbd
    (mem_image_of_mem _ ⟨by linarith, by linarith⟩) (mem_image_of_mem _ ⟨by linarith, by linarith⟩)
  have e1 : ringBump γ χ K j k y = K * depthLen j ^ γ :=
    ringBump_eq_top hχ (abs_le.2 ⟨by linarith, by linarith⟩)
  have e2 : ringBump γ χ K j k z = 0 := ringBump_eq_zero hχ (by linarith)
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, e1, e2, smul_eq_mul, mul_zero,
    add_zero] at h
  rw [Real.dist_eq, h, add_sub_cancel_left, abs_mul, abs_of_pos hA0] at hd
  nlinarith

/-- (11.23), proof of Proposition 11.1: after the change `Q ∩ (T_j \ T_{j+1})` is `Q ∩ T_j[f]`. -/
theorem ringCell_inter_loss (hχ : IsRingShape χ b) (h5 : 5 ≤ j) {f : C(Plane, ℝ)}
    (hosc : osc f (goodRing j k) < K * depthLen j ^ γ) {t : ℝ} (ht : 1 ≤ |t|) :
    ringCell j k ∩ (unseparated ⇑(f + t • ringBump γ χ K j k) j \
      unseparated ⇑(f + t • ringBump γ χ K j k) (j + 1)) = ringCell j k ∩ unseparated f j := by
  ext x
  refine and_congr_right fun hx => ?_
  have h1 : x ∈ unseparated ⇑(f + t • ringBump γ χ K j k) j ↔ x ∈ unseparated f j :=
    and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi =>
      not_congr (isSeparatedAt_add_bump hχ hx hi f t)
  rw [Set.mem_sdiff, h1, and_iff_left]
  exact fun h => h.2 j h5 (Nat.lt_succ_self j) (isSeparatedAt_of_osc hχ hx hosc ht)

/-- `V_Q ⊆ B̄_{3l}(z_Q)`, proof of Proposition 11.1. -/
theorem coverSet_subset (hχ : IsRingShape χ b) :
    coverSet b j k ⊆ Metric.closedBall (ringCentre j k) (3 * depthLen j) := by
  have hl := depthLen_pos j
  refine iUnion_subset fun i x hx => ?_
  have h1 : (depthLen j)⁻¹ • (x - ringCentre j k) ∈ closedSquare (b i) (1 / 3) := fun a => by
    have h2 := hx a
    simp only [coverCentre, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h2 ⊢
    have h3 : (depthLen j)⁻¹ * (x a - ringCentre j k a) - b i a =
        (x a - (ringCentre j k a + depthLen j * b i a)) / depthLen j := by field_simp; ring
    rw [h3, abs_div, abs_of_pos hl, div_le_iff₀ hl]
    linarith
  have h2 := (hχ.square_subset i h1).2
  rw [norm_inv_smul_sub hl, div_le_iff₀ hl] at h2
  rwa [mem_closedBall_iff_norm]

theorem measurableSet_coverSet : MeasurableSet (coverSet b j k) :=
  MeasurableSet.iUnion fun _ => (InverseAsm.isCompact_closedSquare _ _).isClosed.measurableSet

/-- A point belongs to at most `163²` of the disks `B̄_{3l}(z_Q)`, proof of Proposition 11.1. -/
theorem tsum_ball_le (j : ℕ) (x : Plane) :
    ∑' k, (Metric.closedBall (ringCentre j k) (3 * depthLen j)).indicator (1 : Plane → ℝ≥0∞) x ≤
      26569 := by
  have hl := depthLen_pos j
  let c : Fin 2 → ℝ := fun i => x i / (depthLen j / 27) - 1 / 2
  let s : Finset (Fin 2 → ℤ) := Fintype.piFinset fun i => Finset.Icc ⌈c i - 81⌉ (⌈c i - 81⌉ + 162)
  have hs : ∀ k ∉ s,
      (Metric.closedBall (ringCentre j k) (3 * depthLen j)).indicator (1 : Plane → ℝ≥0∞) x = 0 := by
    intro k hk
    refine indicator_of_notMem (fun h => hk ?_) _
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_closedBall_iff_norm] at h
    have h1 := (PiLp.norm_apply_le (x - ringCentre j k) i).trans h
    rw [Real.norm_eq_abs, abs_le] at h1
    simp only [PiLp.sub_apply, ringCentre, meshCentre, depthLen_add_three] at h1
    have h2 : c i - k i = (x i - depthLen j / 27 * (k i + 1 / 2)) / (depthLen j / 27) := by
      simp only [c]; field_simp; ring
    have h3 : c i - k i ≤ 81 := by rw [h2, div_le_iff₀ (by positivity)]; linarith [h1.2]
    have h4 : -81 ≤ c i - k i := by rw [h2, le_div_iff₀ (by positivity)]; linarith [h1.1]
    rw [Finset.mem_Icc]
    refine ⟨Int.ceil_le.2 (by linarith), ?_⟩
    have h5 := Int.le_ceil (c i - 81)
    have : (k i : ℝ) ≤ ((⌈c i - 81⌉ + 162 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  rw [tsum_eq_sum hs]
  calc _ ≤ ∑ _k ∈ s, (1 : ℝ≥0∞) := Finset.sum_le_sum fun k _ => indicator_le_self' (by simp) x
    _ = 26569 := by
      rw [Finset.sum_const, Fintype.card_piFinset]
      have h : ∀ a : ℤ, (a + 162 + 1 - a).toNat = 163 := fun a => by omega
      simp only [Int.card_Icc, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      norm_num

end Bump

/-! ## Constants in the stream -/

theorem ringEnergy_add_const (hR : RingSolution.Stmt) {ν : ℝ} (hν : 0 < ν) (f : C(Plane, ℝ))
    (a : ℝ) (E : Set Plane) : ringEnergy ν ⇑(f + .const _ a) E = ringEnergy ν f E := by
  obtain ⟨⟨u, p, hu⟩, -, -, -, -, h⟩ := hR ν hν f
  rw [ringEnergy_eq hR hν hu E, ringEnergy_eq hR hν (f := f + .const _ a) (h a u p hu) E]

theorem unseparated_add_const (f : C(Plane, ℝ)) (a : ℝ) (n : ℕ) :
    unseparated ⇑(f + .const _ a) n = unseparated f n := by
  have h : ∀ s : Set Plane, ⇑(f + .const _ a) '' s = (fun y => y + a) '' (f '' s) := fun s => by
    rw [image_image]; rfl
  ext x
  simp only [unseparated, IsSeparatedAt, mem_ofPred_eq, h,
    disjoint_image_iff (add_left_injective a)]

/-! ## Mesh squares overlap in null sets -/

theorem tsum_measure_ringCell_le {m : Measure Plane} (hm : m ≪ volume) (j : ℕ) {E : Set Plane}
    (hE : MeasurableSet E) : ∑' k, m (ringCell j k ∩ E) ≤ m E := by
  have hl := depthLen_pos (j + 3)
  have hnull : ∀ k, volume (ringCell j k \ openSquare (ringCentre j k) (depthLen (j + 3))) = 0 := by
    intro k
    have hv : volume (ringCell j k) =
        volume (openSquare (ringCentre j k) (depthLen (j + 3))) := by
      rw [InverseAsm.volume_openSquare _ hl, ringCell, meshSquare, InverseAsm.closedSquare_eq,
        (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
          (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
      simp only [Fin.prod_univ_two, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    rw [measure_sdiff (show openSquare (ringCentre j k) (depthLen (j + 3)) ⊆ ringCell j k from
        InverseAsm.openSquare_subset_closed _ _)
      (InverseAsm.measurableSet_openSquare _ _).nullMeasurableSet
      (InverseAsm.volume_openSquare_ne_top _ hl), hv, tsub_self]
  have hle : ∀ k, m (ringCell j k ∩ E) ≤
      m (openSquare (ringCentre j k) (depthLen (j + 3)) ∩ E) := fun k => by
    refine measure_mono_ae ?_
    have h1 : ∀ᵐ x ∂m, x ∉ ringCell j k \ openSquare (ringCentre j k) (depthLen (j + 3)) :=
      measure_eq_zero_iff_ae_notMem.1 (hm (hnull k))
    filter_upwards [h1] with x hx hx'
    exact ⟨by_contra fun h => hx ⟨hx'.1, h⟩, hx'.2⟩
  refine (ENNReal.tsum_le_tsum hle).trans ?_
  rw [← measure_iUnion (fun k k' hkk' => ?_)
    fun k => (InverseAsm.measurableSet_openSquare _ _).inter hE]
  · exact measure_mono (iUnion_subset fun k => inter_subset_right)
  · refine Disjoint.mono inter_subset_left inter_subset_left (Set.disjoint_left.2 fun x h h' => ?_)
    refine hkk' (funext fun i => ?_)
    have h1 := abs_lt.1 (h i)
    have h2 := abs_lt.1 (h' i)
    simp only [ringCentre, meshCentre] at h1 h2
    have h3 : (k i : ℝ) < k' i + 1 := by nlinarith
    have h4 : (k' i : ℝ) < k i + 1 := by nlinarith
    have h5 : k i < k' i + 1 := by exact_mod_cast h3
    have h6 : k' i < k i + 1 := by exact_mod_cast h4
    omega

/-! ## The loss -/

/-- Proof of Proposition 11.1: the two signs and the change of the law, for one cell. -/
theorem lintegral_le_of_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ψ : Ω → C(Plane, ℝ)}
    (hψ : Measurable ψ) {ρ : Measure C(Plane, ℝ)} [IsProbabilityMeasure ρ] {θ : ℝ} {C : ℝ≥0∞}
    {H : C(Plane, ℝ)} (hlaw : P.map ψ = (ρ.prod (gaussianReal 0 1)).map
      (fun q => q.1 + (θ * q.2) • (H - .const _ (H 0)))) {F Φ : C(Plane, ℝ) → ℝ≥0∞}
    (hF : Measurable F) (hΦ : Measurable Φ) (hF0 : ∀ f a, F (f + .const _ a) = F f)
    (hΦlaw : ∀ t ∈ Icc (0 : ℝ) 2,
      ∫⁻ q in {q | q.2 ≤ 0}, Φ (q.1 + (θ * q.2 + t) • H) ∂(ρ.prod (gaussianReal 0 1)) ≤
        C * ∫⁻ ω, Φ (ψ ω) ∂P ∧
      ∫⁻ q in {q | 0 ≤ q.2}, Φ (q.1 + (θ * q.2 - t) • H) ∂(ρ.prod (gaussianReal 0 1)) ≤
        C * ∫⁻ ω, Φ (ψ ω) ∂P) {c : ℝ≥0∞}
    (h : ∀ f, F f ≤ c * ∫⁻ t in Icc (1 : ℝ) 2, Φ (f + t • H) ∧
      F f ≤ c * ∫⁻ t in Icc (1 : ℝ) 2, Φ (f - t • H)) :
    ∫⁻ ω, F (ψ ω) ∂P ≤ c * (2 * C) * ∫⁻ ω, Φ (ψ ω) ∂P := by
  set Λ := ρ.prod (gaussianReal 0 1) with hΛ
  have e1 : ∫⁻ ω, F (ψ ω) ∂P = ∫⁻ q, F (q.1 + (θ * q.2) • H) ∂Λ := by
    have hc : Continuous fun q : C(Plane, ℝ) × ℝ =>
        q.1 + (θ * q.2) • (H - .const _ (H 0)) := by fun_prop
    rw [← lintegral_map hF hψ, hlaw, lintegral_map hF hc.measurable]
    refine lintegral_congr fun q => ?_
    rw [← hF0 _ (θ * q.2 * H 0)]
    congr 1
    ext x
    simp; ring
  have hv : ∀ (s : Set (C(Plane, ℝ) × ℝ)) (g : ℝ → ℝ → ℝ), Measurable (Function.uncurry g) →
      (∀ t ∈ Icc (1 : ℝ) 2, ∫⁻ q in s, Φ (q.1 + g q.2 t • H) ∂Λ ≤ C * ∫⁻ ω, Φ (ψ ω) ∂P) →
      ∫⁻ q in s, (c * ∫⁻ t in Icc (1 : ℝ) 2, Φ (q.1 + g q.2 t • H)) ∂Λ ≤
        c * (C * ∫⁻ ω, Φ (ψ ω) ∂P) := by
    intro s g hg hs
    have hj : Measurable fun q : (C(Plane, ℝ) × ℝ) × ℝ => Φ (q.1.1 + g q.1.2 q.2 • H) := by
      refine hΦ.comp ?_
      have h1 : Continuous fun q : C(Plane, ℝ) × ℝ => q.1 + q.2 • H := by fun_prop
      exact h1.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    rw [lintegral_const_mul _ hj.lintegral_prod_right']
    gcongr
    rw [lintegral_lintegral_swap hj.aemeasurable]
    refine (setLIntegral_mono' measurableSet_Icc hs).trans (le_of_eq ?_)
    rw [setLIntegral_const, Real.volume_Icc]
    norm_num
  have hs1 : MeasurableSet {q : C(Plane, ℝ) × ℝ | q.2 ≤ 0} :=
    measurableSet_le measurable_snd measurable_const
  rw [e1, ← lintegral_add_compl _ hs1]
  have h1 : ∫⁻ q in {q : C(Plane, ℝ) × ℝ | q.2 ≤ 0}, F (q.1 + (θ * q.2) • H) ∂Λ ≤
      c * (C * ∫⁻ ω, Φ (ψ ω) ∂P) := by
    refine le_trans (lintegral_mono fun q => ?_) (hv _ (fun y t => θ * y + t) (by fun_prop)
      fun t ht => (hΦlaw t ⟨by linarith [ht.1], ht.2⟩).1)
    simpa only [add_smul, add_assoc] using (h (q.1 + (θ * q.2) • H)).1
  have h2 : ∫⁻ q in {q : C(Plane, ℝ) × ℝ | q.2 ≤ 0}ᶜ, F (q.1 + (θ * q.2) • H) ∂Λ ≤
      c * (C * ∫⁻ ω, Φ (ψ ω) ∂P) := by
    refine le_trans (lintegral_mono_set fun q hq => ?_) (le_trans (lintegral_mono fun q => ?_)
      (hv {q | 0 ≤ q.2} (fun y t => θ * y - t) (by fun_prop)
        fun t ht => (hΦlaw t ⟨by linarith [ht.1], ht.2⟩).2))
    · exact (not_le.1 (show ¬ q.2 ≤ 0 from hq)).le
    · simpa only [sub_smul, add_sub_assoc] using (h (q.1 + (θ * q.2) • H)).2
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-- Step `u.depth`, (11.21), proof of Proposition 11.1: the loss at one depth. -/
theorem DepthLoss.proof_of (hE : EnergyRetained.Stmt) (hW : LawChange.Stmt)
    (hGm : GoodCellEvent.Stmt) (hm : RingMassMeasurable.Stmt) (hR : RingSolution.Stmt) :
    DepthLoss.Stmt := by
  classical
  refine ⟨26569, by norm_num, ?_⟩
  intro φ μ _ hφ hμ γ hγ χ N b hχ
  obtain ⟨C₁, hC₁, hE⟩ := hE γ hγ χ N b hχ
  refine ⟨C₁, hC₁, fun K M hK hM τ hτ => ?_⟩
  obtain ⟨c, hc, hE⟩ := hE K M hK hM τ hτ
  obtain ⟨θ, C, hθ, hC, hW⟩ := hW φ μ hφ hμ γ hγ χ N b hχ K hK
  refine ⟨c⁻¹ * (2 * C), by positivity, fun Ω _ P _ ψ hψ ν hν j h5 => ?_⟩
  have hψm : Measurable ψ := hψ.choose_spec.2.measurable
  have hT := fun (f : C(Plane, ℝ)) i => measurableSet_unseparated f i
  -- measurability in the stream
  have hκm := (hm ν hν univ .univ).1
  have hmass : ∀ E, MeasurableSet E → Measurable fun f : C(Plane, ℝ) => ringMass ν f E :=
    fun E h => (hm ν hν E h).1.div hκm
  have hmassT : ∀ E, MeasurableSet E → ∀ i,
      Measurable fun f : C(Plane, ℝ) => ringMass ν f (E ∩ unseparated f i) :=
    fun E h i => ((hm ν hν E h).2 i).div hκm
  let Φ : (Fin 2 → ℤ) → C(Plane, ℝ) → ℝ≥0∞ := fun k f =>
    ringMass ν f (ringCell j k ∩ (unseparated f j \ unseparated f (j + 1)))
  have hΦm : ∀ k, Measurable (Φ k) := fun k => by
    have hQ := measurableSet_ringCell j k
    have e : Φ k = fun f : C(Plane, ℝ) => ringMass ν f (ringCell j k ∩ unseparated f j) -
        ringMass ν f (ringCell j k ∩ unseparated f (j + 1)) := by
      funext f
      obtain ⟨m, h1, -, hm⟩ := exists_ringMeasure hR hν f
      have hfin : m (ringCell j k ∩ unseparated f (j + 1)) ≠ ∞ :=
        ((measure_mono (subset_univ _)).trans_lt (h1 ▸ ENNReal.one_lt_top)).ne
      simp only [Φ]
      rw [hm _ (hQ.inter ((hT f j).diff (hT f _))), hm _ (hQ.inter (hT f j)),
        hm _ (hQ.inter (hT f _)), inter_sdiff_distrib_left, measure_sdiff
          (inter_subset_inter_right _ (unseparated_anti _ (Nat.le_succ j)))
          (hQ.inter (hT f _)).nullMeasurableSet hfin]
    rw [e]
    exact (hmassT _ hQ j).sub (hmassT _ hQ (j + 1))
  have hmc : ∀ (f : C(Plane, ℝ)) a E, ringMass ν ⇑(f + .const _ a) E = ringMass ν f E :=
    fun f a E => by rw [ringMass, ringMass, ringEnergy_add_const hR hν, ringEnergy_add_const hR hν]
  have hΦ0 : ∀ k f a, Φ k (f + .const _ a) = Φ k f := fun k f a => by
    simp only [Φ]
    rw [unseparated_add_const, unseparated_add_const, hmc]
  -- one cell
  have hone : ∀ k, ∫⁻ ω in {ω | IsGoodCell γ χ b C₁ K M ν j k (ψ ω)},
      ringMass ν (ψ ω) (ringCell j k ∩ unseparated (ψ ω) j) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal τ * ringMass ν (ψ ω) (coverSet b j k) ∂P +
        ENNReal.ofReal (c⁻¹ * (2 * C)) * ∫⁻ ω, Φ k (ψ ω) ∂P := by
    intro k
    have hQ := measurableSet_ringCell j k
    by_cases hcell : (ringCell j k ∩ ringCore).Nonempty
    swap
    · have h0 : ∀ f : C(Plane, ℝ), ringMass ν f (ringCell j k ∩ unseparated f j) = 0 := fun f => by
        obtain ⟨m, -, -, hm⟩ := exists_ringMeasure hR hν f
        have h1 : ringCell j k ∩ unseparated f j = ∅ :=
          subset_empty_iff.1 ((inter_subset_inter_right _ fun x hx => hx.1).trans
            (not_nonempty_iff_eq_empty.1 hcell).subset)
        rw [h1, hm _ .empty, measure_empty]
      simp only [h0, lintegral_zero]
      exact zero_le
    let A : Set C(Plane, ℝ) := {f | IsGoodCell γ χ b C₁ K M ν j k f} ∩
      {f | ENNReal.ofReal τ * ringMass ν f (coverSet b j k) ≤
        ringMass ν f (ringCell j k ∩ unseparated f j)}
    have hgood := hGm γ χ N b hχ C₁ K M ν hν j k
    have hA : MeasurableSet A := hgood.1.inter (measurableSet_le
      ((hmass _ measurableSet_coverSet).const_mul _) (hmassT _ hQ j))
    let F : C(Plane, ℝ) → ℝ≥0∞ :=
      A.indicator fun f => ringMass ν f (ringCell j k ∩ unseparated f j)
    have hFm : Measurable F := (hmassT _ hQ j).indicator hA
    have hF0 : ∀ f a, F (f + .const _ a) = F f := fun f a => by
      have h1 : f + .const _ a ∈ A ↔ f ∈ A := by
        refine and_congr (iff_of_eq (hgood.2 _ _ fun x _ => by simp)) ?_
        simp only [mem_ofPred_eq, unseparated_add_const, hmc]
      by_cases h : f ∈ A
      · simp only [F, indicator_of_mem h, indicator_of_mem (h1.2 h), unseparated_add_const, hmc]
      · simp only [F, indicator_of_notMem h, indicator_of_notMem (fun h' => h (h1.1 h'))]
    have hFΦ : ∀ f, F f ≤ ENNReal.ofReal c⁻¹ *
          ∫⁻ t in Icc (1 : ℝ) 2, Φ k (f + t • ringBump γ χ K j k) ∧
        F f ≤ ENNReal.ofReal c⁻¹ *
          ∫⁻ t in Icc (1 : ℝ) 2, Φ k (f - t • ringBump γ χ K j k) := by
      intro f
      by_cases h : f ∈ A
      swap
      · simp only [F, indicator_of_notMem h, zero_le, and_self]
      have h1 := hE j k ⟨h5, hcell⟩ ν hν f h.1.2 _ (hQ.inter (hT f j)) h.2
      have hinv : ∀ {x y : ℝ≥0∞}, ENNReal.ofReal c * x ≤ y → x ≤ ENNReal.ofReal c⁻¹ * y := by
        intro x y hxy
        calc x = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * x) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc.ne',
                ENNReal.ofReal_one, one_mul]
          _ ≤ _ := by gcongr
      simp only [F, indicator_of_mem h]
      refine ⟨hinv (h1.1.trans (le_of_eq ?_)), hinv (h1.2.trans (le_of_eq ?_))⟩
      · refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        simp only [Φ]
        rw [ringCell_inter_loss hχ h5 h.1.1 (ht.1.trans (le_abs_self t))]
      · refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        simp only [Φ]
        rw [sub_eq_add_neg, ← neg_smul, ringCell_inter_loss hχ h5 h.1.1
          (by rw [abs_neg]; exact ht.1.trans (le_abs_self t))]
    obtain ⟨ρ, hρ, hW⟩ := hW j k
    obtain ⟨hlaw, hW⟩ := hW Ω P ψ hψ
    have h2 := lintegral_le_of_shift hψm hlaw hFm (hΦm k) hF0 (hW (Φ k) (hΦm k) (hΦ0 k)).2 hFΦ
    have hc2 : ENNReal.ofReal c⁻¹ * (2 * ENNReal.ofReal C) =
        ENNReal.ofReal (c⁻¹ * (2 * C)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [hc2] at h2
    refine le_trans ?_ (add_le_add le_rfl h2)
    rw [← lintegral_add_left (f := fun ω => ENNReal.ofReal τ * ringMass ν (ψ ω) (coverSet b j k))
        (((hmass _ measurableSet_coverSet).comp hψm).const_mul _),
      ← lintegral_indicator
        (show MeasurableSet {ω | IsGoodCell γ χ b C₁ K M ν j k (ψ ω)} from hψm hgood.1)]
    refine lintegral_mono fun ω => ?_
    by_cases hg : IsGoodCell γ χ b C₁ K M ν j k (ψ ω)
    · rw [indicator_of_mem (show ω ∈ {ω | IsGoodCell γ χ b C₁ K M ν j k (ψ ω)} from hg)]
      by_cases h : ENNReal.ofReal τ * ringMass ν (ψ ω) (coverSet b j k) ≤
          ringMass ν (ψ ω) (ringCell j k ∩ unseparated (ψ ω) j)
      · refine le_add_left (le_of_eq ?_)
        simp only [F, indicator_of_mem (show ψ ω ∈ A from ⟨hg, h⟩)]
      · exact le_add_right (not_le.1 h).le
    · rw [indicator_of_notMem (show ω ∉ {ω | IsGoodCell γ χ b C₁ K M ν j k (ψ ω)} from hg)]
      exact zero_le
  -- the sum over the cells
  refine (ENNReal.tsum_le_tsum hone).trans ?_
  rw [ENNReal.tsum_add]
  refine add_le_add ?_ ?_
  · rw [← lintegral_tsum (f := fun k ω => ENNReal.ofReal τ * ringMass ν (ψ ω) (coverSet b j k))
      fun k => (((hmass _ measurableSet_coverSet).comp hψm).const_mul _).aemeasurable]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal τ * 26569 ∂P := lintegral_mono fun ω => by
          simp only
          rw [ENNReal.tsum_mul_left]
          gcongr
          obtain ⟨m, h1, -, hm⟩ := exists_ringMeasure hR hν (ψ ω)
          calc ∑' k, ringMass ν (ψ ω) (coverSet b j k)
              ≤ ∑' k, ∫⁻ x, (Metric.closedBall (ringCentre j k) (3 * depthLen j)).indicator
                (1 : Plane → ℝ≥0∞) x ∂m := ENNReal.tsum_le_tsum fun k => by
                  rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
                    hm _ measurableSet_coverSet]
                  exact measure_mono (coverSet_subset hχ)
            _ = ∫⁻ x, ∑' k, (Metric.closedBall (ringCentre j k) (3 * depthLen j)).indicator
                (1 : Plane → ℝ≥0∞) x ∂m := (lintegral_tsum fun k => (measurable_one.indicator
                  Metric.isClosed_closedBall.measurableSet).aemeasurable).symm
            _ ≤ ∫⁻ _, 26569 ∂m := lintegral_mono fun x => tsum_ball_le j x
            _ = 26569 := by rw [lintegral_const, h1, mul_one]
      _ = ENNReal.ofReal (26569 * τ) := by
          rw [lintegral_const, measure_univ, mul_one, mul_comm,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  · rw [ENNReal.tsum_mul_left]
    gcongr
    rw [← lintegral_tsum (f := fun k ω => Φ k (ψ ω)) fun k => ((hΦm k).comp hψm).aemeasurable]
    refine lintegral_mono fun ω => ?_
    obtain ⟨m, -, hac, hm⟩ := exists_ringMeasure hR hν (ψ ω)
    have hD := (hT (ψ ω) j).diff (hT (ψ ω) (j + 1))
    simp only [Φ]
    rw [hm _ hD, tsum_congr fun k => hm _ ((measurableSet_ringCell j k).inter hD)]
    exact tsum_measure_ringCell_le hac j hD

end PlanarASD
