module

public import PlanarASD.Proofs.Contours.Lines.Pair
public import PlanarASD.Proofs.PDE.Means.LineSlices
public import PlanarASD.Proofs.PDE.Means.LineHolder
public import PlanarASD.Proofs.Topology.LevelSets
public import PlanarASD.Statements.Contours.Narrow

/-! **(9.8)**, proof of Proposition 9.2 (`TwoHeights.Stmt`): few levels of `u` have a connected set
along which `ψ` varies by more than `d`. Levels along which `v` varies too much are discarded with
`volume_levels_mul_le`; compact connected sets replace the level curves. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD.CurveLines

open Means

/-- The levels along which `v` varies by at least `δ` are few, proof of Proposition 9.2. -/
lemma volume_bad_le {z : Plane} {a ν δ : ℝ} {u v ψ : Plane → ℝ} (a0 : 0 < a) (ν0 : 0 < ν)
    (δ0 : 0 < δ) (hu : ContDiffOn ℝ 2 u (openSquare z 1))
    (hv : ContDiffOn ℝ 2 v (openSquare z 1))
    (hcr : ∀ x ∈ openSquare z 1, ∇ v x = ψ x • ∇ u x - ν • rot (∇ u x))
    (hI : ENNReal.ofReal ν * ∫⁻ x in openSquare z 1, ‖∇ u x‖ₑ ^ 2 ≤ ENNReal.ofReal (δ ^ 2)) :
    volume {t : ℝ | ∃ S ⊆ innerSquare z a, IsPreconnected S ∧ (∀ x ∈ S, u x = t) ∧
      ∃ x ∈ S, ∃ y ∈ S, δ ≤ v y - v x} ≤ ENNReal.ofReal δ := by
  have Q1o : IsOpen (openSquare z 1) := CurveLines.isOpen_openSquare z 1
  have Qa_sub : innerSquare z a ⊆ openSquare z 1 := fun x hx i => (hx i).trans_lt (by linarith)
  have Qac : IsCompact (innerSquare z a) := isCompact_square _ _
  have diff : ∀ f : Plane → ℝ, ContDiffOn ℝ 2 f (openSquare z 1) → ∀ x ∈ innerSquare z a,
      DifferentiableAt ℝ f x := fun f hf x hx =>
    (hf.differentiableOn (by norm_num)).differentiableAt (Q1o.mem_nhds (Qa_sub hx))
  have h := volume_levels_mul_le Qac (Φ := fun y => !₂[u y, v y]) (Φ' := pairDeriv u v)
    (fun x hx => (hasFDerivAt_pair (diff u hu x hx) (diff v hv x hx)).hasFDerivWithinAt) δ
  have hr : ∫⁻ x in innerSquare z a, ENNReal.ofReal |(pairDeriv u v x).det| ≤
      ENNReal.ofReal (δ ^ 2) := by
    have e : ∀ x ∈ innerSquare z a, ENNReal.ofReal |(pairDeriv u v x).det| =
        ENNReal.ofReal ν * ‖∇ u x‖ₑ ^ 2 := by
      intro x hx
      rw [det_pairDeriv (hcr x (Qa_sub hx)), abs_neg, abs_of_nonneg (by positivity),
        ENNReal.ofReal_mul ν0.le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [setLIntegral_congr_fun Qac.measurableSet e,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right (lintegral_mono_set Qa_sub) _).trans hI
  have h' := h.trans hr
  rw [sq, ENNReal.ofReal_mul δ0.le] at h'
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 δ0).ne' ENNReal.ofReal_ne_top).1 h'

/-- If the gradient of `u` vanishes in mean square, then `u` is constant. -/
lemma eq_of_lintegral_grad_eq_zero {z : Plane} {u : Plane → ℝ}
    (hu : ContDiffOn ℝ 2 u (openSquare z 1))
    (h0 : ∫⁻ x in openSquare z 1, ‖∇ u x‖ₑ ^ 2 = 0) : ∀ x ∈ openSquare z 1, u x = u z := by
  have Q1o : IsOpen (openSquare z 1) := CurveLines.isOpen_openSquare z 1
  have gradc : ContinuousOn (∇ u) (openSquare z 1) := continuousOn_gradient Q1o hu
  have gm : AEMeasurable (fun x => ‖∇ u x‖ₑ ^ 2) (volume.restrict (openSquare z 1)) :=
    (gradc.aestronglyMeasurable Q1o.measurableSet).enorm.pow_const 2
  have h1 : ∇ u =ᵐ[volume.restrict (openSquare z 1)] fun _ => 0 := by
    filter_upwards [(lintegral_eq_zero_iff' gm).1 h0] with x hx
    exact enorm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
  have h2 : EqOn (∇ u) (fun _ => 0) (openSquare z 1) :=
    Measure.eqOn_open_of_ae_eq h1 Q1o gradc continuousOn_const
  have h3 : EqOn (fderiv ℝ u) 0 (openSquare z 1) := by
    intro x hx
    have := h2 hx
    unfold gradient at this
    exact (InnerProductSpace.toDual ℝ Plane).symm.map_eq_zero_iff.1 this
  exact fun x hx => Q1o.is_const_of_fderiv_eq_zero (convex_square z 1).isPreconnected
    (hu.differentiableOn (by norm_num)) h3 hx (fun i => by simp)

/-- The energies of `u` on the horizontal and the vertical lines of `Q(a/2)`. -/
lemma line_slices {s a CL N2 : ℝ} {z : Plane} {u Uc : Plane → ℝ} (a0 : 0 < a) (a1 : a < 1)
    (hCL : 0 ≤ CL)
    (slices : ∀ p q : Plane, (∀ i, p i < q i) → q 0 - p 0 ≤ 1 * (q 1 - p 1) →
      q 1 - p 1 ≤ 1 * (q 0 - p 0) → ∀ w : Plane → ℝ,
      AEStronglyMeasurable w (volume.restrict (closedRect p q)) →
      horizontalEnergy s (Ioo (p 0) (q 0)) (Ioo (p 1) (q 1)) w +
          verticalEnergy s (Ioo (p 0) (q 0)) (Ioo (p 1) (q 1)) w ≤
        ENNReal.ofReal CL * hsSeminormSq s (closedRect p q) w)
    (uc : ContinuousOn u (openSquare z 1))
    (eN : hsSeminormSq s (openSquare z 1) u ≤ ENNReal.ofReal N2)
    (eU : ∀ x ∈ closedSquare z (1 - a), Uc x = u x) :
    ∫⁻ c in Icc (z 1 - (1 - a) / 2) (z 1 - (1 - a) / 2 + (1 - a)),
        lineSeminormSq s (Icc (z 0 - (1 - a) / 2) (z 0 - (1 - a) / 2 + (1 - a)))
          (fun t => Uc (linePt 0 c t)) ≤ ENNReal.ofReal (CL * N2) ∧
      ∫⁻ c in Icc (z 0 - (1 - a) / 2) (z 0 - (1 - a) / 2 + (1 - a)),
        lineSeminormSq s (Icc (z 1 - (1 - a) / 2) (z 1 - (1 - a) / 2 + (1 - a)))
          (fun t => Uc (linePt 1 c t)) ≤ ENNReal.ofReal (CL * N2) := by
  set Λ := 1 - a with hΛd
  have Λ0 : 0 < Λ := by rw [hΛd]; linarith
  set b0 := z 0 - Λ / 2 with hb0
  set b1 := z 1 - Λ / 2 with hb1
  have R_sub : closedSquare z Λ ⊆ openSquare z 1 :=
    fun x hx i => (hx i).trans_lt (by rw [hΛd]; linarith)
  set p : Plane := !₂[b0, b1] with hp
  set q : Plane := !₂[b0 + Λ, b1 + Λ] with hq
  have rect : closedRect p q = closedSquare z Λ := by
    ext x
    simp only [closedRect, closedSquare, mem_ofPred_eq, Fin.forall_fin_two, abs_le]
    have e0 : p 0 = z 0 - Λ / 2 := rfl
    have e1 : p 1 = z 1 - Λ / 2 := rfl
    have e2 : q 0 = z 0 - Λ / 2 + Λ := rfl
    have e3 : q 1 = z 1 - Λ / 2 + Λ := rfl
    rw [e0, e1, e2, e3]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h := slices p q (fun i => by
      fin_cases i
      · change b0 < b0 + Λ
        linarith
      · change b1 < b1 + Λ
        linarith)
    (by change b0 + Λ - b0 ≤ 1 * (b1 + Λ - b1); linarith)
    (by change b1 + Λ - b1 ≤ 1 * (b0 + Λ - b0); linarith) u (by
      rw [rect]
      exact (uc.mono R_sub).aestronglyMeasurable (isClosed_closedSquare z Λ).measurableSet)
  have mono : hsSeminormSq s (closedRect p q) u ≤ ENNReal.ofReal N2 := by
    refine le_trans ?_ eN
    rw [rect]
    unfold hsSeminormSq
    exact (lintegral_mono fun x => lintegral_mono_set R_sub).trans (lintegral_mono_set R_sub)
  have h' := h.trans (mul_le_mul_right mono _)
  rw [← ENNReal.ofReal_mul hCL] at h'
  have mem : ∀ x y : ℝ, x ∈ Icc b0 (b0 + Λ) → y ∈ Icc b1 (b1 + Λ) →
      (!₂[x, y] : Plane) ∈ closedSquare z Λ := by
    intro x y hx hy i
    rw [abs_le]
    fin_cases i
    · change -(Λ / 2) ≤ x - z 0 ∧ x - z 0 ≤ Λ / 2
      constructor <;> linarith [hx.1, hx.2]
    · change -(Λ / 2) ≤ y - z 1 ∧ y - z 1 ≤ Λ / 2
      constructor <;> linarith [hy.1, hy.2]
  have vec0 : ∀ c t, linePt 0 c t = !₂[t, c] := fun c t => by
    ext i
    fin_cases i <;> rfl
  have vec1 : ∀ c t, linePt 1 c t = !₂[c, t] := fun c t => by
    ext i
    fin_cases i <;> rfl
  constructor
  · refine le_trans (le_of_eq ?_) (le_trans le_self_add h')
    change _ = horizontalEnergy s (Ioo b0 (b0 + Λ)) (Ioo b1 (b1 + Λ)) u
    unfold horizontalEnergy lineSeminormSq
    simp only [vec0, restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun c hc => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t' ht' => ?_
    simp only [eU _ (mem _ _ ht hc), eU _ (mem _ _ ht' hc)]
  · refine le_trans (le_of_eq ?_) (le_trans le_add_self h')
    change _ = verticalEnergy s (Ioo b0 (b0 + Λ)) (Ioo b1 (b1 + Λ)) u
    unfold verticalEnergy lineSeminormSq
    simp only [vec1, restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun c hc => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t' ht' => ?_
    simp only [eU _ (mem _ _ hc ht), eU _ (mem _ _ hc ht')]

/-- The choice `θ = ρ ^ p` of the proof of Proposition 9.2. -/
lemma two_heights_arith {d δ N ρ c0 β q K1 K2 P C M : ℝ} (d0 : 0 < d) (d1 : d ≤ 1)
    (c00 : 0 < c0) (hβ : 0 < β) (q0 : 0 < q) (δ0 : 0 ≤ δ) (N0 : 0 ≤ N) (K10 : 0 ≤ K1)
    (K20 : 0 ≤ K2) (ρd : ρ = c0 * d ^ (1 / β)) (P0 : 0 ≤ P) (Pρ : P ≤ (ρ⁻¹) ^ 2)
    (hC : 4 * K1 * c0 ^ (2 * β) + 4 * K2 * c0 ^ (-4 - (2 * β + 4) / q) + 1 ≤ C)
    (hM : M = 1 + (4 + (2 * β + 4) / q) / β) :
    δ + P ^ 2 * (2 * (2 / d * (K1 * (ρ ^ ((2 * β + 4) / q)) ^ q * N +
        K2 * δ / ρ ^ ((2 * β + 4) / q)))) ≤ C * d * N + C * d ^ (-M) * δ := by
  set p := (2 * β + 4) / q with hpd
  have p0 : 0 < p := div_pos (by linarith) q0
  have pq : p * q = 2 * β + 4 := by rw [hpd, div_mul_cancel₀ _ q0.ne']
  set θ := ρ ^ p with hθd
  have dβ : 0 < d ^ (1 / β) := Real.rpow_pos_of_pos d0 _
  have ρ0 : 0 < ρ := by rw [ρd]; positivity
  have θ0 : 0 < θ := Real.rpow_pos_of_pos ρ0 _
  have M0 : 0 ≤ M := by
    rw [hM]
    have : 0 ≤ (4 + p) / β := div_nonneg (by linarith) hβ.le
    linarith
  have rp : ∀ e : ℝ, ρ ^ e = c0 ^ e * d ^ (e / β) := by
    intro e
    rw [ρd, Real.mul_rpow c00.le dβ.le, ← Real.rpow_mul d0.le, one_div_mul_eq_div]
  have t1 : ρ ^ (-4 : ℝ) * (θ ^ q / d) = c0 ^ (2 * β) * d := by
    have e1 : θ ^ q = ρ ^ (2 * β + 4) := by
      rw [hθd, ← Real.rpow_mul ρ0.le, pq]
    have e2 : ρ ^ (-4 : ℝ) * ρ ^ (2 * β + 4) = ρ ^ (2 * β) := by
      rw [← Real.rpow_add ρ0]
      congr 1
      ring
    have e3 : ρ ^ (2 * β) = c0 ^ (2 * β) * d ^ 2 := by
      rw [rp, mul_div_assoc, div_self hβ.ne', mul_one, Real.rpow_two]
    rw [e1, ← mul_div_assoc, e2, e3]
    field_simp
  have t2 : ρ ^ (-4 : ℝ) * (θ⁻¹ / d) = c0 ^ (-4 - p) * d ^ (-M) := by
    have e2 : ρ ^ (-4 : ℝ) * θ⁻¹ = ρ ^ (-4 - p) := by
      rw [hθd, ← Real.rpow_neg ρ0.le, ← Real.rpow_add ρ0, ← sub_eq_add_neg]
    have e3 : d ^ (-M) = d ^ ((-4 - p) / β) / d := by
      rw [← Real.rpow_sub_one d0.ne']
      congr 1
      rw [hM]
      ring
    rw [← mul_div_assoc, e2, rp, e3, mul_div_assoc]
  set Bd := 2 / d * (K1 * θ ^ q * N + K2 * δ / θ) with hBd
  have Bd0 : 0 ≤ Bd := by
    have := Real.rpow_nonneg θ0.le q
    positivity
  have P4 : P ^ 2 ≤ ρ ^ (-4 : ℝ) := by
    have h := pow_le_pow_left₀ P0 Pρ 2
    refine h.trans (le_of_eq ?_)
    rw [Real.rpow_neg ρ0.le, inv_pow, inv_pow, ← pow_mul]
    norm_num
  have h1 : P ^ 2 * (2 * Bd) ≤ ρ ^ (-4 : ℝ) * (2 * Bd) :=
    mul_le_mul_of_nonneg_right P4 (by positivity)
  have h2 : ρ ^ (-4 : ℝ) * (2 * Bd) = 4 * K1 * N * (ρ ^ (-4 : ℝ) * (θ ^ q / d)) +
      4 * K2 * δ * (ρ ^ (-4 : ℝ) * (θ⁻¹ / d)) := by
    rw [hBd]
    ring
  rw [t1, t2] at h2
  have c2 : 0 ≤ 4 * K1 * c0 ^ (2 * β) := by
    have := Real.rpow_nonneg c00.le (2 * β)
    positivity
  have c3 : 0 ≤ 4 * K2 * c0 ^ (-4 - p) := by
    have := Real.rpow_nonneg c00.le (-4 - p)
    positivity
  have dM : 0 ≤ d ^ (-M) := Real.rpow_nonneg d0.le _
  have dM1 : 1 ≤ d ^ (-M) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos d0 d1 (by linarith)
  have h3 : 4 * K1 * N * (c0 ^ (2 * β) * d) ≤ C * d * N := by
    have : 4 * K1 * c0 ^ (2 * β) ≤ C := by linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ d * N by positivity)
    linarith
  have h4 : δ + 4 * K2 * δ * (c0 ^ (-4 - p) * d ^ (-M)) ≤ C * d ^ (-M) * δ := by
    have : 4 * K2 * c0 ^ (-4 - p) + 1 ≤ C := by linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ d ^ (-M) * δ by positivity)
    have := mul_le_mul_of_nonneg_right dM1 δ0
    linarith
  linarith

end PlanarASD.CurveLines

namespace PlanarASD

open CurveLines Means

/-- **(9.8)**, proof of Proposition 9.2: few levels of `u` have a connected set along which `ψ`
varies by more than `d`. -/
theorem TwoHeights.proof : TwoHeights.Stmt := by
  intro a s β A ha hs hβ hsum
  obtain ⟨CY, hCY, young⟩ := LineYoung.proof s hs β hβ hsum
  obtain ⟨CL, hCL, slices⟩ := LineSlices.proof s ⟨by linarith [hs.1], hs.2⟩ 1 le_rfl
  obtain ⟨CG, hCG, groups⟩ := CurveGroups.proof
  have a0 : 0 < a := ha.1
  have a8 : a ≤ 1 / 8 := ha.2
  set G := max A 0 with hGd
  have G0 : 0 ≤ G := le_max_right _ _
  set X := (4 * G + 4) ^ (-(1 / β)) with hXd
  have X0 : 0 < X := Real.rpow_pos_of_pos (by linarith) _
  set c0 := min (a / 4) (X / 2) with hc0d
  have c00 : 0 < c0 := lt_min (by linarith) (by linarith)
  set q := s + β - 1 with hqd
  have q0 : 0 < q := by rw [hqd]; linarith
  have q1 : q < 1 := by rw [hqd]; linarith [hs.2, hβ.2]
  set p := (2 * β + 4) / q with hpd
  have p0 : 0 < p := div_pos (by linarith [hβ.1]) q0
  have p1 : 1 ≤ p := by
    rw [hpd, le_div_iff₀ q0]
    linarith [hβ.1]
  set K1 := 2 * (√CY * G * √(12 * CG * CL)) with hK1
  set K2 := 16 + 2 * CG with hK2
  have K10 : 0 ≤ K1 := by positivity
  have K20 : 0 ≤ K2 := by rw [hK2]; positivity
  set C := 4 * K1 * c0 ^ (2 * β) + 4 * K2 * c0 ^ (-4 - p) + 1 with hCd
  set M := 1 + (4 + p) / β with hMd
  have C0 : 0 < C := by
    have h1 := Real.rpow_nonneg c00.le (2 * β)
    have h2 := Real.rpow_nonneg c00.le (-4 - p)
    have : 0 ≤ 4 * K1 * c0 ^ (2 * β) + 4 * K2 * c0 ^ (-4 - p) := by positivity
    rw [hCd]
    linarith
  have M0 : 0 < M := by
    have : 0 ≤ (4 + p) / β := div_nonneg (by linarith) hβ.1.le
    rw [hMd]
    linarith
  refine ⟨C, M, C0, M0, fun z ψ u v hψ hu hv ν hν hcr d hd => ?_⟩
  have d0 : 0 < d := hd.1
  have d1 : d ≤ 1 := hd.2.trans (by norm_num)
  have ν0 : 0 < ν := hν.1
  have Q1o : IsOpen (openSquare z 1) := CurveLines.isOpen_openSquare z 1
  have dM : 0 < d ^ (-M) := Real.rpow_pos_of_pos d0 _
  -- the trivial cases
  by_cases hsTop : hsSeminormSq s (openSquare z 1) u = ∞
  · have : hsSize s z u = ∞ := by
      rw [hsSize, hsTop, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos C0 d0)).ne', top_add]
    exact le_top
  by_cases hDtop : ENNReal.ofReal ν * ∫⁻ x in openSquare z 1, ‖∇ u x‖ₑ ^ 2 = ∞
  · have : dissipationRoot ν z (∇ u) = ∞ := by
      rw [dissipationRoot, hDtop, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos C0 dM)).ne', add_top]
    exact le_top
  have Itop : ∫⁻ x in openSquare z 1, ‖∇ u x‖ₑ ^ 2 ≠ ∞ := by
    intro h
    apply hDtop
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 ν0).ne']
  set S2 := (∫⁻ x in openSquare z 1, ‖∇ u x‖ₑ ^ 2).toReal with hS2
  set N2 := (hsSeminormSq s (openSquare z 1) u).toReal with hN2
  have eI : ∫⁻ x in openSquare z 1, ‖∇ u x‖ₑ ^ 2 = ENNReal.ofReal S2 :=
    (ENNReal.ofReal_toReal Itop).symm
  have eN : hsSeminormSq s (openSquare z 1) u = ENNReal.ofReal N2 :=
    (ENNReal.ofReal_toReal hsTop).symm
  have S20 : 0 ≤ S2 := ENNReal.toReal_nonneg
  have N20 : 0 ≤ N2 := ENNReal.toReal_nonneg
  have Qa_sub : innerSquare z a ⊆ openSquare z 1 := fun x hx i => (hx i).trans_lt (by linarith)
  have uQa : ContinuousOn u (innerSquare z a) := hu.continuousOn.mono Qa_sub
  have Qac : IsCompact (innerSquare z a) := isCompact_square _ _
  rcases S20.eq_or_lt with hS0 | hSpos
  · have h0 : ∫⁻ x in openSquare z 1, ‖∇ u x‖ₑ ^ 2 = 0 := by
      rw [eI, ← hS0, ENNReal.ofReal_zero]
    have h4 := eq_of_lintegral_grad_eq_zero hu h0
    refine (measure_mono_null (t := {u z}) ?_ Real.volume_singleton).le.trans zero_le
    rintro t ⟨S, hS, -, hSt, x, hx, -⟩
    rw [mem_singleton_iff, ← hSt x hx, h4 x (Qa_sub (hS hx))]
  -- the main case
  set δ := √(ν * S2) with hδd
  have δ0 : 0 < δ := Real.sqrt_pos.2 (mul_pos ν0 hSpos)
  have δ2 : δ ^ 2 = ν * S2 := Real.sq_sqrt (mul_nonneg ν0.le S20)
  have volB := volume_bad_le (z := z) (a := a) (ψ := ψ) a0 ν0 δ0 hu hv hcr
    (le_of_eq (by rw [eI, δ2, ENNReal.ofReal_mul ν0.le]))
  -- the side of the grid
  set ρ := c0 * d ^ (1 / β) with hρd
  have dβ : 0 < d ^ (1 / β) := Real.rpow_pos_of_pos d0 _
  have dβ1 : d ^ (1 / β) ≤ 1 := Real.rpow_le_one d0.le d1 (div_nonneg zero_le_one hβ.1.le)
  have ρ0 : 0 < ρ := mul_pos c00 dβ
  have ρa : ρ ≤ a / 4 := by
    have h1 : ρ ≤ c0 * 1 := mul_le_mul_of_nonneg_left dβ1 c00.le
    rw [mul_one] at h1
    exact h1.trans (min_le_left _ _)
  have ρ1 : ρ ≤ 1 := by linarith
  have small : G * (2 * ρ) ^ β ≤ d / 4 := by
    have h1 : 2 * ρ ≤ X * d ^ (1 / β) := by
      have : 2 * c0 ≤ X := by linarith [min_le_right (a / 4) (X / 2)]
      have := mul_le_mul_of_nonneg_right this dβ.le
      rw [hρd]
      linarith
    have h2 : (2 * ρ) ^ β ≤ (X * d ^ (1 / β)) ^ β :=
      Real.rpow_le_rpow (by positivity) h1 hβ.1.le
    have h3 : (X * d ^ (1 / β)) ^ β = (4 * G + 4)⁻¹ * d := by
      rw [Real.mul_rpow X0.le dβ.le, hXd, ← Real.rpow_mul (by linarith),
        ← Real.rpow_mul d0.le, neg_mul, one_div_mul_cancel hβ.1.ne', Real.rpow_one,
        Real.rpow_neg_one]
    rw [h3] at h2
    refine (mul_le_mul_of_nonneg_left h2 G0).trans ?_
    rw [← mul_assoc]
    have : G * (4 * G + 4)⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
    exact (mul_le_mul_of_nonneg_right this d0.le).trans (le_of_eq (by ring))
  set θ := ρ ^ p with hθd
  have θ0 : 0 < θ := Real.rpow_pos_of_pos ρ0 _
  have θρ : θ ≤ ρ := by
    have := Real.rpow_le_rpow_of_exponent_ge ρ0 ρ1 p1
    rwa [Real.rpow_one] at this
  -- continuous extensions of `u` and `∇ u` from `Q(a/2)`
  have R_sub : closedSquare z (1 - a) ⊆ openSquare z 1 :=
    fun x hx i => (hx i).trans_lt (by linarith)
  set cl : Plane → Plane := fun x => WithLp.toLp 2 fun i =>
    max (z i - (1 - a) / 2) (min (x i) (z i - (1 - a) / 2 + (1 - a))) with hcld
  have clc : Continuous cl := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact continuous_const.max ((PiLp.continuous_apply 2 _ i).min continuous_const)
  have clR : ∀ x, cl x ∈ closedSquare z (1 - a) := by
    intro x i
    change |max (z i - (1 - a) / 2) (min (x i) (z i - (1 - a) / 2 + (1 - a))) - z i| ≤
      (1 - a) / 2
    have h1 := le_max_left (z i - (1 - a) / 2) (min (x i) (z i - (1 - a) / 2 + (1 - a)))
    have h2 : max (z i - (1 - a) / 2) (min (x i) (z i - (1 - a) / 2 + (1 - a))) ≤
        z i - (1 - a) / 2 + (1 - a) := max_le (by linarith) (min_le_right _ _)
    rw [abs_le]
    constructor <;> linarith
  have clid : ∀ x ∈ closedSquare z (1 - a), cl x = x := by
    intro x hx
    ext i
    change max (z i - (1 - a) / 2) (min (x i) (z i - (1 - a) / 2 + (1 - a))) = x i
    have h := abs_le.1 (hx i)
    rw [min_eq_left (by linarith [h.2]), max_eq_right (by linarith [h.1])]
  set Uc : Plane → ℝ := fun x => u (cl x) with hUc
  set gc : Plane → Plane := fun x => ∇ u (cl x) with hgc
  have Ucc : Continuous Uc := hu.continuousOn.comp_continuous clc fun x => R_sub (clR x)
  have gcc : Continuous gc :=
    (continuousOn_gradient Q1o hu).comp_continuous clc fun x => R_sub (clR x)
  have eU : ∀ x ∈ closedSquare z (1 - a), Uc x = u x := fun x hx => by
    simp only [hUc, clid x hx]
  have eg : ∀ x ∈ closedSquare z (1 - a), gc x = ∇ u x := fun x hx => by
    simp only [hgc, clid x hx]
  have energies := line_slices a0 (by linarith : a < 1) hCL.le slices hu.continuousOn eN.le eU
  have gint : ∫⁻ x in closedSquare z (1 - a), ‖gc x‖ₑ ^ 2 ≤ ENNReal.ofReal S2 := by
    rw [← eI, setLIntegral_congr_fun (isClosed_closedSquare z (1 - a)).measurableSet
      (g := fun x => ‖∇ u x‖ₑ ^ 2) fun x hx => by simp only [eg x hx]]
    exact lintegral_mono_set R_sub
  obtain ⟨n, zc, hn, cover, good⟩ :=
    exists_grid a8 ρ0 ρa hCL.le N20 S20 Ucc gcc energies gint
  -- the levels of the pairs of squares
  set TS : (Fin 2 → Fin n) × (Fin 2 → Fin n) → Set ℝ := fun kk =>
    pairLevels u v ψ (innerSquare z a) (closedSquare (zc kk.1) ρ) (closedSquare (zc kk.2) ρ) δ d
    with hTS
  set Bd := 2 / d * (K1 * θ ^ q * √N2 + K2 * δ / θ) with hBd
  have volTS : ∀ kk, volume (TS kk) ≤ ENNReal.ofReal (2 * Bd) := fun kk =>
    volume_pair a0 ρ0 ρ1 θ0 θρ hs.1 hβ.1 hν d0 hCY.le hCG hCL.le S20 N20 hu hv hcr hψ small gcc
      eU eg young groups (good kk.1) (good kk.2)
  set B1 := {t : ℝ | ∃ S ⊆ innerSquare z a, IsPreconnected S ∧ (∀ x ∈ S, u x = t) ∧
    ∃ x ∈ S, ∃ y ∈ S, δ ≤ v y - v x} with hB1
  have Tsub : {t : ℝ | ∃ S ⊆ innerSquare z a, IsPreconnected S ∧ (∀ x ∈ S, u x = t) ∧
      ∃ x ∈ S, ∃ x' ∈ S, d < ψ x - ψ x'} ⊆ B1 ∪ ⋃ kk ∈ Finset.univ, TS kk := by
    rintro t ⟨S, hS, hSp, hSt, x, hx, x', hx', hxx⟩
    by_cases htB : t ∈ B1
    · exact Or.inl htB
    refine Or.inr ?_
    set W := innerSquare z a ∩ u ⁻¹' {t} with hW
    have Wc : IsCompact W := Qac.of_isClosed_subset
      (uQa.preimage_isClosed_of_isClosed Qac.isClosed isClosed_singleton) inter_subset_left
    have SW : S ⊆ W := fun y hy => ⟨hS hy, hSt y hy⟩
    set Γ := connectedComponentIn W x with hΓ
    have SΓ : S ⊆ Γ := hSp.subset_connectedComponentIn hx SW
    have ΓW : Γ ⊆ W := connectedComponentIn_subset _ _
    obtain ⟨k, hk⟩ := cover x (hS hx)
    obtain ⟨k', hk'⟩ := cover x' (hS hx')
    refine mem_iUnion₂.2 ⟨(k, k'), Finset.mem_univ _, ?_, Γ, ΓW.trans inter_subset_left,
      Wc.of_isClosed_subset (isClosed_connectedComponentIn_of_isClosed Wc.isClosed x) ΓW,
      isPreconnected_connectedComponentIn, fun y hy => (ΓW hy).2,
      x, ⟨SΓ hx, hk⟩, x', ⟨SΓ hx', hk'⟩, hxx⟩
    intro Γ' hΓ' hp ht y hy y' hy'
    by_contra hc
    exact htB ⟨Γ', hΓ', hp, ht, y, hy, y', hy', not_lt.1 hc⟩
  set P : ℝ := (Fintype.card (Fin 2 → Fin n) : ℝ) with hP
  have Bd0 : 0 ≤ Bd := by
    have := Real.rpow_nonneg θ0.le q
    positivity
  have volT : volume {t : ℝ | ∃ S ⊆ innerSquare z a, IsPreconnected S ∧ (∀ x ∈ S, u x = t) ∧
      ∃ x ∈ S, ∃ x' ∈ S, d < ψ x - ψ x'} ≤ ENNReal.ofReal (δ + P ^ 2 * (2 * Bd)) := by
    refine (measure_mono Tsub).trans ((measure_union_le _ _).trans ?_)
    have P0 : 0 ≤ P ^ 2 * (2 * Bd) := by positivity
    rw [ENNReal.ofReal_add δ0.le P0]
    refine add_le_add volB ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun kk _ => volTS kk).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 2
    rw [Finset.card_univ, Fintype.card_prod, hP]
    push_cast
    ring
  have Pρ : P ≤ (ρ⁻¹) ^ 2 := by
    rw [hP, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
  have final := two_heights_arith (δ := δ) (N := √N2) (ρ := ρ) (q := q) (K1 := K1) (K2 := K2)
    (P := P) (C := C) (M := M) d0 d1 c00 hβ.1 q0 δ0.le (Real.sqrt_nonneg _) K10 K20 hρd
    (Nat.cast_nonneg _) Pρ le_rfl rfl
  refine volT.trans ((ENNReal.ofReal_le_ofReal final).trans (le_of_eq ?_))
  have e1 : hsSize s z u = ENNReal.ofReal (√N2) := by
    rw [hsSize, eN, ENNReal.ofReal_rpow_of_nonneg N20 (by norm_num), ← Real.sqrt_eq_rpow]
  have e2 : dissipationRoot ν z (∇ u) = ENNReal.ofReal δ := by
    rw [dissipationRoot, eI, ← ENNReal.ofReal_mul ν0.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ν0.le S20) (by norm_num), ← Real.sqrt_eq_rpow]
  have k1 : 0 ≤ C * d := (mul_pos C0 d0).le
  have k2 : 0 ≤ C * d ^ (-M) := (mul_pos C0 dM).le
  rw [e1, e2, ← ENNReal.ofReal_mul k1, ← ENNReal.ofReal_mul k2,
    ← ENNReal.ofReal_add (mul_nonneg k1 (Real.sqrt_nonneg _)) (mul_nonneg k2 δ0.le)]

end PlanarASD

end
