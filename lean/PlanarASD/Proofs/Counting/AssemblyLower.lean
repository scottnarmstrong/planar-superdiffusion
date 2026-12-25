module

public import PlanarASD.Statements.Counting.Lower
public import PlanarASD.Statements.Field.Stream
public import PlanarASD.Statements.Section3.Counts
public import PlanarASD.Proofs.Counting.AssemblyCounts
import PlanarASD.Proofs.Gauss.Tools.Height
import PlanarASD.Proofs.Gauss.Tools.PaleyZygmund
import PlanarASD.Proofs.Section3.Shared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Assembly of Proposition 3.2 (iv) from `ReachedSquare` and the second moments. -/

public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- "An independent height", proof of Proposition 3.2, without reference to the stream. The constant
depends on the bounds only. -/
theorem exists_lower_prob {a₀ C K : ℝ} (ha₀ : 0 < a₀) (hC : 0 < C) (hK : 0 < K) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {X : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
      (M : X × ℝ → ℝ≥0∞) (Ψ : X → ℝ) (A : ℝ), 0 < A → Measurable M → Measurable Ψ →
      (∀ x h, M (x, h) ≠ 0 → |h| ≤ Ψ x) → (∀ p, M p ≤ M p ^ 2) →
      ENNReal.ofReal (a₀ * A) ≤ ∫⁻ p, M p ∂P.prod volume →
      ∫⁻ p, M p ^ 2 ∂P.prod volume ≤ ENNReal.ofReal (C * A ^ 2) →
      (∀ L : ℝ, 0 < L → ∫⁻ x, {x | L < Ψ x}.indicator (fun x => ENNReal.ofReal (2 * Ψ x)) x ∂P ≤
        ENNReal.ofReal (K / L)) →
      ENNReal.ofReal c₁ ≤ (P.prod (gaussianReal 0 1)) {p | ENNReal.ofReal (c₁ * A) ≤ M p} := by
  set L := 4 * C * K / a₀ ^ 2 with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨c', hc', hgauss⟩ := Tools.exists_mul_volume_le_gaussianReal L
  set c₃ := (min c' 1).toReal with hc₃
  have hmin : min c' 1 ≠ ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  have hc₃0 : 0 < c₃ := ENNReal.toReal_pos (lt_min hc' one_pos).ne' hmin
  have hc₃' : ENNReal.ofReal c₃ ≤ c' := by
    rw [hc₃, ENNReal.ofReal_toReal hmin]
    exact min_le_left _ _
  set a₁ := c₃ * (a₀ / 2) with ha₁
  have ha₁0 : 0 < a₁ := by positivity
  refine ⟨min (a₁ / 2) (a₁ ^ 2 / (4 * C)), lt_min (by positivity) (by positivity), ?_⟩
  intro X _ P _ M Ψ A hA hM hΨ hsupp hsq h1 h2 htail
  set T : Set (X × ℝ) := {p | L < |p.2|} with hT
  have hTm : MeasurableSet T := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp measurable_snd)
  -- the tail
  have h3 : ∫⁻ p in T, M p ∂P.prod volume ≤ ENNReal.ofReal (a₀ * A / 2) := by
    have h4 := (Tools.sq_lintegral_tail_le (P := P) hM hΨ hsupp L).trans
      (mul_le_mul' h2 (htail L hL0))
    rw [← ENNReal.ofReal_mul (by positivity)] at h4
    have h5 : C * A ^ 2 * (K / L) = (a₀ * A / 2) ^ 2 := by
      rw [hL]
      field_simp
      ring
    rw [h5, ENNReal.ofReal_pow (by positivity)] at h4
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h4
  have h4 : ENNReal.ofReal (a₀ * A / 2) ≤ ∫⁻ p in Tᶜ, M p ∂P.prod volume := by
    rw [← lintegral_add_compl _ hTm] at h1
    have h5 : ENNReal.ofReal (a₀ * A) =
        ENNReal.ofReal (a₀ * A / 2) + ENNReal.ofReal (a₀ * A / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [h5] at h1
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1
      (h1.trans (add_le_add_left h3 _))
  -- the first moment
  have h5 : ENNReal.ofReal (a₁ * A) ≤ ∫⁻ p, M p ∂P.prod (gaussianReal 0 1) := by
    have h6 : ENNReal.ofReal c₃ * ∫⁻ p in Tᶜ, M p ∂P.prod volume ≤
        ∫⁻ p, M p ∂P.prod (gaussianReal 0 1) := by
      rw [← lintegral_indicator hTm.compl, lintegral_prod _ (hM.indicator hTm.compl).aemeasurable,
        lintegral_prod _ hM.aemeasurable,
        ← lintegral_const_mul _ (hM.indicator hTm.compl).lintegral_prod_right']
      refine lintegral_mono fun x => ?_
      have h7 : ∫⁻ h : ℝ, Tᶜ.indicator M (x, h) = ∫⁻ h in Icc (-L) L, M (x, h) := by
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun h => ?_
        by_cases hh : |h| ≤ L
        · rw [indicator_of_mem (show (x, h) ∈ Tᶜ from not_lt.2 hh),
            indicator_of_mem (show h ∈ Icc (-L) L from abs_le.1 hh)]
        · rw [indicator_of_notMem (show (x, h) ∉ Tᶜ from fun h' => hh (not_lt.1 h')),
            indicator_of_notMem (show h ∉ Icc (-L) L from fun h' => hh (abs_le.2 h'))]
      simp only [h7]
      refine (mul_le_mul' hc₃' le_rfl).trans ?_
      refine le_trans (le_of_eq ?_) (lintegral_mono' hgauss le_rfl)
      rw [lintegral_smul_measure, smul_eq_mul]
    refine le_trans (le_of_eq ?_) ((mul_le_mul' le_rfl h4).trans h6)
    rw [← ENNReal.ofReal_mul hc₃0.le]
    congr 1
    rw [ha₁]
    ring
  -- the second moment
  have h6 : ∫⁻ p, M p ^ 2 ∂P.prod (gaussianReal 0 1) ≤ ENNReal.ofReal (C * A ^ 2) := by
    refine le_trans ?_ h2
    rw [lintegral_prod _ (hM.pow_const 2).aemeasurable,
      lintegral_prod _ (hM.pow_const 2).aemeasurable]
    exact lintegral_mono fun x => lintegral_mono' Tools.gaussianReal_le_volume le_rfl
  have hfin : ∫⁻ p, M p ∂P.prod (gaussianReal 0 1) ≠ ⊤ :=
    (((lintegral_mono hsq).trans h6).trans_lt ENNReal.ofReal_lt_top).ne
  have h7 := Tools.paleyZygmund_of_bounds hM.aemeasurable hfin h5 h6
  have h8 : ENNReal.ofReal (a₁ * A) / 2 = ENNReal.ofReal (a₁ / 2 * A) := by
    rw [show a₁ / 2 * A = a₁ * A / 2 by ring, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  rw [h8] at h7
  have hCA : 0 < C * A ^ 2 := by positivity
  have h9 : ENNReal.ofReal (a₁ ^ 2 / (4 * C)) ≤
      (P.prod (gaussianReal 0 1)) {p | ENNReal.ofReal (a₁ / 2 * A) < M p} := by
    have e : a₁ ^ 2 / (4 * C) = (a₁ / 2 * A) ^ 2 / (C * A ^ 2) := by
      field_simp
      ring
    rw [e, ENNReal.ofReal_div_of_pos hCA, ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.div_le_of_le_mul' h7
  refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (h9.trans (measure_mono ?_))
  intro p hp
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hA.le)).trans
    (le_of_lt hp)

/-- The number `M_r(h)` of the proof of Proposition 3.2, for `r = 3^{-n}`. -/
noncomputable def nearCount (γ c : ℝ) (n : ℕ) (p : C(Plane, ℝ) × ℝ) : ℝ≥0∞ :=
  ({k : Fin 2 → ℤ | ‖meshCentre (triSide n) k‖ ≤ 1 / 9 ∧
    IsAccessible p.1 (closedSquare 0 2) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (-1))
      (c * triSide n ^ γ) p.2 (meshSquare (triSide n) k)}.encard : ℕ∞)

theorem measurable_nearCount (γ c : ℝ) (n : ℕ) : Measurable (nearCount γ c n) := by
  refine measurable_encard (A := fun k => {p : C(Plane, ℝ) × ℝ |
    ‖meshCentre (triSide n) k‖ ≤ 1 / 9 ∧ IsAccessible p.1 (closedSquare 0 2)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (-1)) (c * triSide n ^ γ) p.2
        (meshSquare (triSide n) k)}) fun k => ?_
  exact (MeasurableSet.const _).inter (isOpen_isAccessible _ _ _ _ _).measurableSet

theorem IsAccessible.mono {f : Plane → ℝ} {B Q : Set Plane} {p q : Plane} {w w' b b' : ℝ}
    (h : IsAccessible f B p q w b Q) (h1 : b' + w' ≤ b + w) (h2 : b - w ≤ b' - w') :
    IsAccessible f B p q w' b' Q := by
  obtain ⟨⟨x, hx, hxp⟩, y, hy, hyq⟩ := h
  exact ⟨⟨x, hx, hxp.mono fun v hv => ⟨hv.1, lt_of_le_of_lt h1 hv.2⟩⟩,
    y, hy, hyq.mono fun v hv => ⟨hv.1, lt_of_lt_of_le hv.2 h2⟩⟩

/-- Proof of Proposition 3.2: only the heights between the values at the two points count. -/
theorem abs_le_of_nearCount {γ c : ℝ} (hc : 0 ≤ c) {n : ℕ} {f : C(Plane, ℝ)} {h : ℝ}
    (hne : nearCount γ c n (f, h) ≠ 0) :
    |h| ≤ max |f (EuclideanSpace.single 0 1)| |f (EuclideanSpace.single 0 (-1))| := by
  have h1 : {k : Fin 2 → ℤ | ‖meshCentre (triSide n) k‖ ≤ 1 / 9 ∧
      IsAccessible f (closedSquare 0 2) (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 (-1)) (c * triSide n ^ γ) h (meshSquare (triSide n) k)} ≠ ∅ := by
    intro h0
    apply hne
    unfold nearCount
    simp only
    rw [h0]
    simp
  obtain ⟨k, -, ⟨x, -, hx⟩, y, -, hy⟩ := nonempty_iff_ne_empty.2 h1
  have hw : 0 ≤ c * triSide n ^ γ := mul_nonneg hc (Real.rpow_nonneg (triSide_pos n).le _)
  have h2 : h + c * triSide n ^ γ < f (EuclideanSpace.single 0 1) := hx.target_mem.2
  have h3 : f (EuclideanSpace.single 0 (-1)) < h - c * triSide n ^ γ := hy.target_mem.2
  rw [abs_le]
  constructor
  · have := (neg_abs_le _).trans h3.le
    linarith [le_max_right |f (EuclideanSpace.single 0 1)| |f (EuclideanSpace.single 0 (-1))|]
  · have := h2.le.trans (le_abs_self _)
    linarith [le_max_left |f (EuclideanSpace.single 0 1)| |f (EuclideanSpace.single 0 (-1))|]

theorem meshSquare_subset_of_norm {r : ℝ} (hr : r ≤ 1 / 27) {k : Fin 2 → ℤ}
    (hk : ‖meshCentre r k‖ ≤ 1 / 9) : meshSquare r k ⊆ closedSquare 0 1 := by
  intro x hx i
  have h1 := hx i
  have h2 := (PiLp.norm_apply_le (meshCentre r k) i).trans hk
  rw [Real.norm_eq_abs] at h2
  have h3 := abs_add_le (x i - meshCentre r k i) (meshCentre r k i)
  rw [sub_add_cancel] at h3
  simp only [PiLp.zero_apply, sub_zero]
  linarith

/-- Proof of Proposition 3.2: these squares are counted in `N_r`, with `ρ = 1/4`. -/
theorem nearCount_le {γ c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : triSide n ≤ 1 / 81) (f : C(Plane, ℝ))
    (h : ℝ) : nearCount γ c n (f, h) ≤ armCount f (triSide n) (1 / 4) (closedSquare 0 1) h h := by
  refine ENat.toENNReal_mono (encard_le_encard ?_)
  rintro k ⟨hk, hk'⟩
  have h1 := meshSquare_subset_of_norm (hn.trans (by norm_num)) hk
  refine ⟨h1, hasArms_of_accessible hc (triSide_pos n) (hn.trans (by norm_num)) ⟨?_, hk'⟩⟩
  have h2 := meshCentre_mem_self (triSide_pos n).le k
  exact ⟨_, h2, h1 h2⟩

/-- There are at least `r^{-2} / 729` squares, proof of Proposition 3.2. -/
theorem exists_near_finset {n : ℕ} (hn : 3 ≤ n) : ∃ s : Finset (Fin 2 → ℤ),
    (∀ k ∈ s, ‖meshCentre (triSide n) k‖ ≤ 1 / 9) ∧ (s.card : ℝ) = triSide n ^ (-2 : ℝ) / 729 := by
  have hr := triSide_pos n
  have h3 : triSide n * (3 : ℝ) ^ n = 1 := by
    rw [triSide, zpow_neg, zpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  have h4 : (3 : ℝ) ^ n = 27 * 3 ^ (n - 3) := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, ← pow_add]
    congr 1
    lia
  refine ⟨Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (3 ^ (n - 3)), fun k hk => ?_, ?_⟩
  · rw [Fintype.mem_piFinset] at hk
    have h5 : ∀ i, |meshCentre (triSide n) k i| ≤ 1 / 27 := fun i => by
      obtain ⟨h6, h7⟩ := Finset.mem_Ico.1 (hk i)
      have h6 : (0 : ℝ) ≤ k i := by exact_mod_cast h6
      have h7 : (k i : ℝ) + 1 ≤ 3 ^ (n - 3) := by exact_mod_cast h7
      have h8 : meshCentre (triSide n) k i = triSide n * (k i + 1 / 2) := rfl
      rw [h8, abs_of_nonneg (by positivity)]
      have h9 : triSide n * (k i + 1 / 2) ≤ triSide n * 3 ^ (n - 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hr.le
      rw [h4] at h3
      linarith
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h6 := mul_self_le_mul_self (abs_nonneg _) (h5 0)
    have h7 := mul_self_le_mul_self (abs_nonneg _) (h5 1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith
  · rw [Fintype.card_piFinset]
    simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_zero]
    have h5 : ((3 : ℤ) ^ (n - 3)).toNat = 3 ^ (n - 3) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow, Int.toNat_natCast]
    have h6 : triSide n = (27 * 3 ^ (n - 3))⁻¹ := by
      rw [← h4]
      exact eq_inv_of_mul_eq_one_left h3
    rw [h5, Real.rpow_neg hr.le, Real.rpow_two, eq_div_iff (by norm_num), h6]
    push_cast
    rw [inv_pow, inv_inv]
    ring

/-- The first moment, proof of Proposition 3.2. -/
theorem le_lintegral_nearCount {Q : Measure C(Plane, ℝ)} [IsProbabilityMeasure Q] {γ α c c₂ : ℝ}
    (hc₂ : 0 < c₂) {n : ℕ} (hn : 3 ≤ n)
    (h : ∀ k : Fin 2 → ℤ, ‖meshCentre (triSide n) k‖ ≤ 1 / 9 →
      ENNReal.ofReal (c * triSide n ^ α) ≤ Q {f | IsAccessible f (closedSquare 0 2)
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (-1)) (2 * c₂ * triSide n ^ γ)
        (f (meshCentre (triSide n) k)) (meshSquare (triSide n) k)}) :
    ENNReal.ofReal (2 * c * c₂ / 729 * triSide n ^ (-(2 - γ - α))) ≤
      ∫⁻ p, nearCount γ c₂ n p ∂Q.prod volume := by
  classical
  obtain ⟨s, hs, hcard⟩ := exists_near_finset hn
  have hr := triSide_pos n
  let T : (Fin 2 → ℤ) → Set C(Plane, ℝ) := fun k => {f | IsAccessible f (closedSquare 0 2)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (-1)) (2 * c₂ * triSide n ^ γ)
    (f (meshCentre (triSide n) k)) (meshSquare (triSide n) k)}
  have hT : ∀ k, MeasurableSet (T k) := fun k =>
    ((isOpen_isAccessible (closedSquare 0 2) (meshSquare (triSide n) k) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 (-1)) (2 * c₂ * triSide n ^ γ)).preimage
      (show Continuous fun f : C(Plane, ℝ) => (f, f (meshCentre (triSide n) k)) by
        fun_prop)).measurableSet
  have hw : 0 < c₂ * triSide n ^ γ := by positivity
  have hsec : ∀ f : C(Plane, ℝ), ∑ k ∈ s, (T k).indicator
      (fun _ => ENNReal.ofReal (2 * (c₂ * triSide n ^ γ))) f ≤
      ∫⁻ h, nearCount γ c₂ n (f, h) := by
    intro f
    have h1 : ∀ h, ∑ k ∈ s, (T k ×ˢ (univ : Set ℝ) ∩ {p : C(Plane, ℝ) × ℝ |
        |p.2 - p.1 (meshCentre (triSide n) k)| ≤ c₂ * triSide n ^ γ}).indicator
          (fun _ => (1 : ℝ≥0∞)) (f, h) ≤ nearCount γ c₂ n (f, h) := by
      intro h
      simp only [indicator_apply]
      rw [Finset.sum_boole]
      have h2 : ((s.filter fun k => (f, h) ∈ T k ×ˢ (univ : Set ℝ) ∩ {p : C(Plane, ℝ) × ℝ |
          |p.2 - p.1 (meshCentre (triSide n) k)| ≤ c₂ * triSide n ^ γ} : Finset _) :
          Set (Fin 2 → ℤ)).encard ≤ {k : Fin 2 → ℤ | ‖meshCentre (triSide n) k‖ ≤ 1 / 9 ∧
          IsAccessible f (closedSquare 0 2) (EuclideanSpace.single 0 1)
            (EuclideanSpace.single 0 (-1)) (c₂ * triSide n ^ γ) h
              (meshSquare (triSide n) k)}.encard := by
        refine encard_le_encard fun k hk => ?_
        obtain ⟨hks, ⟨hkT, -⟩, hkh⟩ := Finset.mem_filter.1 hk
        have hkh := abs_le.1 (show |h - f (meshCentre (triSide n) k)| ≤ c₂ * triSide n ^ γ from hkh)
        exact ⟨hs k hks, IsAccessible.mono hkT (by linarith) (by linarith)⟩
      rw [encard_coe_eq_coe_finsetCard] at h2
      have h3 := ENat.toENNReal_mono h2
      rwa [ENat.toENNReal_coe] at h3
    refine le_trans ?_ (lintegral_mono h1)
    rw [lintegral_finsetSum']
    · refine Finset.sum_le_sum fun k _ => ?_
      by_cases hf : f ∈ T k
      · rw [indicator_of_mem hf]
        have h2 : ∀ h, (T k ×ˢ (univ : Set ℝ) ∩ {p : C(Plane, ℝ) × ℝ |
            |p.2 - p.1 (meshCentre (triSide n) k)| ≤ c₂ * triSide n ^ γ}).indicator
            (fun _ => (1 : ℝ≥0∞)) (f, h) = (Icc (f (meshCentre (triSide n) k) - c₂ * triSide n ^ γ)
              (f (meshCentre (triSide n) k) + c₂ * triSide n ^ γ)).indicator 1 h := by
          intro h
          simp only [indicator_apply]
          congr 1
          simp only [mem_inter_iff, mem_prod, hf, mem_univ, true_and, mem_ofPred_eq, abs_le,
            mem_Icc, eq_iff_iff]
          constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
        simp only [h2]
        rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [indicator_of_notMem hf]
        exact zero_le
    · intro k _
      refine Measurable.aemeasurable ?_
      refine (measurable_const.indicator (((hT k).prod MeasurableSet.univ).inter ?_)).comp
        measurable_prodMk_left
      exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  rw [lintegral_prod _ (measurable_nearCount γ c₂ n).aemeasurable]
  refine le_trans ?_ (lintegral_mono hsec)
  rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (hT k)]
  have h2 : ∀ k ∈ s, ENNReal.ofReal (2 * (c₂ * triSide n ^ γ) * (c * triSide n ^ α)) ≤
      ∫⁻ f, (T k).indicator (fun _ => ENNReal.ofReal (2 * (c₂ * triSide n ^ γ))) f ∂Q := by
    intro k hk
    rw [lintegral_indicator_const (hT k), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (h k (hs k hk))
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h2)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), hcard]
  congr 1
  rw [show -(2 - γ - α) = -2 + γ + α by ring, Real.rpow_add hr, Real.rpow_add hr]
  ring

/-- The tail of the largest value at the two points, proof of Proposition 3.2, with constants that
do not depend on the stream. -/
theorem exists_tail_bound (hH : StreamHolder.Stmt) {φ : Plane → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hφ : IsKernel φ) (hμ : IsScaleMeasure μ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) : ∃ K : ℝ, 0 < K ∧ EveryStream φ μ γ fun P ψ => ∀ L : ℝ, 0 < L →
      ∫⁻ ω, {ω | L < max |ψ ω (EuclideanSpace.single 0 1)|
          |ψ ω (EuclideanSpace.single 0 (-1))|}.indicator (fun ω => ENNReal.ofReal
        (2 * max |ψ ω (EuclideanSpace.single 0 1)| |ψ ω (EuclideanSpace.single 0 (-1))|)) ω ∂P ≤
        ENNReal.ofReal (K / L) := by
  set b := min (γ / 2) (1 - γ) with hb
  have hb0 : 0 < b := lt_min (by linarith [hγ.1]) (by linarith [hγ.2])
  obtain ⟨c, C, hc, hH⟩ := hH φ μ hφ hμ b hb0
  refine ⟨2 / c * max C 1, by positivity, fun Ω _ P _ ψ hψ L hL => ?_⟩
  obtain ⟨N, hN, hN1, hN2⟩ := hH b γ le_rfl (by linarith [min_le_left (γ / 2) (1 - γ)])
    (by linarith [min_le_right (γ / 2) (1 - γ)]) Ω P ψ hψ 0 1 one_pos
  have h1 : ∀ᵐ ω ∂P, {ω | L < max |ψ ω (EuclideanSpace.single 0 1)|
      |ψ ω (EuclideanSpace.single 0 (-1))|}.indicator (fun ω => ENNReal.ofReal
        (2 * max |ψ ω (EuclideanSpace.single 0 1)| |ψ ω (EuclideanSpace.single 0 (-1))|)) ω ≤
      ENNReal.ofReal (2 / (c * L)) * ENNReal.ofReal (Real.exp (c * N ω ^ 2)) := by
    filter_upwards [hN1, hψ.ae_zero] with ω h2 h3
    by_cases hω : L < max |ψ ω (EuclideanSpace.single 0 1)| |ψ ω (EuclideanSpace.single 0 (-1))|
    swap
    · rw [indicator_of_notMem (by exact hω)]
      exact zero_le
    rw [indicator_of_mem (by exact hω), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ∀ a : ℝ, |a| = 1 → |ψ ω (EuclideanSpace.single 0 a)| ≤ N ω := fun a ha => by
      have hn : ‖(EuclideanSpace.single 0 a : Plane)‖ = 1 := by simp [ha]
      have := h2 (EuclideanSpace.single 0 a) (by simp [ha]) 0 (by simp)
      rwa [h3, sub_zero, sub_zero, hn, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at this
    set m := max |ψ ω (EuclideanSpace.single 0 1)| |ψ ω (EuclideanSpace.single 0 (-1))|
    have hmN : m ≤ N ω := max_le (h4 1 (by simp)) (h4 (-1) (by simp))
    have hm0 : 0 < m := hL.trans hω
    have h5 : c * N ω ^ 2 ≤ Real.exp (c * N ω ^ 2) := by
      linarith [Real.add_one_le_exp (c * N ω ^ 2)]
    have h6 : m * L ≤ N ω ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (hN2.trans (ENNReal.ofReal_le_ofReal (le_max_left C 1)))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- **Assembly of Proposition 3.2 (iv)**. -/
theorem CountLower.proof_of (hT : ReachedSquare.Stmt) (hM : CountMoments.Stmt)
    (hH : StreamHolder.Stmt) : CountLower.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα
  obtain ⟨c, c₂, hc, hc₂, hT⟩ := hT φ μ hφ hμ γ hγ α hα
  obtain ⟨C, hC, hM⟩ := hM φ μ hφ hμ γ hγ α hα (1 / 4) ⟨by norm_num, by norm_num⟩ 2 (by norm_num)
  obtain ⟨K, hK, hK'⟩ := exists_tail_bound hH hφ hμ hγ
  obtain ⟨c₀, hc₀, hlow⟩ := exists_lower_prob (a₀ := 2 * c * c₂ / 729) (by positivity) hC hK
  refine ⟨min c₀ c₂, 1 / 81, lt_min hc₀ hc₂, by norm_num,
    fun Ω _ P _ ψ hψ H hHm hHlaw hind r hr hr81 => ?_⟩
  have hm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = triSide n := by
    obtain ⟨z, rfl⟩ := hr
    have hz : z ≤ 0 := by
      by_contra! hz
      have := one_lt_zpow₀ (by norm_num : (1 : ℝ) < 3) hz
      linarith
    exact ⟨z.natAbs, by rw [triSide]; congr 1; lia⟩
  have hr0 := triSide_pos n
  have hn : 3 ≤ n := by
    by_contra! h
    have : triSide 3 ≤ triSide n := by
      rw [triSide, triSide]
      exact zpow_le_zpow_right₀ (by norm_num) (by lia)
    have h3 : triSide 3 = 1 / 27 := by norm_num [triSide]
    linarith
  set D := 2 - γ - α with hD
  have hA : 0 < triSide n ^ (-D) := by positivity
  have hmin : 0 < min c₀ c₂ := lt_min hc₀ hc₂
  set S : Set (C(Plane, ℝ) × ℝ) := {p | ENNReal.ofReal (min c₀ c₂ * triSide n ^ (-D)) ≤
    ({k : Fin 2 → ℤ | (meshSquare (triSide n) k ∩ closedSquare 0 1).Nonempty ∧
      IsAccessible p.1 (closedSquare 0 2) (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 (-1)) (min c₀ c₂ * triSide n ^ γ) p.2
          (meshSquare (triSide n) k)}.encard : ℝ≥0∞)} with hS
  have hSm : MeasurableSet S := by
    refine measurableSet_le measurable_const (measurable_encard (A := fun k =>
      {p : C(Plane, ℝ) × ℝ | (meshSquare (triSide n) k ∩ closedSquare 0 1).Nonempty ∧
        IsAccessible p.1 (closedSquare 0 2) (EuclideanSpace.single 0 1)
          (EuclideanSpace.single 0 (-1)) (min c₀ c₂ * triSide n ^ γ) p.2
            (meshSquare (triSide n) k)}) fun k => ?_)
    exact (MeasurableSet.const _).inter (isOpen_isAccessible _ _ _ _ _).measurableSet
  have hpair : Measurable fun ω => (ψ ω, H ω) := hm.prodMk hHm
  refine ⟨hpair hSm, ?_⟩
  change _ ≤ P ((fun ω => (ψ ω, H ω)) ⁻¹' S)
  have hprob : IsProbabilityMeasure (P.map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hlaw : P.map (fun ω => (ψ ω, H ω)) = (P.map ψ).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hHm.aemeasurable).1 hind.symm, hHlaw]
  rw [← Measure.map_apply hpair hSm, hlaw]
  have hcount := measurable_nearCount γ c₂ n
  refine (ENNReal.ofReal_le_ofReal (min_le_left c₀ c₂)).trans
    ((hlow (P.map ψ) (nearCount γ c₂ n) (fun f => max |f (EuclideanSpace.single 0 1)|
      |f (EuclideanSpace.single 0 (-1))|) (triSide n ^ (-D)) hA hcount ?_ ?_ ?_ ?_ ?_ ?_).trans
      (measure_mono ?_))
  · exact Continuous.measurable (by fun_prop)
  · exact fun f h => abs_le_of_nearCount hc₂.le
  · intro p
    unfold nearCount
    set N : ℕ∞ := encard _
    have : N ≤ N ^ 2 := by
      induction N using ENat.recTopCoe with
      | top => simp
      | coe j => exact_mod_cast Nat.le_self_pow two_ne_zero j
    exact_mod_cast ENat.toENNReal_mono this
  · refine le_lintegral_nearCount hc₂ hn fun k hk => ?_
    refine (hT Ω P ψ hψ (triSide n) (isTriadic_neg n) (hr81.trans (by norm_num)) k hk).trans ?_
    rw [Measure.map_apply hm]
    · rfl
    · exact ((isOpen_isAccessible (closedSquare 0 2) (meshSquare (triSide n) k)
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (-1))
        (2 * c₂ * triSide n ^ γ)).preimage
        (show Continuous fun f : C(Plane, ℝ) => (f, f (meshCentre (triSide n) k)) by
          fun_prop)).measurableSet
  · rw [lintegral_prod _ (hcount.pow_const 2).aemeasurable,
      lintegral_map (hcount.pow_const 2).lintegral_prod_right' hm]
    refine (lintegral_mono fun ω => lintegral_mono fun h =>
      pow_le_pow_left' (nearCount_le hc₂.le hr81 (ψ ω) h) 2).trans ?_
    refine (hM Ω P ψ hψ (triSide n) (isTriadic_neg n) (by linarith) 0 1 (by linarith)
      le_rfl).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Real.one_rpow, mul_one, ← Real.rpow_natCast (triSide n ^ (-D)), ← Real.rpow_mul hr0.le]
    congr 2
    push_cast
    ring
  · intro L hL
    rw [lintegral_map _ hm]
    · exact hK' Ω P ψ hψ L hL
    · have h1 : Measurable fun f : C(Plane, ℝ) => max |f (EuclideanSpace.single 0 1)|
          |f (EuclideanSpace.single 0 (-1))| := Continuous.measurable (by fun_prop)
      exact (h1.const_mul 2).ennreal_ofReal.indicator (measurableSet_lt measurable_const h1)
  · intro p hp
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hA.le)).trans
      (le_trans hp (ENat.toENNReal_mono (encard_le_encard ?_)))
    rintro k ⟨hk, hk'⟩
    have h2 := meshCentre_mem_self hr0.le k
    have h3 := mul_le_mul_of_nonneg_right (min_le_right c₀ c₂)
      (Real.rpow_nonneg hr0.le γ)
    exact ⟨⟨_, h2, meshSquare_subset_of_norm (hr81.trans (by norm_num)) hk h2⟩,
      hk'.mono (by linarith) (by linarith)⟩

end PlanarASD
