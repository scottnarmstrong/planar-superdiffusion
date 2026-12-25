module

public import PlanarASD.Proofs.Contours.Lines.Sweep
public import PlanarASD.Proofs.Contours.Lines.Boundary
public import PlanarASD.Proofs.PDE.Means.LineSlices
public import PlanarASD.Proofs.Topology.Thresholds
public import PlanarASD.Statements.Contours.Narrow

/-! Few levels have a long connected set in a narrow band, (9.15), proof of Proposition 9.2
(`RemainingLevels.Stmt`). The set `G` is the union of the squares of side `3 r` around the mesh
squares which are counted by hypothesis (ii); no compactness of the union of the connected sets is
needed. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.CurveLines

/-- The squares of side `3 r` around the centres `c k`. -/
@[expose] def thick {κ : Type*} (S : Finset κ) (c : κ → ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  ⋃ k ∈ S, Icc ((c k).1 - 3 * r / 2) ((c k).1 + 3 * r / 2) ×ˢ
    Icc ((c k).2 - 3 * r / 2) ((c k).2 + 3 * r / 2)

lemma isClosed_thick {κ : Type*} (S : Finset κ) (c : κ → ℝ × ℝ) (r : ℝ) :
    IsClosed (thick S c r) :=
  S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc

lemma volume_thick_le {κ : Type*} (S : Finset κ) (c : κ → ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (thick S c r) ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal (9 * r ^ 2) := by
  refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
  have e : ∀ k ∈ S, volume (Icc ((c k).1 - 3 * r / 2) ((c k).1 + 3 * r / 2) ×ˢ
      Icc ((c k).2 - 3 * r / 2) ((c k).2 + 3 * r / 2)) = ENNReal.ofReal (9 * r ^ 2) := by
    intro k _
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]

lemma measurable_lineSeminormSq {s : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : Continuous fun q : ℝ × ℝ => v q.1 q.2) (I : Set ℝ) :
    Measurable fun y => lineSeminormSq s I (v · y) := by
  unfold lineSeminormSq
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
    ∫⁻ x' in I, ENNReal.ofReal (|v p.2 p.1 - v x' p.1| ^ 2 / |p.2 - x'| ^ (1 + 2 * s))) ?_
  refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ =>
    ENNReal.ofReal (|v q.1.2 q.1.1 - v q.2 q.1.1| ^ 2 / |q.1.2 - q.2| ^ (1 + 2 * s))) ?_
  have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => v q.1.2 q.1.1 :=
    (hv.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_fst))).measurable
  have h2 : Measurable fun q : (ℝ × ℝ) × ℝ => v q.2 q.1.1 :=
    (hv.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).measurable
  refine ENNReal.measurable_ofReal.comp ?_
  exact ((h1.sub h2).norm.pow_const 2).div
    (((measurable_snd.comp measurable_fst).sub measurable_snd).norm.pow_const _)

/-- One of the two directions of (9.15). -/
lemma volume_band_le {κ : Type*} {s C α β L r d₀ : ℝ} (hs : 1 / 2 < s) (hC : 0 ≤ C)
    (hr : 0 < r) (hrL : r ≤ 2 * L) (hL : 0 < L) (v : ℝ → ℝ → ℝ)
    (hv : Continuous fun q : ℝ × ℝ => v q.1 q.2)
    (hosc : ∀ (c d : ℝ) (w : ℝ → ℝ), c < d → ContinuousOn w (Icc c d) → ∀ x ∈ Icc c d,
      ∀ y ∈ Icc c d, ENNReal.ofReal (|w x - w y| ^ 2) ≤
        ENNReal.ofReal (C * (d - c) ^ (2 * s - 1)) * lineSeminormSq s (Icc c d) w)
    (S : Finset κ) (c : κ → ℝ × ℝ) {M : ℝ} (hcard : (S.card : ℝ) ≤ M) (T : Set ℝ)
    (hT : ∀ t ∈ T, ∃ E : Set (ℝ × ℝ), (∃ y₀, Icc y₀ (y₀ + d₀) ⊆ Prod.snd '' E) ∧ 0 ≤ d₀ ∧
      E ⊆ Icc α (α + L) ×ˢ Icc β (β + L) ∧ (∀ p ∈ E, v p.1 p.2 = t) ∧
      ∀ p ∈ E, ∃ k ∈ S, |p.1 - (c k).1| ≤ r / 2 ∧ |p.2 - (c k).2| ≤ r / 2) :
    ENNReal.ofReal d₀ * volume T ≤
      ENNReal.ofReal (27 * C * M * r ^ (2 * s)) ^ (1 / 2 : ℝ) *
        (∫⁻ y in Icc β (β + L), lineSeminormSq s (Icc α (α + L)) (v · y)) ^ (1 / 2 : ℝ) := by
  set n := ⌈L / r⌉₊ with hndef
  have hn : 0 < n := Nat.ceil_pos.2 (div_pos hL hr)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set ℓ := L / n with hℓdef
  have hℓ : 0 < ℓ := div_pos hL hnr
  have hnℓ : (n : ℝ) * ℓ = L := by
    rw [hℓdef]
    field_simp
  have hℓr : ℓ ≤ r := by
    rw [hℓdef, div_le_iff₀ hnr]
    have h := (div_le_iff₀ hr).1 (Nat.le_ceil (L / r))
    rw [← hndef] at h
    linarith
  have hrℓ : r / 3 ≤ ℓ := by
    have h1 : (n : ℝ) < L / r + 1 := Nat.ceil_lt_add_one (div_nonneg hL.le hr.le)
    have h2 : (n : ℝ) * r ≤ L + r := by
      have := mul_le_mul_of_nonneg_right h1.le hr.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hr.ne'] at this
    rw [hℓdef, le_div_iff₀ hnr]
    linarith
  have hsw := volume_swept_le (f := v) (G := thick S c r) (α := α) (β := β) (L := L) (ℓ := ℓ)
    (s := s) (C := C) (n := n) (I₀ := Icc α (α + L)) (h := d₀) hℓ hnℓ (isClosed_thick _ _ _)
    hv.continuousOn Subset.rfl
    (fun y _ a b hab _ => hosc a b (v · y) hab
      (hv.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (measurable_lineSeminormSq hv _).aemeasurable T ?_
  swap
  · intro t ht
    obtain ⟨E, ⟨y₀, hy₀⟩, hd, hE, hvt, hk⟩ := hT t ht
    refine ⟨y₀, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hy₀ hy
      exact (hE hp).2
    obtain ⟨p, hp, hpy⟩ := hy₀ hy
    have hp1 := (hE hp).1
    set j := min ⌊(p.1 - α) / ℓ⌋₊ (n - 1) with hj
    have hjn : j < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have h0 : 0 ≤ (p.1 - α) / ℓ := div_nonneg (by linarith [hp1.1]) hℓ.le
    have hmem : p.1 ∈ piece α ℓ j := by
      constructor
      · have : (j : ℝ) ≤ (p.1 - α) / ℓ :=
          (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)
        rw [le_div_iff₀ hℓ] at this
        linarith
      · have : (p.1 - α) / ℓ ≤ j + 1 := by
          rcases le_total ⌊(p.1 - α) / ℓ⌋₊ (n - 1) with h | h
          · rw [hj, min_eq_left h]
            exact (Nat.lt_floor_add_one _).le
          · rw [hj, min_eq_right h, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
              sub_add_cancel, div_le_iff₀ hℓ, hnℓ]
            linarith [hp1.2]
        rw [div_le_iff₀ hℓ] at this
        linarith
    refine ⟨j, hjn, ?_, fun x hx => ?_, p.1, hmem, ?_⟩
    · exact hpy ▸ (hE hp).2
    · obtain ⟨k, hkS, k1, k2⟩ := hk p hp
      have hxp : |x - p.1| ≤ ℓ := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hmem.1, hmem.2]
      have e1 : |x - (c k).1| ≤ 3 * r / 2 := by
        have := abs_sub_le x p.1 (c k).1
        linarith
      have e2 : |y - (c k).2| ≤ 3 * r / 2 := by
        rw [← hpy]
        linarith
      rw [abs_le] at e1 e2
      refine mem_iUnion₂.2 ⟨k, hkS, ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith [e1.1, e1.2,
        e2.1, e2.2]
    · rw [← hpy]
      exact hvt p hp
  refine hsw.trans (mul_le_mul_left ?_ _)
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans hcard
  have vol : volume (thick S c r) / ENNReal.ofReal ℓ ≤ ENNReal.ofReal (27 * M * r) := by
    refine ENNReal.div_le_of_le_mul ((volume_thick_le S c hr.le).trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (S.card : ℝ) * (9 * r ^ 2) ≤ M * (9 * r ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : M * (9 * r ^ 2) = 27 * M * r * (r / 3) := by ring
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left hrℓ (by positivity)))
  have pw : C * ℓ ^ (2 * s - 1) ≤ C * r ^ (2 * s - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hℓ.le hℓr (by linarith)) hC
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal pw) (by norm_num))
    (ENNReal.rpow_le_rpow vol (by norm_num))).trans (le_of_eq ?_)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg hr.le _))]
  congr 2
  have : r ^ (2 * s) = r ^ (2 * s - 1) * r := by
    rw [← Real.rpow_add_one hr.ne']
    congr 1
    ring
  rw [this]
  ring

/-- The triadic number with `x ≤ r ^ γ < 3 ^ γ x`. -/
lemma exists_triadic {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ r : ℝ, IsTriadic r ∧ 0 < r ∧ r ≤ 1 ∧ x ≤ r ^ γ ∧ r ^ γ ≤ 3 ^ γ * x := by
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have d0 : 0 < γ * Real.log 3 := mul_pos hγ l3
  set t := Real.log x / (γ * Real.log 3) with ht
  set n := ⌈t⌉ with hn
  have t0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx.le hx1) d0.le
  have n0 : n ≤ 0 := Int.ceil_le.2 (by simpa using t0)
  have hr : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have lr : Real.log (((3 : ℝ) ^ n) ^ γ) = n * (γ * Real.log 3) := by
    rw [Real.log_rpow hr, Real.log_zpow]
    ring
  have e : t * (γ * Real.log 3) = Real.log x := by
    rw [ht, div_mul_cancel₀ _ d0.ne']
  refine ⟨3 ^ n, ⟨n, rfl⟩, hr, ?_, ?_, ?_⟩
  · simpa using zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) n0
  · rw [← Real.log_le_log_iff hx (Real.rpow_pos_of_pos hr _), lr, ← e]
    exact mul_le_mul_of_nonneg_right (Int.le_ceil _) d0.le
  · have h3 : (0 : ℝ) < 3 ^ γ := Real.rpow_pos_of_pos (by norm_num) _
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hr _) (mul_pos h3 hx), lr,
      Real.log_mul h3.ne' hx.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 3), ← e]
    have := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one t).le d0.le
    rw [← hn] at this
    linarith

end PlanarASD.CurveLines

namespace PlanarASD

open CurveLines Means

/-- **(9.15)**, proof of Proposition 9.2: few levels have a long connected set in a narrow band. -/
theorem RemainingLevels.proof : RemainingLevels.Stmt := by
  intro γ a s lam A hγ ha hs hlam
  obtain ⟨C1, hC1, hosc⟩ := LineOsc.proof s hs
  obtain ⟨C2, hC2, hsl⟩ := LineSlices.proof s ⟨by linarith [hs.1], hs.2⟩ 1 le_rfl
  set A' := max A 0 with hA'
  set e := (2 * s - 2 + lam) / (2 * γ) with he
  have e0 : 0 < e := div_pos (by linarith) (by linarith [hγ.1])
  set K := √(27 * C1 * A' * C2) with hK
  set C := (4 / a) * (K + 1) * (3 ^ (1 + γ) : ℝ) ^ e with hC
  have a0 : 0 < a := ha.1
  have C0 : 0 < C := by
    rw [hC]
    have : 0 < K + 1 := by positivity
    have h3 : (0 : ℝ) < (3 ^ (1 + γ) : ℝ) ^ e :=
      Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _) _
    positivity
  refine ⟨C, C0, fun z ψ u hfew hu d hd h => ?_⟩
  have d0 : 0 < d := hd.1
  obtain ⟨r, htri, r0, r1, hr1, hr2⟩ := exists_triadic hγ.1 (show 0 < 3 * d by linarith)
    (by linarith [hd.2])
  -- the counted mesh squares
  set Sset := {k : Fin 2 → ℤ | ∃ E ⊆ innerSquare z a, IsConnected E ∧
    (meshSquare r k ∩ E).Nonempty ∧ a ≤ Metric.diam E ∧ ∀ x ∈ E, |ψ x - h| ≤ r ^ γ} with hSset
  have hcount : (Sset.encard : ℝ≥0∞) ≤ ENNReal.ofReal (A' * r ^ (lam - 2)) :=
    (hfew r htri r1 h).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg r0.le _)))
  have hfin : Sset.Finite := by
    rw [← Set.encard_lt_top_iff, lt_top_iff_ne_top]
    intro htop
    rw [htop, ENat.toENNReal_top] at hcount
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hcount)
  set S := hfin.toFinset with hS
  have hcard : (S.card : ℝ) ≤ A' * r ^ (lam - 2) := by
    rw [hfin.encard_eq_coe_toFinset_card, ← hS] at hcount
    have h0 : 0 ≤ A' * r ^ (lam - 2) :=
      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg r0.le _)
    rw [← ENNReal.ofReal_le_ofReal_iff h0, ENNReal.ofReal_natCast]
    exact_mod_cast hcount
  -- the inner square
  set L := 1 - 2 * a with hLdef
  have L0 : 0 < L := by rw [hLdef]; linarith [ha.2]
  have rL : r ≤ 2 * L := by rw [hLdef]; linarith [ha.2]
  set α := z 0 - L / 2 with hα
  set β := z 1 - L / 2 with hβ
  set v : ℝ → ℝ → ℝ := fun x y =>
    u (pt (max α (min x (α + L)), max β (min y (β + L)))) with hv
  have mem_in : ∀ x y, x ∈ Icc α (α + L) → y ∈ Icc β (β + L) → pt (x, y) ∈ openSquare z 1 := by
    intro x y hx hy i
    have h1 := hx.1
    have h2 := hx.2
    have h3 := hy.1
    have h4 := hy.2
    rw [abs_lt]
    fin_cases i
    · change -(1 / 2) < x - z 0 ∧ x - z 0 < 1 / 2
      constructor <;> linarith
    · change -(1 / 2) < y - z 1 ∧ y - z 1 < 1 / 2
      constructor <;> linarith
  have clamp : ∀ (c x : ℝ), max c (min x (c + L)) ∈ Icc c (c + L) := fun c x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have clamp_eq : ∀ (c x : ℝ), x ∈ Icc c (c + L) → max c (min x (c + L)) = x := fun c x hx => by
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have ptc : Continuous pt := by
    have e : pt = fun q : ℝ × ℝ => !₂[q.1, q.2] := funext fun q => pt_eq_vec q.1 q.2
    rw [e]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have vc : Continuous fun q : ℝ × ℝ => v q.1 q.2 := by
    refine hu.comp_continuous (ptc.comp ?_) fun q => mem_in _ _ (clamp _ _) (clamp _ _)
    exact (continuous_const.max (continuous_fst.min continuous_const)).prodMk
      (continuous_const.max (continuous_snd.min continuous_const))
  have vu : ∀ x y, x ∈ Icc α (α + L) → y ∈ Icc β (β + L) → v x y = u !₂[x, y] := by
    intro x y hx hy
    simp only [hv, clamp_eq _ _ hx, clamp_eq _ _ hy, pt_eq_vec]
  -- the energies on the lines
  set p0 : Plane := !₂[α, β] with hp0
  set p1 : Plane := !₂[α + L, β + L] with hp1
  have rect_sub : closedRect p0 p1 ⊆ openSquare z 1 := by
    intro x hx
    have h0 := hx 0
    have h1 := hx 1
    have := mem_in (x 0) (x 1) h0 h1
    rwa [pt_coords] at this
  have slices := hsl p0 p1 (fun i => by
      fin_cases i
      · change α < α + L
        linarith
      · change β < β + L
        linarith)
    (by change α + L - α ≤ 1 * (β + L - β); linarith)
    (by change β + L - β ≤ 1 * (α + L - α); linarith) u (by
      have hc : IsClosed (closedRect p0 p1) := by
        have e : closedRect p0 p1 = ⋂ i, {x : Plane | p0 i ≤ x i ∧ x i ≤ p1 i} := by
          ext x
          simp [closedRect]
        rw [e]
        refine isClosed_iInter fun i => ?_
        exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
          (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)
      exact (hu.mono rect_sub).aestronglyMeasurable hc.measurableSet)
  have mono : hsSeminormSq s (closedRect p0 p1) u ≤ hsSeminormSq s (openSquare z 1) u := by
    unfold hsSeminormSq
    exact (lintegral_mono fun x => lintegral_mono_set rect_sub).trans
      (lintegral_mono_set rect_sub)
  set N := hsSize s z u with hN
  have en : horizontalEnergy s (Ioo α (α + L)) (Ioo β (β + L)) u +
      verticalEnergy s (Ioo α (α + L)) (Ioo β (β + L)) u ≤
      ENNReal.ofReal C2 * hsSeminormSq s (openSquare z 1) u :=
    le_trans slices (mul_le_mul_right mono _)
  have e1 : ∫⁻ y in Icc β (β + L), lineSeminormSq s (Icc α (α + L)) (v · y) ≤
      ENNReal.ofReal C2 * hsSeminormSq s (openSquare z 1) u := by
    refine le_trans (le_of_eq ?_) (le_trans le_self_add en)
    unfold horizontalEnergy
    rw [restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    simp only [lineSeminormSq, restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun x' hx' => ?_
    simp only [vu x y hx hy, vu x' y hx' hy]
  have e2 : ∫⁻ x in Icc α (α + L), lineSeminormSq s (Icc β (β + L)) (fun y => v x y) ≤
      ENNReal.ofReal C2 * hsSeminormSq s (openSquare z 1) u := by
    refine le_trans (le_of_eq ?_) (le_trans le_add_self en)
    unfold verticalEnergy
    rw [restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp only [lineSeminormSq, restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun y' hy' => ?_
    simp only [vu x y hx hy, vu x y' hx hy']
  -- the two directions
  set T := {t : ℝ | ∃ E ⊆ innerSquare z a, IsCompact E ∧ IsConnected E ∧ a ≤ Metric.diam E ∧
    ∀ x ∈ E, u x = t ∧ |ψ x - h| ≤ 3 * d} with hTdef
  set P : Fin 2 → Set ℝ := fun i => {t | ∃ E ⊆ innerSquare z a, IsConnected E ∧
    a ≤ Metric.diam E ∧ (∀ x ∈ E, u x = t ∧ |ψ x - h| ≤ 3 * d) ∧
    ∃ y₀, Icc y₀ (y₀ + a / 2) ⊆ (fun x : Plane => x i) '' E} with hP
  have cover : T ⊆ P 1 ∪ P 0 := by
    rintro t ⟨E, hE, -, hEc, hdiam, hEt⟩
    obtain ⟨k, y₀, hk⟩ := ProjectionInterval.proof E a hEc.isPreconnected a0 hdiam
    fin_cases k
    · exact Or.inr ⟨E, hE, hEc, hdiam, hEt, y₀, hk⟩
    · exact Or.inl ⟨E, hE, hEc, hdiam, hEt, y₀, hk⟩
  -- facts on a point of a long set
  have point : ∀ E ⊆ innerSquare z a, IsConnected E → a ≤ Metric.diam E →
      (∀ x ∈ E, |ψ x - h| ≤ 3 * d) → ∀ x ∈ E, x 0 ∈ Icc α (α + L) ∧ x 1 ∈ Icc β (β + L) ∧
      ∃ k ∈ S, |x 0 - meshCentre r k 0| ≤ r / 2 ∧ |x 1 - meshCentre r k 1| ≤ r / 2 := by
    intro E hE hEc hdiam hψ x hx
    have h0 := abs_le.1 (hE hx 0)
    have h1 := abs_le.1 (hE hx 1)
    rw [← hLdef] at h0 h1
    refine ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
    set k : Fin 2 → ℤ := fun i => ⌊x i / r⌋ with hk
    have hmem : x ∈ meshSquare r k := by
      rw [mem_meshSquare]
      intro i
      have f1 := (le_div_iff₀ r0).1 (Int.floor_le (x i / r))
      have f2 := (div_lt_iff₀ r0).1 (Int.lt_floor_add_one (x i / r))
      constructor
      · change r * (⌊x i / r⌋ : ℝ) ≤ x i
        linarith
      · change x i ≤ r * ((⌊x i / r⌋ : ℝ) + 1)
        linarith
    refine ⟨k, ?_, hmem 0, hmem 1⟩
    rw [hS, hfin.mem_toFinset]
    exact ⟨E, hE, hEc, ⟨x, hmem, hx⟩, hdiam, fun y hy => (hψ y hy).trans hr1⟩
  have B1 := volume_band_le (α := α) (β := β) (L := L) (d₀ := a / 2) hs.1 hC1.le r0 rL L0 v vc
    hosc S (fun k => (meshCentre r k 0, meshCentre r k 1)) hcard (P 1) (by
      rintro t ⟨E, hE, hEc, hdiam, hEt, y₀, hy₀⟩
      have pf := point E hE hEc hdiam fun x hx => (hEt x hx).2
      refine ⟨(fun x : Plane => (x 0, x 1)) '' E, ⟨y₀, ?_⟩, by linarith, ?_, ?_, ?_⟩
      · rw [image_image]
        exact hy₀
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨(pf x hx).1, (pf x hx).2.1⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [vu _ _ (pf x hx).1 (pf x hx).2.1, ← pt_eq_vec, pt_coords]
        exact (hEt x hx).1
      · rintro _ ⟨x, hx, rfl⟩
        exact (pf x hx).2.2)
  have vc' : Continuous fun q : ℝ × ℝ => v q.2 q.1 := vc.comp continuous_swap
  have B0 := volume_band_le (α := β) (β := α) (L := L) (d₀ := a / 2) hs.1 hC1.le r0 rL L0
    (fun y x => v x y) vc' hosc S (fun k => (meshCentre r k 1, meshCentre r k 0)) hcard (P 0) (by
      rintro t ⟨E, hE, hEc, hdiam, hEt, y₀, hy₀⟩
      have pf := point E hE hEc hdiam fun x hx => (hEt x hx).2
      refine ⟨(fun x : Plane => (x 1, x 0)) '' E, ⟨y₀, ?_⟩, by linarith, ?_, ?_, ?_⟩
      · rw [image_image]
        exact hy₀
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨(pf x hx).2.1, (pf x hx).1⟩
      · rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [vu _ _ (pf x hx).1 (pf x hx).2.1, ← pt_eq_vec, pt_coords]
        exact (hEt x hx).1
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨k, hk, k0, k1⟩ := (pf x hx).2.2
        exact ⟨k, hk, k1, k0⟩)
  -- the constant
  set X := 27 * C1 * (A' * r ^ (lam - 2)) * r ^ (2 * s) with hX
  have hA0 : 0 ≤ A' := le_max_right _ _
  have dir : ∀ (Ts : Set ℝ) (E : ℝ≥0∞), E ≤ ENNReal.ofReal C2 *
      hsSeminormSq s (openSquare z 1) u →
      ENNReal.ofReal (a / 2) * volume Ts ≤ ENNReal.ofReal X ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) →
      volume Ts ≤ ENNReal.ofReal (C / 2 * d ^ e) * N := by
    intro Ts E hE hb
    have step : ENNReal.ofReal X ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (a / 2) * (ENNReal.ofReal (C / 2 * d ^ e) * N) := by
      refine (mul_le_mul_right (ENNReal.rpow_le_rpow hE (by norm_num)) _).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hN, hsSize,
        ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith : 0 ≤ a / 2)]
      refine mul_le_mul_left ?_ _
      have X0 : 0 ≤ X := by
        rw [hX]
        have := Real.rpow_nonneg r0.le (lam - 2)
        have := Real.rpow_nonneg r0.le (2 * s)
        positivity
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_mul X0, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg X0 hC2.le)
          (by norm_num), ← Real.sqrt_eq_rpow]
      refine ENNReal.ofReal_le_ofReal ?_
      have pw : r ^ (lam - 2) * r ^ (2 * s) = (r ^ (s - 1 + lam / 2)) ^ 2 := by
        rw [sq, ← Real.rpow_add r0, ← Real.rpow_add r0]
        congr 1
        ring
      have eX : X * C2 = (27 * C1 * A' * C2) * (r ^ (s - 1 + lam / 2)) ^ 2 := by
        rw [hX, ← pw]
        ring
      rw [eX, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg r0.le _), ← hK]
      have er : r ^ (s - 1 + lam / 2) = (r ^ γ) ^ e := by
        rw [← Real.rpow_mul r0.le, he]
        congr 1
        have := hγ.1.ne'
        field_simp
      have le3 : r ^ γ ≤ 3 ^ (1 + γ) * d := by
        refine hr2.trans (le_of_eq ?_)
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        ring
      have h3 : (0 : ℝ) < 3 ^ (1 + γ) := Real.rpow_pos_of_pos (by norm_num) _
      have rpw : r ^ (s - 1 + lam / 2) ≤ (3 ^ (1 + γ)) ^ e * d ^ e := by
        rw [er, ← Real.mul_rpow h3.le d0.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg r0.le _) le3 e0.le
      have eC : a / 2 * (C / 2 * d ^ e) = (K + 1) * ((3 ^ (1 + γ)) ^ e * d ^ e) := by
        rw [hC]
        field_simp
        ring
      rw [eC]
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one) rpw (Real.rpow_nonneg r0.le _)
        (by positivity)
    have a2 : ENNReal.ofReal (a / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    exact (ENNReal.mul_le_mul_iff_right a2 ENNReal.ofReal_ne_top).1 (hb.trans step)
  have D1 := dir _ _ e1 B1
  have D0 := dir _ _ e2 B0
  calc volume T ≤ volume (P 1) + volume (P 0) := (measure_mono cover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C / 2 * d ^ e) * N + ENNReal.ofReal (C / 2 * d ^ e) * N :=
        add_le_add D1 D0
    _ = ENNReal.ofReal (C * d ^ e) * N := by
        have h0 : 0 ≤ C / 2 * d ^ e := mul_nonneg (by linarith) (Real.rpow_nonneg d0.le _)
        rw [← add_mul, ← ENNReal.ofReal_add h0 h0]
        congr 2
        ring

end PlanarASD

end
