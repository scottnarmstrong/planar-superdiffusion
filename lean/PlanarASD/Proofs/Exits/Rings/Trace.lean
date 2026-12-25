module

public import PlanarASD.Statements.Exits.Ring
public import PlanarASD.Proofs.Inverse.AssemblySobolev
public import PlanarASD.Proofs.PDE.Spaces.Facts

/-! `CostTrace.Stmt`, Lemma 13.3.
The triangle inequality of the paper is replaced by the Cauchy-Schwarz inequality with geometric
weights. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarASD.Rings

open InverseAsm

/-! ## Two elementary inequalities -/

/-- The difference of the mean of `f` over a square and a number, in the mean square. -/
private theorem sq_mean_sub_le (z : Plane) {s : ℝ} (hs : 0 < s) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict (openSquare z s))) (m : ℝ) :
    s ^ 2 * ((⨍ x in openSquare z s, f x) - m) ^ 2 ≤ ∫ x in openSquare z s, (f x - m) ^ 2 := by
  have := isFiniteMeasure_square z hs
  set a := ⨍ x in openSquare z s, f x with ha
  have hi : IntegrableOn f (openSquare z s) := hf.integrable one_le_two
  have hsq : IntegrableOn (fun x => (f x - m) ^ 2) (openSquare z s) :=
    (hf.sub (memLp_const m)).integrable_sq
  have hsq' : IntegrableOn (fun x => (f x - a) ^ 2) (openSquare z s) :=
    (hf.sub (memLp_const a)).integrable_sq
  have hmean : ∫ x in openSquare z s, f x = s ^ 2 * a := by
    rw [ha, setAverage_square z hs, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero 2 hs.ne')]
  have hvol : volume.real (openSquare z s) = s ^ 2 := volume_real_openSquare z hs
  have e : ∫ x in openSquare z s, (f x - m) ^ 2 =
      (∫ x in openSquare z s, (f x - a) ^ 2) + s ^ 2 * (a - m) ^ 2 := by
    have e1 : (fun x => (f x - m) ^ 2) =
        fun x => (f x - a) ^ 2 + (2 * (a - m) * (f x - a) + (a - m) ^ 2) := by
      funext x; ring
    have i1 : IntegrableOn (fun x => 2 * (a - m) * (f x - a)) (openSquare z s) :=
      (hi.sub (integrable_const a)).const_mul _
    have i2 : IntegrableOn (fun x => 2 * (a - m) * (f x - a) + (a - m) ^ 2) (openSquare z s) :=
      i1.add (integrable_const _)
    rw [e1, integral_add hsq' i2, integral_add i1 (integrable_const _), integral_const_mul,
      integral_sub hi (integrable_const a), setIntegral_const, setIntegral_const, hvol, hmean,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

private theorem geom_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, ρ ^ j ≤ (1 - ρ)⁻¹ :=
  ((summable_geometric_of_lt_one hρ hρ1).sum_le_tsum _ fun _ _ => pow_nonneg hρ _).trans_eq
    (tsum_geometric_of_lt_one hρ hρ1)

/-- The square of a sum, with geometric weights. -/
private theorem sq_sum_le_geometric {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (J : ℕ) (d : ℕ → ℝ) :
    (∑ j ∈ Finset.range J, d j) ^ 2 ≤
      (1 - ρ)⁻¹ * ∑ j ∈ Finset.range J, (ρ ^ j)⁻¹ * d j ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range J) (r := d)
    (f := fun j => ρ ^ j) (g := fun j => (ρ ^ j)⁻¹ * d j ^ 2) (fun j _ => by positivity)
    (fun j _ => by positivity) (fun j _ => by field_simp; exact le_rfl)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => by positivity))
  exact geom_le hρ.le hρ1 J

/-! ## The mesh squares inside a mesh square -/

/-- A square of `𝒟_j(S₀)` is a mesh square inside `S₀`. -/
private theorem cell_is_mesh {l₀ : ℝ} (hl₀ : 0 < l₀) (k₀ : Fin 2 → ℤ) (j : ℕ)
    (k : Fin 2 → Fin (3 ^ j)) :
    ∃ k' : Fin 2 → ℤ, meshSquare (l₀ / 3 ^ j) k' ⊆ meshSquare l₀ k₀ ∧
      cell (meshCentre l₀ k₀) l₀ j k = openSquare (meshCentre (l₀ / 3 ^ j) k') (l₀ / 3 ^ j) := by
  refine ⟨fun i => 3 ^ j * k₀ i + (k i : ℕ), ?_⟩
  have e : meshCentre (l₀ / 3 ^ j) (fun i => 3 ^ j * k₀ i + (k i : ℕ)) =
      subCentre (meshCentre l₀ k₀) l₀ (3 ^ j) k := by
    refine PiLp.ext fun i => ?_
    rw [subCentre_apply]
    simp only [meshCentre]
    push_cast
    field_simp
    ring
  refine ⟨?_, by rw [cell, e]⟩
  rw [meshSquare, meshSquare, e]
  exact closed_cell_subset hl₀ k

/-! ## The terms of the decomposition -/

section Terms

variable {lam ν l₀ : ℝ} {z : Plane} {w e : Plane → ℝ} {p : Plane → Plane} {M : ℝ}

private theorem integrableOn_bdd_mul {S : Set Plane} (hS : MeasurableSet S) (he : Measurable e)
    (he0 : ∀ x, 0 ≤ e x) (heM : ∀ x ∈ S, e x ≤ M) {g : Plane → ℝ} (hg : IntegrableOn g S) :
    IntegrableOn (fun x => e x * g x) S := by
  refine Integrable.bdd_mul (c := M) hg he.aestronglyMeasurable
    ((ae_restrict_mem hS).mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (he0 x)]
  exact heM x hx

private theorem integrableOn_energy (hw : IsH1 (openSquare z l₀) w p) :
    IntegrableOn (fun x => lam * w x ^ 2 + ν * ‖p x‖ ^ 2) (openSquare z l₀) :=
  Integrable.add (hw.memLp.integrable_sq.const_mul lam)
    (((memLp_two_iff_integrable_sq_norm hw.gradMemLp.aestronglyMeasurable).1
      hw.gradMemLp).const_mul ν)

/-- The energy of `S₀` is the sum of the energies of the squares of one generation. -/
private theorem sum_energy (hl₀ : 0 < l₀) (hw : IsH1 (openSquare z l₀) w p) (j : ℕ) :
    ∑ k, exitEnergy lam ν w p (cell z l₀ j k) = exitEnergy lam ν w p (openSquare z l₀) :=
  (integral_cells hl₀ j (integrableOn_energy hw)).symm

end Terms

end PlanarASD.Rings

namespace PlanarASD

open PlanarASD.Rings InverseAsm

/-- **Lemma 13.3**. -/
theorem CostTrace.proof : CostTrace.Stmt := by
  intro σ β γ hσ hσβ hβγ
  obtain ⟨CP, hCP, hP⟩ := Poincare.proof
  set ρ : ℝ := (3 : ℝ) ^ (-((β - σ) / 2)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1ρ : 0 < (1 - ρ)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨3 * (9 + 9 * ((1 - ρ)⁻¹) ^ 2 + CP), by positivity, ?_⟩
  intro r l₀ ν H K lam hr hl hrl hl1 hν hH hK hlam hlam1 k₀ w e p hw he he0 heM hyp
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hl
  have hr0 : 0 < r := by rw [ha]; positivity
  have hl0 : 0 < l₀ := by rw [hb]; positivity
  have hab : a ≤ b := by
    rw [ha, hb] at hrl
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hrl
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℤ) = b - a := ⟨(b - a).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hrJ : l₀ / 3 ^ J = r := by
    rw [ha, hb, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), hJ, sub_sub_cancel]
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := by linarith
  have hν0 : 0 < ν := lt_of_lt_of_le (Real.rpow_pos_of_pos hr0 _) hν
  have hlam0 : 0 < lam := by
    have h1 : 0 < H * l₀ ^ (2 - σ) := mul_pos hH0 (Real.rpow_pos_of_pos hl0 _)
    have h2 : 0 < lam * (H * l₀ ^ (2 - σ)) := by rw [← mul_assoc]; linarith
    exact (mul_pos_iff_of_pos_right h1).1 h2
  set z := meshCentre l₀ k₀ with hz
  set S := openSquare z l₀ with hS
  set W := exitEnergy lam ν w p S with hW
  have hSm : MeasurableSet S := measurableSet_openSquare _ _
  have := isFiniteMeasure_square z hl0
  have hW0 : 0 ≤ W := integral_nonneg fun x =>
    add_nonneg (mul_nonneg hlam0.le (sq_nonneg _)) (mul_nonneg hν0.le (sq_nonneg _))
  have hEn0 : ∀ A : Set Plane, 0 ≤ exitEnergy lam ν w p A := fun A => integral_nonneg fun x =>
    add_nonneg (mul_nonneg hlam0.le (sq_nonneg _)) (mul_nonneg hν0.le (sq_nonneg _))
  set X := l₀ ^ (β - σ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hl0 _
  -- the hypothesis on the squares of the generation `j ≤ J`
  have hcell : ∀ j, j ≤ J → ∀ k : Fin 2 → Fin (3 ^ j),
      ∫ x in cell z l₀ j k, e x ≤ K * H⁻¹ * (l₀ / 3 ^ j) ^ β ∧
      ∫ x in cell z l₀ j k, (w x - ⨍ y in cell z l₀ j k, w y) ^ 2 ≤
        K * H * (l₀ / 3 ^ j) ^ (2 - σ) * exitEnergy lam ν w p (cell z l₀ j k) := by
    intro j hj k
    obtain ⟨k', hsub, hk'⟩ := cell_is_mesh hl0 k₀ j k
    rw [← hz] at hk'
    have ht : IsTriadic (l₀ / 3 ^ j) :=
      ⟨b - j, by rw [hb, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]⟩
    have h1 : r ≤ l₀ / 3 ^ j := by
      rw [← hrJ]
      exact div_le_div_of_nonneg_left hl0.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hj)
    have h2 : l₀ / 3 ^ j ≤ l₀ := div_le_self hl0.le (one_le_pow₀ (by norm_num))
    rw [hk']
    exact hyp _ k' ht h1 h2 hsub
  -- the functions of the decomposition
  set Pw : ℕ → Plane → ℝ := fun j => cellMean z l₀ j w with hPw
  set D : Plane → ℝ := fun x => ∑ j ∈ Finset.range J, (Pw (j + 1) x - Pw j x) with hD
  have hdec : ∀ x, w x = Pw 0 x + D x + (w x - Pw J x) := by
    intro x
    simp only [hD]
    rw [Finset.sum_range_sub (fun j => Pw j x)]
    ring
  have hmeans : ∀ j : ℕ, ∀ G : ℝ → ℝ, IntegrableOn (fun x => G (Pw j x)) S := fun j G =>
    integrableOn_comp_cellMean hl0 j w G
  have hmemP : ∀ j, MemLp (Pw j) 2 (volume.restrict S) := by
    intro j
    have hm : AEStronglyMeasurable (Pw j) (volume.restrict S) := by
      have h : Measurable (Pw j) := by
        have : Pw j = fun x => ∑ k, (cell z l₀ j k).indicator
            (fun _ => ⨍ y in cell z l₀ j k, w y) x := rfl
        rw [this]
        exact Finset.measurable_sum _ fun k _ => measurable_const.indicator (measurableSet_cell k)
      exact h.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hm).2 (hmeans j fun t => t ^ 2)
  have hie : ∀ g : Plane → ℝ, MemLp g 2 (volume.restrict S) →
      IntegrableOn (fun x => e x * g x ^ 2) S := fun g hg =>
    integrableOn_bdd_mul hSm he he0 heM hg.integrable_sq
  have hmemD : MemLp D 2 (volume.restrict S) := by
    have h := memLp_finsetSum' (Finset.range J) (μ := volume.restrict S) (p := 2)
      (f := fun j x => Pw (j + 1) x - Pw j x) fun j _ => (hmemP (j + 1)).sub (hmemP j)
    refine h.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_apply, hD]
  have hmemR : MemLp (fun x => w x - Pw J x) 2 (volume.restrict S) := hw.memLp.sub (hmemP J)
  have hsplit : ∫ x in S, e x * w x ^ 2 ≤ 3 * ((∫ x in S, e x * Pw 0 x ^ 2) +
      (∫ x in S, e x * D x ^ 2) + ∫ x in S, e x * (w x - Pw J x) ^ 2) := by
    have i0 := hie _ (hmemP 0)
    have i1 := hie _ hmemD
    have i2 := hie _ hmemR
    have i01 : IntegrableOn (fun x => e x * Pw 0 x ^ 2 + e x * D x ^ 2) S := i0.add i1
    rw [← integral_add i0 i1, ← integral_add i01 i2, ← integral_const_mul]
    refine integral_mono (hie _ hw.memLp) ((i01.add i2).const_mul 3) fun x => ?_
    have h : w x ^ 2 ≤ 3 * (Pw 0 x ^ 2 + D x ^ 2 + (w x - Pw J x) ^ 2) := by
      conv_lhs => rw [hdec x]
      nlinarith [sq_nonneg (Pw 0 x - D x), sq_nonneg (D x - (w x - Pw J x)),
        sq_nonneg (Pw 0 x - (w x - Pw J x))]
    have := mul_le_mul_of_nonneg_left h (he0 x)
    linear_combination this
  -- the mean
  have hmean : ∫ x in S, e x * Pw 0 x ^ 2 ≤ 9 * K * X * W := by
    set m := ⨍ y in S, w y with hm
    have hP0 : ∀ᵐ x ∂(volume.restrict S), e x * Pw 0 x ^ 2 = m ^ 2 * e x := by
      refine (ae_restrict_mem hSm).mono fun x hx => ?_
      have hx' : x ∈ cell z l₀ 0 (fun _ => 0) := by rwa [cell_zero]
      simp only [hPw]
      rw [cellMean_of_mem hl0 w hx', cell_zero, ← hS, ← hm, mul_comm]
    rw [integral_congr_ae hP0, integral_const_mul]
    have he1 : ∫ x in S, e x ≤ K * H⁻¹ * l₀ ^ β := by
      have h := (hcell 0 (Nat.zero_le _) fun _ => 0).1
      rwa [cell_zero, pow_zero, div_one] at h
    have hm2 : l₀ ^ 2 * m ^ 2 ≤ ∫ x in S, w x ^ 2 := by
      have h := sq_mean_sub_le z hl0 hw.memLp 0
      simpa only [sub_zero] using h
    have hlw : lam * ∫ x in S, w x ^ 2 ≤ W := by
      rw [← integral_const_mul]
      exact integral_mono (hw.memLp.integrable_sq.const_mul lam) (integrableOn_energy hw)
        fun x => le_add_of_nonneg_right (mul_nonneg hν0.le (sq_nonneg _))
    have hm3 : m ^ 2 ≤ W / (lam * l₀ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc m ^ 2 * (lam * l₀ ^ 2) = lam * (l₀ ^ 2 * m ^ 2) := by ring
        _ ≤ lam * ∫ x in S, w x ^ 2 := mul_le_mul_of_nonneg_left hm2 hlam0.le
        _ ≤ W := hlw
    refine (mul_le_mul hm3 he1 (integral_nonneg fun x => he0 x) (by positivity)).trans ?_
    set Y := l₀ ^ (2 - σ) with hY
    have hY0 : 0 < Y := Real.rpow_pos_of_pos hl0 _
    have hpow : l₀ ^ β * Y = X * l₀ ^ 2 := by
      rw [hY, hX, ← Real.rpow_natCast l₀ 2, ← Real.rpow_add hl0, ← Real.rpow_add hl0]
      congr 1
      push_cast
      ring
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have key : W * (K * H⁻¹ * l₀ ^ β) * (H * Y) = W * K * X * l₀ ^ 2 := by
      calc W * (K * H⁻¹ * l₀ ^ β) * (H * Y) = W * K * (H⁻¹ * H) * (l₀ ^ β * Y) := by ring
        _ = W * K * X * l₀ ^ 2 := by rw [inv_mul_cancel₀ hH0.ne', hpow]; ring
    have h9 : W * K * X * l₀ ^ 2 ≤ W * K * X * l₀ ^ 2 * (9 * (lam * H * Y)) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    refine le_of_mul_le_mul_right ?_ (mul_pos hH0 hY0)
    rw [key]
    exact h9.trans_eq (by ring)
  -- the differences
  have hdiff : ∀ j < J, ∫ x in S, e x * (Pw (j + 1) x - Pw j x) ^ 2 ≤
      9 * K ^ 2 * X * (ρ ^ j) ^ 2 * W := by
    intro j hj
    set l := l₀ / 3 ^ j with hldef
    have hl' : 0 < l := by positivity
    have hi : IntegrableOn (fun x => e x * (Pw (j + 1) x - Pw j x) ^ 2) S :=
      hie _ ((hmemP (j + 1)).sub (hmemP j))
    have hbound : ∀ k : Fin 2 → Fin (3 ^ j),
        ∫ x in cell z l₀ j k, e x * (Pw (j + 1) x - Pw j x) ^ 2 ≤
          9 * K ^ 2 * l ^ (β - σ) * exitEnergy lam ν w p (cell z l₀ j k) := by
      intro k
      set c := subCentre z l₀ (3 ^ j) k with hc
      have hck : cell z l₀ j k = openSquare c l := rfl
      set m := ⨍ y in cell z l₀ j k, w y with hm
      have hsub : cell z l₀ j k ⊆ S := cell_subset hl0 k
      have hwk : MemLp w 2 (volume.restrict (cell z l₀ j k)) :=
        hw.memLp.mono_measure (Measure.restrict_mono hsub le_rfl)
      have : IsFiniteMeasure (volume.restrict (cell z l₀ j k)) := isFiniteMeasure_square c hl'
      have hsqk : IntegrableOn (fun x => (w x - m) ^ 2) (openSquare c l) :=
        (hwk.sub (memLp_const m)).integrable_sq
      have hchild : ∀ k' : Fin 2 → Fin (3 ^ 1),
          ∫ x in cell c l 1 k', e x * (Pw (j + 1) x - Pw j x) ^ 2 ≤
            (K * H⁻¹ * l ^ β) * ((9 / l ^ 2) * ∫ x in cell c l 1 k', (w x - m) ^ 2) := by
        intro k'
        obtain ⟨n, hn⟩ := cell_cell z l₀ j 1 k k'
        rw [← hc, ← hldef] at hn
        have hsub' : cell c l 1 k' ⊆ cell z l₀ j k := by
          rw [hck]; exact cell_subset hl' k'
        set a' := ⨍ y in cell c l 1 k', w y with ha'
        have hval : ∀ x ∈ cell c l 1 k',
            e x * (Pw (j + 1) x - Pw j x) ^ 2 = (a' - m) ^ 2 * e x := by
          intro x hx
          have h1 : Pw (j + 1) x = a' := by
            rw [ha', hn]
            exact cellMean_of_mem hl0 w (hn ▸ hx)
          have h2 : Pw j x = m := cellMean_of_mem hl0 w (hsub' hx)
          rw [h1, h2, mul_comm]
        rw [setIntegral_congr_fun (measurableSet_cell k') hval, integral_const_mul]
        have he1 : ∫ x in cell c l 1 k', e x ≤ K * H⁻¹ * l ^ β := by
          rw [hn]
          refine (hcell (j + 1) hj n).1.trans ?_
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
            (mul_nonneg hK0.le (inv_nonneg.mpr hH0.le))
          exact div_le_div_of_nonneg_left hl0.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
        have hj1 : (a' - m) ^ 2 ≤ (9 / l ^ 2) * ∫ x in cell c l 1 k', (w x - m) ^ 2 := by
          have h := sq_mean_sub_le (subCentre c l (3 ^ 1) k') (side_pos hl' 1)
            (hwk.mono_measure (Measure.restrict_mono hsub' le_rfl)) m
          change (l / 3 ^ 1) ^ 2 * (a' - m) ^ 2 ≤ ∫ x in cell c l 1 k', (w x - m) ^ 2 at h
          have e1 : (a' - m) ^ 2 = (9 / l ^ 2) * ((l / 3 ^ 1) ^ 2 * (a' - m) ^ 2) := by
            field_simp
            ring
          rw [e1]
          exact mul_le_mul_of_nonneg_left h (by positivity)
        rw [mul_comm]
        exact mul_le_mul he1 hj1 (sq_nonneg _) (by positivity)
      have hik : IntegrableOn (fun x => e x * (Pw (j + 1) x - Pw j x) ^ 2) (openSquare c l) :=
        hi.mono_set (hck ▸ hsub)
      rw [show (∫ x in cell z l₀ j k, e x * (Pw (j + 1) x - Pw j x) ^ 2) =
          ∫ x in openSquare c l, e x * (Pw (j + 1) x - Pw j x) ^ 2 from rfl,
        integral_cells hl' 1 hik]
      refine (Finset.sum_le_sum fun k' _ => hchild k').trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← integral_cells hl' 1 hsqk]
      have hpoin := (hcell j hj.le k).2
      rw [← hm, ← hldef] at hpoin
      rw [hck] at hpoin ⊢
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoin (by positivity))
        (mul_nonneg (mul_nonneg hK0.le (inv_nonneg.mpr hH0.le))
          (Real.rpow_nonneg hl'.le _))).trans_eq ?_
      have hpow : l ^ β * l ^ (2 - σ) = l ^ (β - σ) * l ^ 2 := by
        rw [← Real.rpow_natCast l 2, ← Real.rpow_add hl', ← Real.rpow_add hl']
        congr 1
        push_cast
        ring
      set E := exitEnergy lam ν w p (openSquare c l)
      calc K * H⁻¹ * l ^ β * (9 / l ^ 2 * (K * H * l ^ (2 - σ) * E))
          = 9 * K ^ 2 * (H⁻¹ * H) * (l ^ β * l ^ (2 - σ)) / l ^ 2 * E := by ring
        _ = 9 * K ^ 2 * l ^ (β - σ) * E := by
            rw [inv_mul_cancel₀ hH0.ne', hpow]; field_simp
    have hlX : l ^ (β - σ) = X * (ρ ^ j) ^ 2 := by
      have e3 : (3 : ℝ) ^ (-(j : ℝ)) = (3 ^ j)⁻¹ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have e4 : (ρ ^ j) ^ 2 = ((3 : ℝ) ^ (-(j : ℝ))) ^ (β - σ) := by
        have h3 : (0 : ℝ) ≤ 3 := by norm_num
        rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h3,
          ← Real.rpow_mul h3, ← Real.rpow_mul h3]
        congr 1
        push_cast
        ring
      rw [e4, e3, hX, ← Real.mul_rpow hl0.le (by positivity), ← div_eq_mul_inv]
    rw [integral_cells hl0 j hi]
    refine (Finset.sum_le_sum fun k _ => hbound k).trans_eq ?_
    rw [← Finset.mul_sum, sum_energy hl0 hw j, hlX, ← hS, ← hW]
    ring
  have hDle : ∫ x in S, e x * D x ^ 2 ≤ 9 * K ^ 2 * ((1 - ρ)⁻¹) ^ 2 * X * W := by
    have hij : ∀ j, IntegrableOn (fun x => e x * (Pw (j + 1) x - Pw j x) ^ 2) S := fun j =>
      hie _ ((hmemP (j + 1)).sub (hmemP j))
    have hsum : IntegrableOn (fun x => (1 - ρ)⁻¹ * ∑ j ∈ Finset.range J,
        (ρ ^ j)⁻¹ * (e x * (Pw (j + 1) x - Pw j x) ^ 2)) S :=
      (integrable_finsetSum _ fun j _ => (hij j).const_mul _).const_mul _
    have h1 : ∫ x in S, e x * D x ^ 2 ≤ (1 - ρ)⁻¹ * ∑ j ∈ Finset.range J,
        (ρ ^ j)⁻¹ * ∫ x in S, e x * (Pw (j + 1) x - Pw j x) ^ 2 := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => (hij j).const_mul _, ← integral_const_mul]
      refine integral_mono (hie _ hmemD) hsum fun x => ?_
      have h := mul_le_mul_of_nonneg_left
        (sq_sum_le_geometric hρ hρ1 J fun j => Pw (j + 1) x - Pw j x) (he0 x)
      refine h.trans_eq ?_
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j ∈ Finset.range J, (ρ ^ j)⁻¹ * ∫ x in S, e x * (Pw (j + 1) x - Pw j x) ^ 2 ≤
        9 * K ^ 2 * X * W * (1 - ρ)⁻¹ := by
      have hgeo : ∑ j ∈ Finset.range J, ρ ^ j ≤ (1 - ρ)⁻¹ := geom_le hρ.le hρ1 J
      refine le_trans (Finset.sum_le_sum (g := fun j => 9 * K ^ 2 * X * W * ρ ^ j)
        fun j hj => ?_) ?_
      · have h := mul_le_mul_of_nonneg_left (hdiff j (Finset.mem_range.1 hj))
          (inv_nonneg.mpr (pow_nonneg hρ.le j))
        refine h.trans_eq ?_
        have : ρ ^ j ≠ 0 := pow_ne_zero _ hρ.ne'
        field_simp
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hgeo (by positivity)
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 h1ρ.le).trans_eq ?_)
    ring
  -- the remainder
  have hrem : ∫ x in S, e x * (w x - Pw J x) ^ 2 ≤ CP * K * X * W := by
    have hi := hie _ hmemR
    have hbound : ∀ k : Fin 2 → Fin (3 ^ J),
        ∫ x in cell z l₀ J k, e x * (w x - Pw J x) ^ 2 ≤
          K * r ^ (3 * γ - 2) * (CP * r ^ 2 * ∫ x in cell z l₀ J k, ‖p x‖ ^ 2) := by
      intro k
      set c := subCentre z l₀ (3 ^ J) k with hc
      have hck : cell z l₀ J k = openSquare c r := by rw [cell, ← hc, hrJ]
      set m := ⨍ y in cell z l₀ J k, w y with hm
      have hsub : cell z l₀ J k ⊆ S := cell_subset hl0 k
      have hwk : IsH1 (cell z l₀ J k) w p :=
        H1Restrict.proof S _ (isOpen_openSquare _ _) hsub w p hw
      have : IsFiniteMeasure (volume.restrict (cell z l₀ J k)) := by
        rw [hck]; exact isFiniteMeasure_square c hr0
      have hsqk : IntegrableOn (fun x => (w x - m) ^ 2) (cell z l₀ J k) :=
        (hwk.memLp.sub (memLp_const m)).integrable_sq
      have h1 : ∫ x in cell z l₀ J k, e x * (w x - Pw J x) ^ 2 ≤
          ∫ x in cell z l₀ J k, K * r ^ (3 * γ - 2) * (w x - m) ^ 2 := by
        refine setIntegral_mono_on (hi.mono_set hsub) (hsqk.const_mul _) (measurableSet_cell k)
          fun x hx => ?_
        have h2 : Pw J x = m := cellMean_of_mem hl0 w hx
        rw [h2]
        exact mul_le_mul_of_nonneg_right (heM x (hsub hx)) (sq_nonneg _)
      refine h1.trans ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := (hP c r hr0 w p).2 (hck ▸ hwk)
      rw [← hck, ← hm] at h
      exact h
    have hgrad : IntegrableOn (fun x => ‖p x‖ ^ 2) S :=
      (memLp_two_iff_integrable_sq_norm hw.gradMemLp.aestronglyMeasurable).1 hw.gradMemLp
    have h1 : ∫ x in S, e x * (w x - Pw J x) ^ 2 ≤
        K * r ^ (3 * γ - 2) * (CP * r ^ 2 * ∫ x in S, ‖p x‖ ^ 2) := by
      rw [integral_cells hl0 J hi, integral_cells hl0 J hgrad]
      refine (Finset.sum_le_sum fun k _ => hbound k).trans_eq ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hνW : ν * ∫ x in S, ‖p x‖ ^ 2 ≤ W := by
      rw [← integral_const_mul]
      exact integral_mono (hgrad.const_mul ν) (integrableOn_energy hw)
        fun x => le_add_of_nonneg_left (mul_nonneg hlam0.le (sq_nonneg _))
    set G := ∫ x in S, ‖p x‖ ^ 2 with hG
    have hG0 : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
    have hγG : r ^ γ * G ≤ W := (mul_le_mul_of_nonneg_right hν hG0).trans hνW
    have hpow : r ^ (3 * γ - 2) * r ^ 2 = r ^ (2 * γ) * r ^ γ := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1
      push_cast
      ring
    have h2γ : r ^ (2 * γ) ≤ X := by
      refine (Real.rpow_le_rpow hr0.le hrl (by linarith)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_ge hl0 hl1 (by linarith)
    calc ∫ x in S, e x * (w x - Pw J x) ^ 2
        ≤ K * r ^ (3 * γ - 2) * (CP * r ^ 2 * G) := h1
      _ = CP * K * (r ^ (3 * γ - 2) * r ^ 2) * G := by ring
      _ = CP * K * r ^ (2 * γ) * (r ^ γ * G) := by rw [hpow]; ring
      _ ≤ CP * K * X * W := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h2γ (by positivity)) hγG
            (mul_nonneg (Real.rpow_nonneg hr0.le _) hG0) (by positivity)
  refine hsplit.trans ?_
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hXW : 0 ≤ X * W := mul_nonneg hX0.le hW0
  have h9 : 9 * K * X * W ≤ 9 * K ^ 2 * X * W := by gcongr
  have hC : CP * K * X * W ≤ CP * K ^ 2 * X * W := by gcongr
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hmean.trans h9) hDle)
    (hrem.trans hC)) (by norm_num)).trans_eq ?_
  ring

end PlanarASD
