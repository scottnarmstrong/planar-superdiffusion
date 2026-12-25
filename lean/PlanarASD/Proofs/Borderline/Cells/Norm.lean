module

public import PlanarASD.Defs.CellsRing
public import Mathlib.MeasureTheory.Function.L2Space
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Inverse.AssemblySobolev

/-! # The norm of `L²(B)`, the means on the squares of `𝒟_i(B)` and the seminorm `[w]_B`

Tools for Lemmas 11.2 and 11.3 (§11.2): the projections `Π_i`, best approximation, and the bound
`‖Π_i p‖ ≤ 3^{iσ} [p]` of (11.5). -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.BCells

open InverseAsm

/-- The norm of `L²(B)` for the square `B` with centre `z` and side `s`. -/
@[expose] noncomputable def sqN {E : Type*} [NormedAddCommGroup E] (z : Plane) (s : ℝ)
    (f : Plane → E) : ℝ := √(∫ x in openSquare z s, ‖f x‖ ^ 2)

section Norm

variable {E : Type*} [NormedAddCommGroup E] {z : Plane} {s : ℝ} {f g : Plane → E}

theorem sqN_nonneg (z : Plane) (s : ℝ) (f : Plane → E) : 0 ≤ sqN z s f := Real.sqrt_nonneg _

theorem sq_sqN (z : Plane) (s : ℝ) (f : Plane → E) :
    sqN z s f ^ 2 = ∫ x in openSquare z s, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => by positivity)

theorem integrable_norm_sq (hf : MemLp f 2 (volume.restrict (openSquare z s))) :
    IntegrableOn (fun x => ‖f x‖ ^ 2) (openSquare z s) :=
  hf.integrable_norm_pow (p := 2) (by norm_num)

theorem sqN_eq (hf : MemLp f 2 (volume.restrict (openSquare z s))) :
    sqN z s f = (eLpNorm f 2 (volume.restrict (openSquare z s))).toReal := by
  rw [sqN, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  norm_num

theorem sqN_add_le (hf : MemLp f 2 (volume.restrict (openSquare z s)))
    (hg : MemLp g 2 (volume.restrict (openSquare z s))) :
    sqN z s (fun x => f x + g x) ≤ sqN z s f + sqN z s g := by
  rw [sqN_eq hf, sqN_eq hg, show sqN z s (fun x => f x + g x) = _ from
    sqN_eq (hf.add hg), ← ENNReal.toReal_add hf.ne hg.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.ne, hg.ne⟩)
    (eLpNorm_add_le (by norm_num))

theorem sqN_neg (f : Plane → E) : sqN z s (fun x => -f x) = sqN z s f := by simp [sqN]

theorem sqN_sub_le (hf : MemLp f 2 (volume.restrict (openSquare z s)))
    (hg : MemLp g 2 (volume.restrict (openSquare z s))) :
    sqN z s (fun x => f x - g x) ≤ sqN z s f + sqN z s g := by
  have := sqN_add_le hf hg.neg
  simp only [Pi.neg_apply, ← sub_eq_add_neg] at this
  rwa [show sqN z s (-g) = sqN z s g from sqN_neg g] at this

/-- A pointwise bound by a multiple gives the bound of the norms. -/
theorem sqN_le_mul {F : Type*} [NormedAddCommGroup F] {h : Plane → F} {c : ℝ} (hc : 0 ≤ c)
    (hh : MemLp h 2 (volume.restrict (openSquare z s)))
    (hfg : ∀ᵐ x ∂volume.restrict (openSquare z s), ‖f x‖ ≤ c * ‖h x‖) :
    sqN z s f ≤ c * sqN z s h := by
  have h0 : c * sqN z s h = √(∫ x in openSquare z s, c ^ 2 * ‖h x‖ ^ 2) := by
    rw [integral_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq hc]; rfl
  rw [h0]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    ((integrable_norm_sq hh).const_mul _) ?_)
  filter_upwards [hfg] with x hx
  calc ‖f x‖ ^ 2 ≤ (c * ‖h x‖) ^ 2 := by gcongr
    _ = _ := by ring

theorem sqN_congr {F : Type*} [NormedAddCommGroup F] {h : Plane → F}
    (hfg : ∀ᵐ x ∂volume.restrict (openSquare z s), ‖f x‖ = ‖h x‖) : sqN z s f = sqN z s h := by
  unfold sqN
  rw [integral_congr_ae]
  filter_upwards [hfg] with x hx
  rw [hx]

end Norm

section Means

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {z : Plane} {s : ℝ} {f g G : Plane → E} {i : ℕ}

theorem integrable_inner₂ {κ : Measure Plane} (hf : MemLp f 2 κ) (hg : MemLp g 2 κ) :
    Integrable (fun x => ⟪f x, g x⟫) κ := by
  refine Integrable.mono' (hf.norm.integrable_mul hg.norm)
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (.of_forall fun x => ?_)
  exact norm_inner_le_norm _ _

theorem abs_integral_inner_le_sqN (hf : MemLp f 2 (volume.restrict (openSquare z s)))
    (hg : MemLp g 2 (volume.restrict (openSquare z s))) :
    |∫ x in openSquare z s, ⟪f x, g x⟫| ≤ sqN z s f * sqN z s g :=
  abs_integral_inner_le hf hg

theorem memLp_cellMean (hs : 0 < s) (i : ℕ) (f : Plane → E) :
    MemLp (cellMean z s i f) 2 (volume.restrict (openSquare z s)) := by
  have := isFiniteMeasure_square z hs
  unfold cellMean
  exact memLp_finsetSum _ fun k _ => (memLp_const _).indicator (measurableSet_cell k)

/-- `G` is constant on every square of `𝒟_i(B)`. -/
@[expose] def IsCellConst (z : Plane) (s : ℝ) (i : ℕ) (G : Plane → E) : Prop :=
  ∀ k, ∃ c, ∀ x ∈ cell z s i k, G x = c

omit [InnerProductSpace ℝ E] in
theorem ae_mem_cell (hs : 0 < s) (i : ℕ) :
    ∀ᵐ x ∂volume.restrict (openSquare z s), ∃ k, x ∈ cell z s i k := by
  rw [restrict_square_eq hs i]
  filter_upwards [ae_restrict_mem (MeasurableSet.iUnion fun k => measurableSet_cell k)] with x hx
  exact mem_iUnion.1 hx

theorem isCellConst_cellMean (hs : 0 < s) (i : ℕ) (f : Plane → E) :
    IsCellConst z s i (cellMean z s i f) :=
  fun _ => ⟨_, fun _ hx => cellMean_of_mem hs f hx⟩

/-- A square of `𝒟_{i+1}(B)` lies in a square of `𝒟_i(B)`. -/
theorem exists_cell_subset (hs : 0 < s) (i : ℕ) (k : Fin 2 → Fin (3 ^ (i + 1))) :
    ∃ k', cell z s (i + 1) k ⊆ cell z s i k' := by
  have hd : ∀ a, (k a : ℕ) / 3 < 3 ^ i := fun a =>
    Nat.div_lt_of_lt_mul ((k a).2.trans_eq (pow_succ' 3 i))
  refine ⟨fun a => ⟨(k a : ℕ) / 3, hd a⟩, fun x hx => mem_cell.2 fun a => ?_⟩
  have h := mem_cell.1 hx a
  have h1 : (3 * ((k a : ℕ) / 3) : ℕ) ≤ (k a : ℕ) := Nat.mul_div_le _ _
  have h2 : (k a : ℕ) + 1 ≤ 3 * ((k a : ℕ) / 3 + 1) := by omega
  have h1' : 3 * (((k a : ℕ) / 3 : ℕ) : ℝ) ≤ (k a : ℕ) := by exact_mod_cast h1
  have h2' : ((k a : ℕ) : ℝ) + 1 ≤ 3 * ((((k a : ℕ) / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast h2
  have e : s / 3 ^ i = s / 3 ^ (i + 1) * 3 := by rw [pow_succ]; field_simp
  have p := side_pos hs (i + 1)
  simp only
  rw [e]
  constructor
  · nlinarith [h.1]
  · nlinarith [h.2]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem IsCellConst.succ (hs : 0 < s) (h : IsCellConst z s i G) : IsCellConst z s (i + 1) G :=
  fun k => by
    obtain ⟨k', hk⟩ := exists_cell_subset (z := z) hs i k
    obtain ⟨c, hc⟩ := h k'
    exact ⟨c, fun x hx => hc x (hk hx)⟩

omit [InnerProductSpace ℝ E] in
theorem memLp_cell (hs : 0 < s) (hf : MemLp f 2 (volume.restrict (openSquare z s)))
    (k : Fin 2 → Fin (3 ^ i)) : MemLp f 2 (volume.restrict (cell z s i k)) :=
  hf.mono_measure (Measure.restrict_mono (cell_subset hs k) le_rfl)

private theorem integral_cell_mean (hs : 0 < s) (f : Plane → E) (k : Fin 2 → Fin (3 ^ i)) :
    ∫ x in cell z s i k, f x = (s / 3 ^ i) ^ 2 • ⨍ x in cell z s i k, f x := by
  have hp := side_pos hs i
  rw [cell, setAverage_square _ hp, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

variable [CompleteSpace E]

/-- Against a function that is constant on the squares, only the means count. -/
theorem integral_inner_cellMean (hs : 0 < s) (hG : IsCellConst z s i G)
    (hGm : MemLp G 2 (volume.restrict (openSquare z s)))
    (hf : MemLp f 2 (volume.restrict (openSquare z s))) :
    ∫ x in openSquare z s, ⟪G x, cellMean z s i f x⟫ = ∫ x in openSquare z s, ⟪G x, f x⟫ := by
  rw [integral_cells hs i (integrable_inner₂ hGm (memLp_cellMean hs i f)),
    integral_cells hs i (integrable_inner₂ hGm hf)]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨c, hc⟩ := hG k
  have hfin : IsFiniteMeasure (volume.restrict (cell z s i k)) :=
    isFiniteMeasure_square _ (side_pos hs i)
  have e1 : ∫ x in cell z s i k, ⟪G x, cellMean z s i f x⟫ =
      ∫ x in cell z s i k, ⟪c, ⨍ y in cell z s i k, f y⟫ :=
    setIntegral_congr_fun (measurableSet_cell k) fun x hx => by
      simp only [hc x hx, cellMean_of_mem hs f hx]
  have e2 : ∫ x in cell z s i k, ⟪G x, f x⟫ = ∫ x in cell z s i k, ⟪c, f x⟫ :=
    setIntegral_congr_fun (measurableSet_cell k) fun x hx => by simp only [hc x hx]
  rw [e1, e2, integral_inner ((memLp_cell hs hf k).integrable (by norm_num)), setIntegral_const,
    integral_cell_mean hs f k, inner_smul_right, measureReal_def, cell,
    volume_openSquare _ (side_pos hs i), ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- `Π_i f` is the best approximation of `f` by functions that are constant on the squares. -/
theorem sqN_sub_cellMean_le (hs : 0 < s) (hG : IsCellConst z s i G)
    (hGm : MemLp G 2 (volume.restrict (openSquare z s)))
    (hf : MemLp f 2 (volume.restrict (openSquare z s))) :
    sqN z s (fun x => f x - cellMean z s i f x) ≤ sqN z s (fun x => f x - G x) := by
  set m := cellMean z s i f with hm
  have hmm : MemLp m 2 (volume.restrict (openSquare z s)) := memLp_cellMean hs i f
  have hc : IsCellConst z s i (fun x => m x - G x) := fun k => by
    obtain ⟨a, ha⟩ := isCellConst_cellMean (z := z) hs i f k
    obtain ⟨b, hb⟩ := hG k
    exact ⟨a - b, fun x hx => by simp only [hm, ha x hx, hb x hx]⟩
  have h1 := integral_inner_cellMean hs hc (hmm.sub hGm) hf
  have i1 := integrable_inner₂ (hmm.sub hGm) hmm
  have i2 := integrable_inner₂ (hmm.sub hGm) hf
  have h2 : ∫ x in openSquare z s, ⟪m x - G x, f x - m x⟫ = 0 := by
    simp only [inner_sub_right]
    refine (integral_sub i2 i1).trans ?_
    exact sub_eq_zero.2 h1.symm
  refine Real.sqrt_le_sqrt ?_
  have i3 := integrable_inner₂ (hmm.sub hGm) (hf.sub hmm)
  have e : ∀ x, ‖f x - G x‖ ^ 2 =
      ‖f x - m x‖ ^ 2 + (2 * ⟪m x - G x, f x - m x⟫ + ‖m x - G x‖ ^ 2) := fun x => by
    have : f x - G x = (m x - G x) + (f x - m x) := by abel
    rw [this, norm_add_sq_real]; ring
  simp_rw [e]
  have i4 := integrable_norm_sq (hf.sub hmm)
  have i5 := integrable_norm_sq (hmm.sub hGm)
  have h3 : ∫ x in openSquare z s, (‖f x - m x‖ ^ 2 +
      (2 * ⟪m x - G x, f x - m x⟫ + ‖m x - G x‖ ^ 2)) = (∫ x in openSquare z s, ‖f x - m x‖ ^ 2) +
        (2 * (∫ x in openSquare z s, ⟪m x - G x, f x - m x⟫) +
          ∫ x in openSquare z s, ‖m x - G x‖ ^ 2) := by
    rw [← integral_const_mul]
    exact (integral_add i4 ((i3.const_mul 2).add i5)).trans
      (congrArg _ (integral_add (i3.const_mul 2) i5))
  rw [h3, h2]
  have : 0 ≤ ∫ x in openSquare z s, ‖m x - G x‖ ^ 2 := integral_nonneg fun _ => by positivity
  linarith

/-- The projection `Π_i` does not increase the norm. -/
theorem sqN_cellMean_le (hs : 0 < s) (i : ℕ) (hf : MemLp f 2 (volume.restrict (openSquare z s))) :
    sqN z s (cellMean z s i f) ≤ sqN z s f := by
  have hm := memLp_cellMean (z := z) hs i f
  have h1 := integral_inner_cellMean hs (isCellConst_cellMean hs i f) hm hf
  have h2 := abs_integral_inner_le_sqN hm hf
  rw [← h1] at h2
  simp only [real_inner_self_eq_norm_sq] at h2
  rw [← sq_sqN, abs_of_nonneg (sq_nonneg _), sq] at h2
  rcases (sqN_nonneg z s (cellMean z s i f)).eq_or_lt with h | h
  · rw [← h]; exact sqN_nonneg _ _ _
  · exact le_of_mul_le_mul_left h2 h

end Means

section Seminorm

variable {z : Plane} {s σ : ℝ} {p : Plane → Plane}

theorem cellNorm_bddAbove (hσ : 0 ≤ σ) (hs : 0 < s)
    (hp : MemLp p 2 (volume.restrict (openSquare z s))) :
    BddAbove (range fun i : ℕ => (3 : ℝ) ^ (-(σ * i)) * sqN z s (cellMean z s i p)) := by
  refine ⟨sqN z s p, ?_⟩
  rintro _ ⟨i, rfl⟩
  have h1 : (3 : ℝ) ^ (-(σ * i)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.2 (by positivity))
  exact (mul_le_of_le_one_left (sqN_nonneg _ _ _) h1).trans (sqN_cellMean_le hs i hp)

/-- `‖Π_i p‖ ≤ 3^{iσ} [p]`. -/
theorem sqN_cellMean_le_cellNorm (hσ : 0 ≤ σ) (hs : 0 < s)
    (hp : MemLp p 2 (volume.restrict (openSquare z s))) (i : ℕ) :
    sqN z s (cellMean z s i p) ≤ (3 : ℝ) ^ (σ * i) * cellNorm σ z s p := by
  have h : (3 : ℝ) ^ (-(σ * i)) * sqN z s (cellMean z s i p) ≤ cellNorm σ z s p :=
    le_ciSup (cellNorm_bddAbove hσ hs hp) i
  rw [Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity)] at h
  exact h

theorem cellNorm_le {b : ℝ} (h : ∀ i : ℕ, sqN z s (cellMean z s i p) ≤ (3 : ℝ) ^ (σ * i) * b) :
    cellNorm σ z s p ≤ b := by
  refine ciSup_le fun i => ?_
  change (3 : ℝ) ^ (-(σ * i)) * sqN z s (cellMean z s i p) ≤ b
  rw [Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity)]
  exact h i

theorem cellNorm_nonneg (σ : ℝ) (z : Plane) (s : ℝ) (p : Plane → Plane) : 0 ≤ cellNorm σ z s p :=
  Real.iSup_nonneg fun _ => by positivity

end Seminorm

end PlanarASD.BCells
