module

public import PlanarASD.Proofs.Exits.Decay.Curve
public import PlanarASD.Defs.Units
import PlanarASD.Proofs.Exits.Decay.Mesh
import PlanarASD.Proofs.Exits.Decay.Local
import PlanarASD.Proofs.Exits.Decay.Scale
import PlanarASD.Proofs.Inverse.AssemblyBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The difference of two averages at one time

Tool for Proposition 13.7: the bounds (13.28) and (13.31) for `w(s)`, before the
mean over `s ∈ I` is taken. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarASD.Decay

open SquareSemi

/-- A finite sum of integrals over an interval, bounded pointwise. -/
private theorem sum_integral_le {ι : Type*} [Fintype ι] {G : ι → ℝ → ℝ} {e : ℝ → ℝ} {a b c : ℝ}
    (hG : ∀ k, IntegrableOn (G k) (Ioc a b)) (he : IntegrableOn e (Ioc a b))
    (h : ∀ τ ∈ Ioc a b, ∑ k, G k τ ≤ c * e τ) :
    ∑ k, ∫ τ in Ioc a b, G k τ ≤ c * ∫ τ in Ioc a b, e τ := by
  rw [← integral_finsetSum _ fun k _ => hG k, ← integral_const_mul]
  exact setIntegral_mono_on (integrable_finsetSum _ fun k _ => hG k) (he.const_mul _)
    measurableSet_Ioc h

theorem integrableOn_sq_form {U : Set Plane} {ν M s : ℝ} {ψ : Plane → ℝ}
    (h : Setting U ν ψ M) (F : HU U) (hs : 0 ≤ s) (b : ℝ) (q : KU U) :
    IntegrableOn (fun τ => form ν h.stream (gradOrbit h F τ) q ^ 2) (Ioc s b) := by
  have := (formL ν h.stream q).comp_memLp' (memLp_grad h F hs b)
  exact (by simpa only [Function.comp_def, formL_apply] using this : MemLp (fun τ =>
    form ν h.stream (gradOrbit h F τ) q) 2 _).integrable_sq

/-- (13.30) summed over a finite family of test pairs. -/
theorem sum_sq_inner_dif_le {U : Set Plane} {ν M η s c : ℝ} {ψ : Plane → ℝ}
    (h : Setting U ν ψ M) (F : HU U) {ι : Type*} [Fintype ι] {y : ι → HU U × KU U}
    (hy : ∀ k, y k ∈ V U) (hη : 0 < η) (hs : 0 ≤ s)
    (hc : ∀ x ∈ V U, ∑ k, form ν h.stream x.2 (y k).2 ^ 2 ≤ c * ‖x.2‖ ^ 2) :
    ∑ k, ⟪(dif h F η s).1, (y k).1⟫ ^ 2 ≤
      2 * η * (c * ∫ τ in Ioc s (s + 2 * η), ‖gradOrbit h F τ‖ ^ 2) := by
  have h1 := sum_integral_le (c := c)
    (fun k => integrableOn_sq_form h F hs (s + 2 * η) (y k).2)
    (integrableOn_sq h F hs (s + 2 * η))
    fun τ hτ => hc (orbit h F τ, gradOrbit h F τ) (orbit_mem_V h F (hs.trans_lt hτ.1))
  refine (Finset.sum_le_sum fun k _ => sq_inner_dif_le h F (hy k) hη hs).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le hη.le)

variable {γ α ξ r l ν M η s : ℝ} {f : C(Plane, ℝ)}

/-- The bound of the norm of `w(s)` at one time `s`, proof of Proposition 13.7. -/
theorem sq_norm_dif_le (hr : IsTriadic r) (hr0 : 0 < r) (hr1 : r ≤ 1) (hξ : 0 ≤ ξ)
    (h : Setting (bigSquare r) ν (fun y => -f y) M) (F : HU (bigSquare r))
    (hrel : RelaxesAt γ α ξ r ν fun y => -f y) (htest : TestsAt γ α ξ r ν univ f)
    (hl : IsTriadic l) (hl0 : 0 < l) (hl1 : l ≤ 1) (hη : 0 < η) (hs : 0 ≤ s) :
    ‖(dif h F η s).1‖ ^ 2 ≤ (r ^ (-ξ)) ^ 3 *
      ((8 * η / relaxTime γ α r l + 3 * relaxTime γ α r l / η) *
          (ν * ∫ τ in Ioc s (s + 2 * η), ‖gradOrbit h F τ‖ ^ 2) +
        12 * relaxTime γ α r l ^ 2 / η ^ 2 * ‖F‖ ^ 2) := by
  obtain ⟨K, hK, hsum⟩ := exists_mesh hr hr1 hl hl1
  have hν := h.pos
  have hU : IsOpen (bigSquare r) := InverseAsm.isOpen_openSquare _ _
  have hUb : Bornology.IsBounded (bigSquare r) := InverseAsm.isBounded_openSquare _ _
  have hT : 0 < relaxTime γ α r l := relaxTime_pos hr0 hl0
  set T := relaxTime γ α r l
  set L := r ^ (-ξ) with hL
  have hL0 : 0 < L := Real.rpow_pos_of_pos hr0 _
  have hL1 : r ^ ξ = L⁻¹ := by rw [hL, Real.rpow_neg hr0.le, inv_inv]
  have ha1 : r ^ ξ ≤ 1 := Real.rpow_le_one hr0.le hr1 hξ
  set D := ν * ∫ τ in Ioc s (s + 2 * η), ‖gradOrbit h F τ‖ ^ 2 with hD
  set x := dif h F η s with hx
  have hxV : x ∈ V (bigSquare r) := dif_mem h F hη hs
  -- the pairs `(V, q)`
  choose W q hW hqm hqb hqs hdiv hW1 hWa hκ using fun k : K =>
    htest l k hl hl1 (mem_univ _) (hK k k.2).1
  set κ := L * (l ^ 2 / T) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hWU : ∀ k : K, IsTest (bigSquare r) (W k) := fun k => (hW k).mono (hK k k.2).2
  -- the means
  have hmeans : ∑ k : K, (∫ y in openSquare (meshCentre l k) l, x.1 y * W k y) ^ 2 ≤
      4 * η * κ * D := by
    have e1 : ∀ k : K, ∫ y in openSquare (meshCentre l k) l, x.1 y * W k y =
        ⟪x.1, testFun (hWU k)⟫ := fun k => by
      rw [inner_HU (ae_eq_refl _) (coeFn_testFun (hWU k))]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet (hK k k.2).2
        fun y hy => ?_).symm
      rw [(hW k).eq_zero_of_notMem hy.2, mul_zero]
    have hc : ∀ x ∈ V (bigSquare r), ∑ k : K, form ν h.stream x.2 (testGrad (hWU k)) ^ 2 ≤
        2 * κ * ν * ‖x.2‖ ^ 2 := by
      intro x hx
      have h1 : ∀ k : K, form ν h.stream x.2 (testGrad (hWU k)) ^ 2 ≤
          2 * κ * (ν * ∫ y in openSquare (meshCentre l k) l, ‖x.2 y‖ ^ 2) :=
        fun k => sq_form_test_le hν h.stream hU hUb (hK k k.2).2 (hW k) (hqm k) (hqb k)
          (hqs k) (hdiv k) (hκ k) hx
      refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, ← Finset.mul_sum, sq_norm_KU (ae_eq_refl _),
        hsum _ ((Lp.memLp _).integrable_norm_pow two_ne_zero),
        Finset.sum_coe_sort K fun k => ∫ y in openSquare (meshCentre l k) l, ‖x.2 y‖ ^ 2]
      ring
    simp only [e1]
    refine (sum_sq_inner_dif_le h F (y := fun k => (testFun (hWU k), testGrad (hWU k)))
      (fun k => test_mem_V (hWU k)) hη hs hc).trans (le_of_eq ?_)
    rw [hD]
    ring
  -- the fluctuations
  have hfl := sum_fluct_le h.stream hrel hl hl1 hK hsum hxV fun y hy => form_dif h F hy hη hs
  rw [← Finset.sum_coe_sort K] at hfl
  have h2 : ν * ‖x.2‖ ^ 2 ≤ η⁻¹ * D := by
    rw [hD, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sq_norm_dif_snd_le h F hη hs) hν.le
  have h3 : ‖difSrc h F η s‖ ^ 2 ≤ 4 * ‖F‖ ^ 2 / η ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_difSrc_le h F hη) 2).trans (le_of_eq ?_)
    rw [div_pow, mul_pow]
    norm_num
  have hfl' := hfl.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h2 hT.le) (mul_le_mul_of_nonneg_left h3 (sq_nonneg T))) hL0.le)
  -- the sum
  rw [sq_norm_HU (ae_eq_refl x.1), hsum _ (Lp.memLp x.1).integrable_sq, ← Finset.sum_coe_sort K]
  refine (Finset.sum_le_sum fun k _ => integral_sq_le_of_test hl0 (Real.rpow_pos_of_pos hr0 ξ) ha1
    (hW k).contDiff.continuous (hW1 k) (hWa k)
    ((Lp.memLp x.1).mono_measure (Measure.restrict_mono (hK k k.2).2 le_rfl))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hL1, inv_pow,
    inv_inv]
  calc _ ≤ L ^ 2 * (2 * (l ^ 2)⁻¹ * (4 * η * κ * D) +
        3 * (L * (T * (η⁻¹ * D) + T ^ 2 * (4 * ‖F‖ ^ 2 / η ^ 2)))) := by gcongr
    _ = _ := by rw [hκdef]; field_simp; ring

end PlanarASD.Decay
