module

public import PlanarASD.Proofs.Process.Square.Evolution
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Averages in time of a solution

Tool for Proposition 13.7. The averages of `u` over a time interval, with the averages
of the gradients, are in `H¹₀(Λ)`, and `𝓛 A = (b - a)⁻¹ (u(b) - u(a))`. The difference `w` of the
averages over `h` and `2h` satisfies (13.27). -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.Decay

open SquareSemi

/-- The inequality of Cauchy and Schwarz on an interval. -/
theorem sq_integral_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) :
    (∫ s in Ioc a b, f s) ^ 2 ≤ (b - a) * ∫ s in Ioc a b, f s ^ 2 := by
  have hd : 0 < b - a := sub_pos.2 hab
  set m := (∫ s in Ioc a b, f s) / (b - a) with hm
  have h1 : Integrable f (volume.restrict (Ioc a b)) := hf.integrable one_le_two
  have h0 : 0 ≤ ∫ s in Ioc a b, (f s - m) ^ 2 := integral_nonneg fun s => sq_nonneg _
  have e : ∫ s in Ioc a b, (f s - m) ^ 2 =
      (∫ s in Ioc a b, f s ^ 2) - 2 * m * (∫ s in Ioc a b, f s) + (b - a) * m ^ 2 := by
    have e1 : ∀ s, (f s - m) ^ 2 = f s ^ 2 - 2 * m * f s + m ^ 2 := fun s => by ring
    simp only [e1]
    have i1 : Integrable (fun s => f s ^ 2 - 2 * m * f s) (volume.restrict (Ioc a b)) :=
      hf.integrable_sq.sub (h1.const_mul _)
    rw [integral_add i1 (integrable_const _),
      integral_sub hf.integrable_sq (h1.const_mul _), integral_const_mul, integral_const]
    simp [hab.le]
  rw [e] at h0
  have e2 : (∫ s in Ioc a b, f s) = m * (b - a) := by rw [hm]; field_simp
  rw [e2] at h0 ⊢
  nlinarith

variable {U : Set Plane} {ν M : ℝ} {ψ : Plane → ℝ} (h : Setting U ν ψ M) (F : HU U)

/-- The average of the pair `(u, ∇u)` over the times in `(a, b]`. -/
@[expose] noncomputable def avg (a b : ℝ) : HU U × KU U :=
  ((b - a)⁻¹ • ∫ τ in Ioc a b, orbit h F τ, (b - a)⁻¹ • ∫ τ in Ioc a b, gradOrbit h F τ)

theorem avg_fst (a b : ℝ) : (avg h F a b).1 = (b - a)⁻¹ • ∫ τ in Ioc a b, orbit h F τ := rfl

theorem avg_snd (a b : ℝ) : (avg h F a b).2 = (b - a)⁻¹ • ∫ τ in Ioc a b, gradOrbit h F τ := rfl

theorem integrableOn_orbit (a b : ℝ) : IntegrableOn (orbit h F) (Ioc a b) :=
  ((continuous_orbit h F).integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem memLp_grad {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    MemLp (gradOrbit h F) 2 (volume.restrict (Ioc a b)) :=
  (memLp_gradOrbit h F b).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left ha) le_rfl)

theorem integrableOn_grad {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : IntegrableOn (gradOrbit h F) (Ioc a b) :=
  (memLp_grad h F ha b).integrable one_le_two

theorem integrableOn_sq {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IntegrableOn (fun τ => ‖gradOrbit h F τ‖ ^ 2) (Ioc a b) :=
  (memLp_grad h F ha b).integrable_norm_pow two_ne_zero

/-- (13.24) as an inequality. -/
theorem energy_le {t : ℝ} (ht : 0 ≤ t) :
    ν * ∫ τ in Ioc 0 t, ‖gradOrbit h F τ‖ ^ 2 ≤ ‖F‖ ^ 2 / 2 := by
  have h1 := (integrableOn_sq_grad h F ht).2
  nlinarith [sq_nonneg ‖orbit h F t‖]

theorem avg_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : avg h F a b ∈ V U := by
  have hi : IntegrableOn (fun τ => (orbit h F τ, gradOrbit h F τ)) (Ioc a b) :=
    (integrableOn_orbit h F a b).prodMk (integrableOn_grad h F ha b)
  have h1 : (⨍ τ in Ioc a b, (orbit h F τ, gradOrbit h F τ)) ∈ (V U : Set (HU U × KU U)) := by
    refine (V U).convex.set_average_mem isClosed_V (by simp [hab]) (by simp) ?_ hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact orbit_mem_V h F (ha.trans_lt hτ.1)
  rw [setAverage_eq, integral_pair (integrableOn_orbit h F a b) (integrableOn_grad h F ha b),
    Real.volume_real_Ioc_of_le hab.le] at h1
  exact h1

theorem sq_norm_avg_snd_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ‖(avg h F a b).2‖ ^ 2 ≤ (b - a)⁻¹ * ∫ τ in Ioc a b, ‖gradOrbit h F τ‖ ^ 2 := by
  have hd : 0 < b - a := sub_pos.2 hab
  have h1 := sq_integral_le hab (memLp_grad h F ha b).norm
  have h2 : ‖∫ τ in Ioc a b, gradOrbit h F τ‖ ^ 2 ≤ (∫ τ in Ioc a b, ‖gradOrbit h F τ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
  rw [avg_snd, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, mul_pow]
  calc (b - a)⁻¹ ^ 2 * ‖∫ τ in Ioc a b, gradOrbit h F τ‖ ^ 2
      ≤ (b - a)⁻¹ ^ 2 * ((b - a) * ∫ τ in Ioc a b, ‖gradOrbit h F τ‖ ^ 2) := by
        gcongr
        exact h2.trans h1
    _ = _ := by field_simp

theorem integrableOn_form {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (q : KU U) :
    IntegrableOn (fun τ => form ν h.stream (gradOrbit h F τ) q) (Ioc a b) := by
  refine ((formL ν h.stream q).integrable_comp (integrableOn_grad h F ha b)).congr
    (Filter.Eventually.of_forall fun τ => ?_)
  exact formL_apply h.stream _ q

/-- The equation between two times. -/
theorem inner_orbit_sub {y : HU U × KU U} (hy : y ∈ V U) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ⟪orbit h F b, y.1⟫ - ⟪orbit h F a, y.1⟫ =
      -∫ τ in Ioc a b, form ν h.stream (gradOrbit h F τ) y.2 := by
  have e : ∫ τ in Ioc 0 b, form ν h.stream (gradOrbit h F τ) y.2 =
      (∫ τ in Ioc 0 a, form ν h.stream (gradOrbit h F τ) y.2) +
        ∫ τ in Ioc a b, form ν h.stream (gradOrbit h F τ) y.2 := by
    rw [← Ioc_union_Ioc_eq_Ioc ha hab]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_form h F le_rfl a _) (integrableOn_form h F ha b _)
  rw [inner_orbit_eqn h F hy (ha.trans hab), inner_orbit_eqn h F hy ha, e]
  ring

theorem form_avg {y : HU U × KU U} (hy : y ∈ V U) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    form ν h.stream (avg h F a b).2 y.2 = ⟪-(b - a)⁻¹ • (orbit h F b - orbit h F a), y.1⟫ := by
  have e : form ν h.stream (∫ τ in Ioc a b, gradOrbit h F τ) y.2 =
      ∫ τ in Ioc a b, form ν h.stream (gradOrbit h F τ) y.2 := by
    rw [← formL_apply, ← (formL ν h.stream y.2).integral_comp_comm (integrableOn_grad h F ha b)]
    simp only [formL_apply]
  rw [avg_snd, form_smul_left, e, real_inner_smul_left, inner_sub_left,
    inner_orbit_sub h F hy ha hab.le]
  ring

/-- The averages of `∫ u φ` differ from its values by at most the integral of the time derivative,
proof of Proposition 13.7. -/
theorem abs_inner_avg_sub_le {y : HU U × KU U} (hy : y ∈ V U) {a b s e : ℝ} (hs : 0 ≤ s)
    (hsa : s ≤ a) (hab : a < b) (hbe : b ≤ e) :
    |⟪(avg h F a b).1, y.1⟫ - ⟪orbit h F s, y.1⟫| ≤
      ∫ τ in Ioc s e, |form ν h.stream (gradOrbit h F τ) y.2| := by
  have hd : 0 < b - a := sub_pos.2 hab
  set B := ∫ τ in Ioc s e, |form ν h.stream (gradOrbit h F τ) y.2|
  have h1 : ∀ τ ∈ Ioc a b, |⟪orbit h F τ - orbit h F s, y.1⟫| ≤ B := by
    intro τ hτ
    rw [inner_sub_left, inner_orbit_sub h F hy hs (hsa.trans hτ.1.le), abs_neg]
    refine (abs_integral_le_integral_abs).trans ?_
    exact setIntegral_mono_set (integrableOn_form h F hs e _).abs
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Ioc_subset_Ioc_right (hτ.2.trans hbe)).eventuallyLE
  have e1 : ⟪(avg h F a b).1, y.1⟫ - ⟪orbit h F s, y.1⟫ =
      (b - a)⁻¹ * ∫ τ in Ioc a b, ⟪orbit h F τ - orbit h F s, y.1⟫ := by
    have hi := integrableOn_orbit h F a b
    have hc : IntegrableOn (fun _ : ℝ => orbit h F s) (Ioc a b) := integrableOn_const (by simp)
    have e2 : ∫ τ in Ioc a b, ⟪orbit h F τ - orbit h F s, y.1⟫ =
        ⟪∫ τ in Ioc a b, (orbit h F τ - orbit h F s), y.1⟫ := by
      have hh : Integrable (fun τ => orbit h F τ - orbit h F s) (volume.restrict (Ioc a b)) :=
        hi.sub hc
      rw [real_inner_comm, ← integral_inner hh]
      exact integral_congr_ae (Filter.Eventually.of_forall fun τ => real_inner_comm _ _)
    rw [e2, integral_sub hi hc, setIntegral_const, Real.volume_real_Ioc_of_le hab.le,
      inner_sub_left, real_inner_smul_left, avg_fst, real_inner_smul_left]
    field_simp
  rw [e1, abs_mul, abs_of_pos (inv_pos.2 hd), inv_mul_le_iff₀ hd]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun τ => ⟪orbit h F τ - orbit h F s, y.1⟫) measure_Ioc_lt_top h1
  rwa [Real.volume_real_Ioc_of_le hab.le, Real.norm_eq_abs, mul_comm] at h2

/-! ## The difference of two averages -/

/-- `w(s) = A_h u(s) - A_{2h} u(s) = (A_h u(s) - A_h u(s + h)) / 2`, (13.26). -/
@[expose] noncomputable def dif (η s : ℝ) : HU U × KU U :=
  (2⁻¹ : ℝ) • (avg h F s (s + η) - avg h F (s + η) (s + 2 * η))

/-- The source `-𝓛 w(s)`. -/
noncomputable def difSrc (η s : ℝ) : HU U :=
  (2⁻¹ : ℝ) • (-(s + η - s)⁻¹ • (orbit h F (s + η) - orbit h F s) -
    -(s + 2 * η - (s + η))⁻¹ • (orbit h F (s + 2 * η) - orbit h F (s + η)))

variable {η s : ℝ}

theorem dif_mem (hη : 0 < η) (hs : 0 ≤ s) : dif h F η s ∈ V U :=
  (V U).smul_mem _ ((V U).sub_mem (avg_mem h F hs (by linarith))
    (avg_mem h F (by linarith) (by linarith)))

theorem form_dif {y : HU U × KU U} (hy : y ∈ V U) (hη : 0 < η) (hs : 0 ≤ s) :
    form ν h.stream (dif h F η s).2 y.2 = ⟪difSrc h F η s, y.1⟫ := by
  change form ν h.stream ((2⁻¹ : ℝ) • ((avg h F s (s + η)).2 -
    (avg h F (s + η) (s + 2 * η)).2)) y.2 = _
  rw [form_smul_left, form_sub_left, form_avg h F hy hs (by linarith),
    form_avg h F hy (by linarith) (by linarith), ← inner_sub_left, ← real_inner_smul_left, difSrc]

theorem norm_difSrc_le (hη : 0 < η) : ‖difSrc h F η s‖ ≤ 2 * ‖F‖ / η := by
  have e : difSrc h F η s = (2 * η)⁻¹ • ((orbit h F s - orbit h F (s + η)) +
      (orbit h F (s + 2 * η) - orbit h F (s + η))) := by
    rw [difSrc, show s + η - s = η by ring, show s + 2 * η - (s + η) = η by ring, mul_inv,
      mul_smul]
    congr 1
    module
  have hn := norm_orbit_le h F
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  have h1 := norm_add_le (orbit h F s - orbit h F (s + η))
    (orbit h F (s + 2 * η) - orbit h F (s + η))
  have h2 := norm_sub_le (orbit h F s) (orbit h F (s + η))
  have h3 := norm_sub_le (orbit h F (s + 2 * η)) (orbit h F (s + η))
  calc (2 * η)⁻¹ * _ ≤ (2 * η)⁻¹ * (4 * ‖F‖) := by
        gcongr
        linarith [hn s, hn (s + η), hn (s + 2 * η)]
    _ = _ := by field_simp; ring

theorem sq_norm_dif_snd_le (hη : 0 < η) (hs : 0 ≤ s) :
    ‖(dif h F η s).2‖ ^ 2 ≤ η⁻¹ * ∫ τ in Ioc s (s + 2 * η), ‖gradOrbit h F τ‖ ^ 2 := by
  have h1 := sq_norm_avg_snd_le h F hs (by linarith : s < s + η)
  have h2 := sq_norm_avg_snd_le h F (by linarith : 0 ≤ s + η) (by linarith : s + η < s + 2 * η)
  rw [show s + η - s = η by ring] at h1
  rw [show s + 2 * η - (s + η) = η by ring] at h2
  have e : ∫ τ in Ioc s (s + 2 * η), ‖gradOrbit h F τ‖ ^ 2 =
      (∫ τ in Ioc s (s + η), ‖gradOrbit h F τ‖ ^ 2) +
        ∫ τ in Ioc (s + η) (s + 2 * η), ‖gradOrbit h F τ‖ ^ 2 := by
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith : s ≤ s + η) (by linarith : s + η ≤ s + 2 * η)]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_sq h F hs _) (integrableOn_sq h F (by linarith) _)
  rw [e, mul_add]
  refine le_trans ?_ (add_le_add h1 h2)
  change ‖(2⁻¹ : ℝ) • ((avg h F s (s + η)).2 - (avg h F (s + η) (s + 2 * η)).2)‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num)]
  have h3 := norm_sub_le (avg h F s (s + η)).2 (avg h F (s + η) (s + 2 * η)).2
  nlinarith [sq_nonneg (‖(avg h F s (s + η)).2‖ - ‖(avg h F (s + η) (s + 2 * η)).2‖),
    norm_nonneg ((avg h F s (s + η)).2 - (avg h F (s + η) (s + 2 * η)).2),
    norm_nonneg (avg h F s (s + η)).2, norm_nonneg (avg h F (s + η) (s + 2 * η)).2,
    pow_le_pow_left₀ (norm_nonneg _) h3 2]

/-- (13.30) before the Cauchy-Schwarz inequality in space. -/
theorem sq_inner_dif_le {y : HU U × KU U} (hy : y ∈ V U) (hη : 0 < η) (hs : 0 ≤ s) :
    ⟪(dif h F η s).1, y.1⟫ ^ 2 ≤
      2 * η * ∫ τ in Ioc s (s + 2 * η), form ν h.stream (gradOrbit h F τ) y.2 ^ 2 := by
  have h1 := abs_inner_avg_sub_le h F hy hs le_rfl (by linarith : s < s + η)
    (by linarith : s + η ≤ s + 2 * η)
  have h2 := abs_inner_avg_sub_le h F hy hs (by linarith : s ≤ s + η)
    (by linarith : s + η < s + 2 * η) le_rfl
  have hf : MemLp (fun τ => |form ν h.stream (gradOrbit h F τ) y.2|) 2
      (volume.restrict (Ioc s (s + 2 * η))) := by
    have := (formL ν h.stream y.2).comp_memLp' (memLp_grad h F hs (s + 2 * η))
    exact (by simpa only [Function.comp_def, formL_apply] using this : MemLp (fun τ =>
      form ν h.stream (gradOrbit h F τ) y.2) 2 _).abs
  have h3 := sq_integral_le (by linarith : s < s + 2 * η) hf
  simp only [sq_abs] at h3
  rw [show s + 2 * η - s = 2 * η by ring] at h3
  refine le_trans ?_ h3
  have e : ⟪(dif h F η s).1, y.1⟫ = 2⁻¹ * (⟪(avg h F s (s + η)).1, y.1⟫ -
      ⟪(avg h F (s + η) (s + 2 * η)).1, y.1⟫) := by
    change ⟪(2⁻¹ : ℝ) • ((avg h F s (s + η)).1 - (avg h F (s + η) (s + 2 * η)).1), y.1⟫ = _
    rw [real_inner_smul_left, inner_sub_left]
  rw [e, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ?_) 2
  rw [abs_le] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end PlanarASD.Decay
