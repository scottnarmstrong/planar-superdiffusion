module

public import PlanarASD.Proofs.PDE.Spaces.Basic
import PlanarASD.Bridge.Transport
import Homogenization.Sobolev.Foundations.PoincareMeanZero
import Homogenization.Sobolev.Foundations.PoincareZeroTrace

/-! The two Poincaré inequalities on the unit square, from CoarseGraining, before the change of
scale. The statement uses the notions of `PlanarASD` only. -/

public section

open MeasureTheory Set Homogenization

namespace PlanarASD

open Spaces

namespace Bridge

private theorem isOpenBoundedConvexDomain_unit :
    IsOpenBoundedConvexDomain (vecSet (openSquare 0 1)) := by
  have h : vecSet (openSquare 0 1) = Set.univ.pi fun _ : Fin 2 => Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    ext y
    rw [Set.mem_univ_pi]
    refine forall_congr' fun i => ?_
    change |y i - 0| < 1 / 2 ↔ y i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
    rw [sub_zero, abs_lt, mem_Ioo]
  rw [h]
  exact ⟨isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo,
    Homogenization.Bornology.IsBounded.isBoundedDomain
      (Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _),
    convex_pi fun _ _ => convex_Ioo _ _⟩

private theorem norm_sq_scalar (v : H1Function (vecSet (openSquare 0 1))) (f : Plane → ℝ)
    (hf : ∀ y, v.toFun y = f (WithLp.toLp 2 y)) :
    ‖v.toScalarL2‖ ^ 2 = ∫ x in openSquare 0 1, f x ^ 2 := by
  have h : v.toScalarL2 = v.memL2.toLp v.toFun := rfl
  rw [h, norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs, hf]
  exact setIntegral_vecSet _ fun x => f x ^ 2

private theorem norm_sq_gradCoord (v : H1Function (vecSet (openSquare 0 1))) (i : Fin 2)
    (f : Plane → ℝ) (hf : ∀ y, v.grad y i = f (WithLp.toLp 2 y)) :
    ‖v.gradCoordToScalarL2 i‖ ^ 2 = ∫ x in openSquare 0 1, f x ^ 2 := by
  have h : v.gradCoordToScalarL2 i = (v.gradMemL2 i).toLp (fun y => v.grad y i) := rfl
  rw [h, norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs, hf]
  exact setIntegral_vecSet _ fun x => f x ^ 2

private theorem norm_grad_le (v : H1Function (vecSet (openSquare 0 1))) (p : Plane → Plane)
    (hm : MemLp p 2 (volume.restrict (openSquare 0 1)))
    (hv : ∀ y i, v.grad y i = p (WithLp.toLp 2 y) i) :
    ‖v.gradToVectorL2‖ ≤ √(∫ x in openSquare 0 1, ‖p x‖ ^ 2) := by
  have h : v.gradToVectorL2 = v.grad_memVectorL2.toLp v.grad := rfl
  have e : √(∫ x in openSquare 0 1, ‖p x‖ ^ 2) = ‖hm.toLp p‖ := by
    rw [← norm_toLp_sq hm, Real.sqrt_sq (norm_nonneg _)]
  rw [h, e, Lp.norm_toLp, Lp.norm_toLp]
  refine ENNReal.toReal_mono hm.eLpNorm_ne_top ?_
  rw [← eLpNorm_vecSet hm.aestronglyMeasurable]
  refine eLpNorm_mono v.grad_memVectorL2.aestronglyMeasurable fun y => ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [hv]
  exact PiLp.norm_apply_le (p (WithLp.toLp 2 y)) i

private theorem poincare_zeroTrace : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Plane → ℝ) (p : Plane → Plane),
    IsH10 (openSquare 0 1) u p →
      ∫ x in openSquare 0 1, u x ^ 2 ≤ C * ∫ x in openSquare 0 1, ‖p x‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := H10Function.exists_poincare_constant_of_isOpenBoundedConvexDomain
    isOpenBoundedConvexDomain_unit
  refine ⟨(2 * C) ^ 2, sq_nonneg _, fun u p h => ?_⟩
  have key := hb (toH10 h)
  set P := ∫ x in openSquare 0 1, ‖p x‖ ^ 2 with hP
  have hP0 : 0 ≤ P := integral_nonneg fun x => sq_nonneg _
  have hu : ‖(toH10 h).toH1Function.toScalarL2‖ ^ 2 = ∫ x in openSquare 0 1, u x ^ 2 :=
    norm_sq_scalar _ u fun _ => rfl
  have hi : ∀ i : Fin 2, ‖(toH10 h).toH1Function.gradCoordToScalarL2 i‖ ≤ √P := fun i => by
    have e : ‖(toH10 h).toH1Function.gradCoordToScalarL2 i‖ ^ 2 =
        ∫ x in openSquare 0 1, p x i ^ 2 :=
      norm_sq_gradCoord _ i (fun x => p x i) fun _ => rfl
    refine Real.le_sqrt_of_sq_le ?_
    rw [e]
    refine integral_mono ?_ (h.gradMemLp.integrable_norm_pow two_ne_zero) fun x => ?_
    · exact (memLp_apply h.gradMemLp i).integrable_sq
    · have := PiLp.norm_apply_le (p x) i
      rw [Real.norm_eq_abs] at this
      change p x i ^ 2 ≤ ‖p x‖ ^ 2
      rw [← sq_abs (p x i)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hsum : (toH10 h).toH1Function.gradientCoordL2NormSum ≤ 2 * √P := by
    rw [H1Function.gradientCoordL2NormSum, Fin.sum_univ_two]
    linarith [hi 0, hi 1]
  have h1 : ‖(toH10 h).toH1Function.toScalarL2‖ ≤ 2 * C * √P :=
    key.trans ((mul_le_mul_of_nonneg_left hsum hC).trans (le_of_eq (by ring)))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [hu, mul_pow, Real.sq_sqrt hP0] at h2

private theorem poincare_meanZero : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Plane → ℝ) (p : Plane → Plane),
    IsH1 (openSquare 0 1) u p →
      ∫ x in openSquare 0 1, (u x - ⨍ y in openSquare 0 1, u y) ^ 2 ≤
        C * ∫ x in openSquare 0 1, ‖p x‖ ^ 2 := by
  have : IsFiniteMeasure (volumeMeasureOn (vecSet (openSquare 0 1))) :=
    isOpenBoundedConvexDomain_unit.isFiniteMeasure_restrict_volume
  have : IsFiniteMeasure (volume.restrict (openSquare 0 1)) := isFiniteMeasure_openSquare 0 1
  obtain ⟨C, hC, hb⟩ := exists_poincare_constant_of_isOpenBoundedConvexDomain
    isOpenBoundedConvexDomain_unit
  refine ⟨C ^ 2, sq_nonneg _, fun u p h => ?_⟩
  set c := ⨍ y in openSquare 0 1, u y with hc
  have h' : IsH1 (openSquare 0 1) (u - fun _ => c) p := by
    simpa using h.sub (IsH1.const c)
  have hmean : ∫ x in openSquare 0 1, (u x - c) = 0 := by
    have hne : NeZero (volume.restrict (openSquare 0 1)) :=
      ⟨by simpa using volume_openSquare_ne_zero 0 one_pos⟩
    exact integral_sub_average _ u
  have hmz : MeanZeroOn (vecSet (openSquare 0 1)) (toH1 h').toFun :=
    (setIntegral_vecSet _ fun x => u x - c).trans hmean
  have key := hb ⟨toH1 h', hmz⟩
  set P := ∫ x in openSquare 0 1, ‖p x‖ ^ 2 with hP
  have hP0 : 0 ≤ P := integral_nonneg fun x => sq_nonneg _
  have hu : ‖(toH1 h').toScalarL2‖ ^ 2 = ∫ x in openSquare 0 1, (u x - c) ^ 2 :=
    norm_sq_scalar _ (fun x => u x - c) fun _ => rfl
  have hg : ‖(toH1 h').gradToVectorL2‖ ≤ √P :=
    norm_grad_le _ p h'.gradMemLp fun _ _ => rfl
  have h1 : ‖(toH1 h').toScalarL2‖ ≤ C * √P :=
    key.trans (mul_le_mul_of_nonneg_left hg hC)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [hu, mul_pow, Real.sq_sqrt hP0] at h2

/-- The Poincaré inequalities on the unit square centred at the origin. -/
theorem exists_poincare_unit : ∃ C : ℝ, 0 < C ∧ ∀ (u : Plane → ℝ) (p : Plane → Plane),
    (IsH10 (openSquare 0 1) u p →
      ∫ x in openSquare 0 1, u x ^ 2 ≤ C * ∫ x in openSquare 0 1, ‖p x‖ ^ 2) ∧
    (IsH1 (openSquare 0 1) u p →
      ∫ x in openSquare 0 1, (u x - ⨍ y in openSquare 0 1, u y) ^ 2 ≤
        C * ∫ x in openSquare 0 1, ‖p x‖ ^ 2) := by
  obtain ⟨C₁, h1, H1⟩ := poincare_zeroTrace
  obtain ⟨C₂, h2, H2⟩ := poincare_meanZero
  refine ⟨C₁ + C₂ + 1, by linarith, fun u p => ?_⟩
  have hP0 : 0 ≤ ∫ x in openSquare 0 1, ‖p x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  exact ⟨fun h => (H1 u p h).trans (mul_le_mul_of_nonneg_right (by linarith) hP0),
    fun h => (H2 u p h).trans (mul_le_mul_of_nonneg_right (by linarith) hP0)⟩

end Bridge

end PlanarASD
