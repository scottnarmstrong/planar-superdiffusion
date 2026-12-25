module

public import PlanarASD.Defs.Particle
public import PlanarASD.Proofs.PDE.Resolvent.Basic
import PlanarASD.Proofs.PDE.Resolvent.Sobolev

/-! # The equation `λ u - ∇·((νI + ψJ)∇u) = f` tested with `H¹₀(U)`

Tool for the Dirichlet problem (§12.1): the algebra of the flux, the
extension of the equation from test functions to `H¹₀(U)`, the energy argument, and the facts on the
open square that are needed. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarASD.Resolvent

/-! ## The flux -/

theorem inner_rot_self (a : Plane) : ⟪rot a, a⟫ = 0 := by
  rw [inner_plane]; simp [rot]; ring

theorem inner_rot_left (a b : Plane) : ⟪rot a, b⟫ = -⟪rot b, a⟫ := by
  rw [inner_plane, inner_plane]; simp [rot]; ring

theorem norm_rot (a : Plane) : ‖rot a‖ = ‖a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [rot, Fin.sum_univ_two, add_comm]

theorem rot_sub (a b : Plane) : rot (a - b) = rot a - rot b := by
  ext i; fin_cases i <;> simp [rot]; ring

theorem rot_smul (c : ℝ) (a : Plane) : rot (c • a) = c • rot a := by
  ext i; fin_cases i <;> simp [rot]

theorem continuous_rot : Continuous rot := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

variable {U : Set Plane} {ν lam : ℝ} {ψ : Plane → ℝ}

theorem inner_flux (p : Plane → Plane) (x b : Plane) :
    ⟪flux ν ψ p x, b⟫ = ν * ⟪p x, b⟫ + ψ x * ⟪rot (p x), b⟫ := by
  rw [flux, inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem inner_flux_self (p : Plane → Plane) (x : Plane) :
    ⟪flux ν ψ p x, p x⟫ = ν * ‖p x‖ ^ 2 := by
  rw [inner_flux, inner_rot_self, real_inner_self_eq_norm_sq, mul_zero, add_zero]

theorem flux_sub (p q : Plane → Plane) (x : Plane) :
    flux ν ψ (fun y => p y - q y) x = flux ν ψ p x - flux ν ψ q x := by
  simp only [flux, rot_sub, smul_sub]; abel

theorem flux_neg (p : Plane → Plane) (x : Plane) :
    flux ν ψ (fun y => -p y) x = -flux ν ψ p x := by
  have h : rot (-p x) = -rot (p x) := by simpa using rot_smul (-1) (p x)
  simp only [flux, h, smul_neg]; abel

theorem memLp_rot {p : Plane → Plane} {μ : Measure Plane} (hp : MemLp p 2 μ) :
    MemLp (fun x => rot (p x)) 2 μ :=
  hp.of_le (continuous_rot.comp_aestronglyMeasurable hp.aestronglyMeasurable)
    (ae_of_all _ fun _ => (norm_rot _).le)

theorem memLp_flux {p : Plane → Plane} {μ : Measure Plane} (hψ : MemLp ψ ∞ μ) (hp : MemLp p 2 μ) :
    MemLp (flux ν ψ p) 2 μ :=
  (hp.const_smul ν).add (hψ.smul (memLp_rot hp))

/-! ## The equation with test functions in `H¹₀` -/

/-- An equation that holds for test functions holds for `H¹₀(U)`. -/
theorem eq_of_isTest {u f : Plane → ℝ} {F : Plane → Plane} (hu : MemLp u 2 (volume.restrict U))
    (hF : MemLp F 2 (volume.restrict U)) (hf : MemLp f 2 (volume.restrict U))
    (h : ∀ φ, IsTest U φ →
      lam * (∫ x in U, u x * φ x) + ∫ x in U, ⟪F x, ∇ φ x⟫ = ∫ x in U, f x * φ x)
    {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH10 U w r) :
    lam * (∫ x in U, u x * w x) + ∫ x in U, ⟪F x, r x⟫ = ∫ x in U, f x * w x := by
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  have m1 n := memLp_of_isTest (hφ n) 2 (volume.restrict U)
  have m2 n := memLp_gradient_of_isTest (hφ n) 2 (volume.restrict U)
  have t1 := tendsto_integral_mul (fun _ => hu) hu m1 hw.memLp (by simp) h1
  have t2 := tendsto_integral_inner (fun _ => hF) hF m2 hw.gradMemLp (by simp) h2
  have t3 := tendsto_integral_mul (fun _ => hf) hf m1 hw.memLp (by simp) h1
  refine tendsto_nhds_unique ((t1.const_mul lam).add t2) (t3.congr fun n => ?_)
  exact (h _ (hφ n)).symm

/-- The energy argument: `λ ‖w‖² + ν ‖∇w‖² ≤ 0` with `λ ≥ 0`, `ν > 0` gives `w = 0`. -/
theorem eq_zero_of_energy (hU : volume U ≠ ⊤) (hν : 0 < ν) (hlam : 0 ≤ lam) {w : Plane → ℝ}
    {r : Plane → Plane} (hw : IsH10 U w r)
    (h : lam * (∫ x in U, w x ^ 2) + ν * ∫ x in U, ‖r x‖ ^ 2 ≤ 0) :
    w =ᵐ[volume.restrict U] 0 := by
  have a1 : 0 ≤ ∫ x in U, w x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have a2 : 0 ≤ ∫ x in U, ‖r x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have a3 : ∫ x in U, ‖r x‖ ^ 2 = 0 := by
    have := mul_nonneg hlam a1
    nlinarith
  have a4 := poincare_integral hw hU
  rw [a3, mul_zero] at a4
  have a5 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (w x))
    hw.memLp.integrable_sq).1 (le_antisymm a4 a1)
  filter_upwards [a5] with x hx
  simpa using hx

/-! ## The square and the stream in it -/

theorem isOpen_openSquare (z : Plane) (l : ℝ) : IsOpen (openSquare z l) := by
  have : openSquare z l = ⋂ i, {x : Plane | |x i - z i| < l / 2} := by
    ext x; simp [openSquare]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs

theorem openSquare_subset_closedBall (z : Plane) (l : ℝ) :
    openSquare z l ⊆ Metric.closedBall z |l| := by
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  have hl : 0 ≤ l / 2 := (abs_nonneg _).trans h0.le
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0 - z 0), abs_nonneg (x 1 - z 1)]

theorem volume_openSquare_ne_top (z : Plane) (l : ℝ) : volume (openSquare z l) ≠ ⊤ :=
  ((measure_mono (openSquare_subset_closedBall z l)).trans_lt
    (isCompact_closedBall z |l|).measure_lt_top).ne

theorem memLp_top_of_continuous (hψ : Continuous ψ) (z : Plane) (l : ℝ) :
    MemLp ψ ∞ (volume.restrict (openSquare z l)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall z |l|).exists_bound_of_continuousOn hψ.continuousOn
  refine memLp_top_of_bound hψ.aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem (isOpen_openSquare z l).measurableSet
    fun x hx => hC x (openSquare_subset_closedBall z l hx)

end PlanarASD.Resolvent
