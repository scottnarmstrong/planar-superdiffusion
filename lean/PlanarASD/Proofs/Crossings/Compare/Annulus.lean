module

public import PlanarASD.Defs.Annulus
public import PlanarASD.Defs.Layers
public import PlanarASD.Defs.Separation
public import PlanarASD.Defs.SobolevNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.Connected
import PlanarASD.Proofs.Gauss.Decay.Sobolev
import PlanarASD.Proofs.Gauss.Shift.Duality
import PlanarASD.Proofs.Topology.Thresholds

/-! # Closed annuli and their thresholds

Tools for Lemmas 6.4 and 6.5, §6.3: a closed annulus is compact and path connected; the
cutoff function `χ` of the proof of Lemma 6.4, equal to `1` on the annulus and to `0` at the origin;
the threshold `T(σf; E, E')` is continuous in `f`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform

namespace PlanarASD.Compare

theorem isCompact_annulus (z : Plane) (r R : ℝ) : IsCompact (annulus z r R) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  · refine (Metric.isBounded_closedBall (x := z) (r := R)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hx.2

theorem joinedIn_annulus {z x y : Plane} {r R : ℝ} (hr : 0 < r) (hx : x ∈ annulus z r R)
    (hy : y ∈ annulus z r R) : JoinedIn (annulus z r R) x y := by
  have hrR : r ≤ R := hx.1.trans hx.2
  set Φ : ℝ × Plane → Plane := fun p => z + p.1 • p.2 with hΦ
  have himg : Φ '' (Icc r R ×ˢ Metric.sphere 0 1) = annulus z r R := by
    ext w
    constructor
    · rintro ⟨⟨ρ, u⟩, ⟨hρ, hu⟩, rfl⟩
      have : ‖Φ (ρ, u) - z‖ = ρ := by
        rw [hΦ]
        simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          mem_sphere_zero_iff_norm.mp hu, mul_one]
        exact abs_of_nonneg (hr.le.trans hρ.1)
      exact ⟨this.symm ▸ hρ.1, this.symm ▸ hρ.2⟩
    · intro hw
      have h0 : 0 < ‖w - z‖ := hr.trans_le hw.1
      refine ⟨(‖w - z‖, ‖w - z‖⁻¹ • (w - z)), ⟨hw, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · simp only [hΦ, smul_inv_smul₀ h0.ne', add_sub_cancel]
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (one_lt_two : 1 < 2)
  have h := (((convex_Icc r R).isPathConnected (nonempty_Icc.mpr hrR)).prod
    (isPathConnected_sphere hrank (0 : Plane) zero_le_one)).image
    (show Continuous Φ by fun_prop)
  rw [himg] at h
  exact h.joinedIn x hx y hy

theorem exists_path_annulus {E E' : Set Plane} {r R : ℝ} (hr : 0 < r) (hE : E.Nonempty)
    (hE' : E'.Nonempty) (h : E ⊆ annulus 0 r R) (h' : E' ⊆ annulus 0 r R) :
    ∃ x ∈ E, ∃ y ∈ E', JoinedIn (annulus 0 r R) x y := by
  obtain ⟨x, hx⟩ := hE
  obtain ⟨y, hy⟩ := hE'
  exact ⟨x, hx, y, hy, joinedIn_annulus hr (h hx) (h' hy)⟩

private theorem sobolevSq_const_mul (s a : ℝ) (F : Plane → ℝ) :
    sobolevSq s (fun x => a * F x) = ENNReal.ofReal (a ^ 2) * sobolevSq s F := by
  have h : ∀ ξ, 𝓕 (fun x => ((a * F x : ℝ) : ℂ)) ξ = (a : ℂ) * 𝓕 (fun x => (F x : ℂ)) ξ := by
    intro ξ
    simp only [Real.fourier_eq]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    push_cast
    ring
  unfold sobolevSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [h, enorm_mul, mul_pow]
  have : ‖(a : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [this]
  ring

/-- The function `χ` of the proof of Lemma 6.4 for an annulus, with a factor `a` for which `aχ` has
a norm of at most one, uniformly in `γ`. -/
theorem exists_annulus_cutoff (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    ∃ (χ : C(Plane, ℝ)) (a : ℝ), 0 < a ∧ ContDiff ℝ (⊤ : ℕ∞) (fun x => a * χ x) ∧
      HasCompactSupport (fun x => a * χ x) ∧ χ 0 = 0 ∧ (∀ x ∈ annulus 0 r R, χ x = 1) ∧
      ∀ γ ∈ Icc (0 : ℝ) 1, homSobolevSq (1 + γ) (fun x => a * χ x) ≤ 1 := by
  have hR0 : 0 < R := hr.trans hR
  let ζ₁ : ContDiffBump (0 : Plane) := ⟨R, 2 * R, hR0, by linarith⟩
  let ζ₀ : ContDiffBump (0 : Plane) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let χ : C(Plane, ℝ) := ⟨fun x => ζ₁ x - ζ₀ x, ζ₁.continuous.sub ζ₀.continuous⟩
  have hs : ContDiff ℝ (⊤ : ℕ∞) χ := ζ₁.contDiff.sub ζ₀.contDiff
  have hc : HasCompactSupport χ := ζ₁.hasCompactSupport.sub ζ₀.hasCompactSupport
  set S := (sobolevSq 2 χ).toReal with hS
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  refine ⟨χ, (1 + S)⁻¹, by positivity, contDiff_const.mul hs, hc.mul_left, ?_, fun x hx => ?_,
    fun γ hγ => ?_⟩
  · change ζ₁ 0 - ζ₀ 0 = 0
    rw [ζ₁.one_of_mem_closedBall (Metric.mem_closedBall_self ζ₁.rIn_pos.le),
      ζ₀.one_of_mem_closedBall (Metric.mem_closedBall_self ζ₀.rIn_pos.le), sub_self]
  · have h1 : r ≤ ‖x‖ := by simpa using hx.1
    have h2 : ‖x‖ ≤ R := by simpa using hx.2
    change ζ₁ x - ζ₀ x = 1
    rw [ζ₁.one_of_mem_closedBall (by simpa [ζ₁] using h2),
      ζ₀.zero_of_le_dist (by simp only [ζ₀, dist_zero_right]; linarith), sub_zero]
  · refine (Decay.homSobolevSq_le_sobolevSq_two hγ.1 hγ.2 _).trans ?_
    rw [sobolevSq_const_mul, ← ENNReal.ofReal_toReal (Shift.sobolevSq_ne_top le_rfl hs hc), ← hS,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
    calc (1 + S)⁻¹ ^ 2 * S = S / (1 + S) ^ 2 := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)

/-- `T(σf; E, E')` in the set `K`. -/
@[expose] noncomputable def streamThreshold (K E E' : Set Plane) (σ : ℤˣ) (f : C(Plane, ℝ)) : ℝ :=
  threshold K E E' (fun x => ((σ : ℤ) : ℝ) * f x)

theorem abs_units_cast (σ : ℤˣ) : |((σ : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

theorem continuous_streamThreshold {K E E' : Set Plane} (hK : IsCompact K)
    (hpath : ∃ x ∈ E, ∃ y ∈ E', JoinedIn K x y) (σ : ℤˣ) :
    Continuous (streamThreshold K E E' σ) := by
  refine continuous_iff_continuousAt.2 fun f₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 f₀))) K hK
  refine (Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε)).mono fun f hf => ?_
  have hc : ∀ g : C(Plane, ℝ), ContinuousOn (fun x => ((σ : ℤ) : ℝ) * g x) K := fun g =>
    (continuous_const.mul g.continuous).continuousOn
  have hb := (Thresholds.proof Plane K E E' _ hK (hc f₀) hpath).2.2 _ (ε / 2) (hc f)
    fun x hx => by
      rw [← mul_sub, abs_mul, abs_units_cast, one_mul, ← Real.dist_eq]
      exact (hf x hx).le
  rw [dist_comm, Real.dist_eq]
  exact hb.trans_lt (half_lt_self hε)

/-- A change of `f` by the constant `t` on `K` changes the threshold by `σ t`. -/
theorem streamThreshold_add {K E E' : Set Plane} (hK : IsCompact K)
    (hpath : ∃ x ∈ E, ∃ y ∈ E', JoinedIn K x y) (σ : ℤˣ) (f g : C(Plane, ℝ)) (t : ℝ)
    (hg : ∀ x ∈ K, g x = f x + t) :
    streamThreshold K E E' σ g = streamThreshold K E E' σ f + ((σ : ℤ) : ℝ) * t := by
  have hc : ∀ g : C(Plane, ℝ), ContinuousOn (fun x => ((σ : ℤ) : ℝ) * g x) K := fun g =>
    (continuous_const.mul g.continuous).continuousOn
  have hk : ContinuousOn (fun x => ((σ : ℤ) : ℝ) * g x - ((σ : ℤ) : ℝ) * t) K :=
    (continuous_const.mul g.continuous |>.sub continuous_const).continuousOn
  have hb := (Thresholds.proof Plane K E E' _ hK (hc f) hpath).2.2 _ 0 hk fun x hx => by
    rw [hg x hx]
    refine le_of_eq (abs_eq_zero.2 ?_)
    ring
  have hs : streamThreshold K E E' σ g = _ + ((σ : ℤ) : ℝ) * t :=
    (congrArg (threshold K E E') (funext fun x => (sub_add_cancel _ _).symm)).trans
      ((Thresholds.proof Plane K E E' _ hK hk hpath).2.1 (((σ : ℤ) : ℝ) * t))
  rw [hs, ← sub_eq_zero.1 (abs_nonpos_iff.1 hb)]
  rfl

end PlanarASD.Compare
