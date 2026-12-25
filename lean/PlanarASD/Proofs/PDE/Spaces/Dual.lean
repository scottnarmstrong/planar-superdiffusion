module

public import PlanarASD.Statements.Background.PDE.Equations
public import PlanarASD.Proofs.PDE.Spaces.Equations
import PlanarASD.Proofs.PDE.Resolvent.Space
import PlanarASD.Proofs.PDE.Spaces.Poincare
import PlanarASD.Proofs.PDE.Spaces.Skew
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.Holder

/-! Proof of `DualPotential.Stmt`: the dual potential `(V, w)` of (5.14), proof of Lemma 5.7, by the
Lax-Milgram lemma on the product of `H¹` modulo constants and `H¹₀`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarASD

namespace Spaces

/-- The pairs `(u, ∇u)` with `u ∈ H¹(U)` of mean zero, in `L² × L²`. -/
private noncomputable def meanZeroSpace (U : Set Plane) [IsFiniteMeasure (volume.restrict U)] :
    Submodule ℝ (WithLp 2 (Lp ℝ 2 (volume.restrict U) × Lp Plane 2 (volume.restrict U))) where
  carrier := {x | IsH1 U x.fst x.snd ∧ ∫ a in U, x.fst a = 0}
  add_mem' {x y} hx hy := by
    refine ⟨(hx.1.add hy.1).congr_ae (Lp.coeFn_add x.fst y.fst).symm
      (Lp.coeFn_add x.snd y.snd).symm, ?_⟩
    change ∫ a in U, (x.fst + y.fst : Lp ℝ 2 (volume.restrict U)) a = 0
    rw [integral_congr_ae (Lp.coeFn_add x.fst y.fst)]
    simp only [Pi.add_apply]
    rw [integral_add ((Lp.memLp x.fst).integrable one_le_two)
      ((Lp.memLp y.fst).integrable one_le_two), hx.2, hy.2, add_zero]
  zero_mem' := by
    refine ⟨IsH1.zero.congr_ae (Lp.coeFn_zero _ _ _).symm (Lp.coeFn_zero _ _ _).symm, ?_⟩
    change ∫ a in U, (0 : Lp ℝ 2 (volume.restrict U)) a = 0
    rw [integral_congr_ae (Lp.coeFn_zero _ _ _)]
    simp
  smul_mem' c x hx := by
    refine ⟨(hx.1.const_smul c).congr_ae (Lp.coeFn_smul c x.fst).symm
      (Lp.coeFn_smul c x.snd).symm, ?_⟩
    change ∫ a in U, (c • x.fst : Lp ℝ 2 (volume.restrict U)) a = 0
    rw [integral_congr_ae (Lp.coeFn_smul c x.fst)]
    simp only [Pi.smul_apply]
    rw [integral_smul, hx.2, smul_zero]

private theorem isClosed_meanZeroSpace (U : Set Plane) [IsFiniteMeasure (volume.restrict U)] :
    IsClosed (meanZeroSpace U : Set (WithLp 2 (Lp ℝ 2 (volume.restrict U) ×
      Lp Plane 2 (volume.restrict U)))) := by
  refine IsSeqClosed.isClosed fun x y hx hy => ?_
  have h1 : Tendsto (fun n => (x n).fst) atTop (𝓝 y.fst) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).tendsto y |>.comp hy).fst_nhds
  have h2 : Tendsto (fun n => (x n).snd) atTop (𝓝 y.snd) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).tendsto y |>.comp hy).snd_nhds
  have t1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1
  have t2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h2
  refine ⟨IsH1.of_tendsto (fun n => (hx n).1) (Lp.memLp _) (Lp.memLp _) t1 t2, ?_⟩
  have a := tendsto_integral_mul (g := fun _ => (1 : ℝ)) (fun n => Lp.memLp (x n).fst)
    (Lp.memLp y.fst) (memLp_const 1) t1
  simp only [mul_one] at a
  exact tendsto_nhds_unique a (tendsto_const_nhds.congr fun n => (hx n).2.symm)

/-- Moving an equality of the second argument, stated for variables: `rw` is very slow on the
concrete operators. -/
private theorem inner_eq_of_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a g q : F} {c : ℝ} (E : ⟪a, g⟫ = c) (h : g = q) : ⟪a, q⟫ = c := h ▸ E

private theorem inner_eq_inner_of_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a b g q : F} (E : ⟪a, g⟫ = ⟪b, g⟫) (h : g = q) : ⟪a, q⟫ = ⟪b, q⟫ := h ▸ E

/-- Multiplication of a field in `L²` by the matrix `ψ J`. -/
private noncomputable def skewL {μ : Measure Plane} {ψ : Plane → ℝ} (hψ : MemLp ψ ∞ μ) :
    Lp Plane 2 μ →L[ℝ] Lp Plane 2 μ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).holderL μ ∞ 2 2
    (hψ.toLp ψ)).comp (rotL.compLpL 2 μ)

private theorem coeFn_skewL {μ : Measure Plane} {ψ : Plane → ℝ} (hψ : MemLp ψ ∞ μ)
    (p : Lp Plane 2 μ) : skewL hψ p =ᵐ[μ] fun x => ψ x • rot (p x) := by
  have h1 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).coeFn_holder (r := 2)
    (hψ.toLp ψ) (rotL.compLpL 2 μ p)
  filter_upwards [h1, hψ.coeFn_toLp, rotL.coeFn_compLpL (p := 2) (μ := μ) p] with x a b c
  change (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane).holder 2 (hψ.toLp ψ)
    (rotL.compLpL 2 μ p) x = _
  rw [a, b, c, ContinuousLinearMap.lsmul_apply, rotL_apply]

/-- The inner product with an `L²` class is the integral. -/
private theorem inner_toLp_right {μ : Measure Plane} (F : Lp Plane 2 μ) {q : Plane → Plane}
    (hq : MemLp q 2 μ) {G : Plane → Plane} (h : F =ᵐ[μ] G) :
    ⟪F, hq.toLp q⟫ = ∫ x, ⟪G x, q x⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hq.coeFn_toLp, h] with x a b
  rw [a, b]

private theorem inner_skewL_comm {μ : Measure Plane} {ψ : Plane → ℝ} (hψ : MemLp ψ ∞ μ)
    (a b : Lp Plane 2 μ) : ⟪skewL hψ a, b⟫ = -⟪skewL hψ b, a⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_skewL hψ a, coeFn_skewL hψ b] with x h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_left, inner_rot_comm, mul_neg]

/-- The class of the flux `ν a + ψ J b`. -/
private theorem coeFn_fluxLp {μ : Measure Plane} {ψ : Plane → ℝ} (hψ : MemLp ψ ∞ μ) (ν : ℝ)
    (a b : Lp Plane 2 μ) :
    ⇑(ν • a + skewL hψ b) =ᵐ[μ] fun x => ν • a x + ψ x • rot (b x) := by
  filter_upwards [Lp.coeFn_add (ν • a) (skewL hψ b), Lp.coeFn_smul ν a, coeFn_skewL hψ b]
    with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  rfl

/-- Lax-Milgram for a bounded coercive form on a Hilbert space. -/
private theorem exists_of_form {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (B : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ^ 2 ≤ B x x) (T : V →L[ℝ] ℝ) : ∃ v, ∀ y, B v y = T y := by
  have co : IsCoercive B := ⟨c, hc, fun x => by rw [mul_assoc, ← sq]; exact h x⟩
  refine ⟨co.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm T),
    fun y => ?_⟩
  rw [← co.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
    InnerProductSpace.toDual_symm_apply]

/-- The coupled system of (5.14) in abstract form: two Hilbert spaces with gradient maps into the
same space `F`, a skew operator `M` of `F`, and Poincaré inequalities. -/
private theorem exists_coupled {V W F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (g1 : V →L[ℝ] F) (g0 : W →L[ℝ] F)
    (M : F →L[ℝ] F) (hM : ∀ a b, ⟪M a, b⟫ = -⟪M b, a⟫) {ν K : ℝ} (hν : 0 < ν) (hK : 0 ≤ K)
    (P1 : ∀ x, ‖x‖ ^ 2 ≤ (K + 1) * ‖g1 x‖ ^ 2) (P0 : ∀ x, ‖x‖ ^ 2 ≤ (K + 1) * ‖g0 x‖ ^ 2)
    (t : F) : ∃ v w, (∀ y, ⟪ν • g1 v + M (g0 w), g1 y⟫ = ⟪t, g1 y⟫) ∧
      ∀ y, ⟪ν • g0 w + M (g1 v), g0 y⟫ = 0 := by
  let q1 : WithLp 2 (V × W) →L[ℝ] F := g1.comp (WithLp.fstL 2 ℝ V W)
  let q0 : WithLp 2 (V × W) →L[ℝ] F := g0.comp (WithLp.sndL 2 ℝ V W)
  let B : WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W) →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (ν • q1 + M.comp q0) q1 +
      (innerSL ℝ).bilinearComp (ν • q0 + M.comp q1) q0
  have hB : ∀ x y, B x y = ⟪ν • q1 x + M (q0 x), q1 y⟫ + ⟪ν • q0 x + M (q1 x), q0 y⟫ :=
    fun x y => rfl
  have coer : ∀ x, ν / (K + 1) * ‖x‖ ^ 2 ≤ B x x := fun x => by
    have hx : B x x = ν * (‖q1 x‖ ^ 2 + ‖q0 x‖ ^ 2) := by
      rw [hB, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hM (q0 x)]
      ring
    have n : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
    have a1 : q1 x = g1 x.fst := rfl
    have a0 : q0 x = g0 x.snd := rfl
    rw [hx, a1, a0, n, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (P1 x.fst) hν.le,
      mul_le_mul_of_nonneg_left (P0 x.snd) hν.le]
  obtain ⟨v, hv⟩ := exists_of_form B (div_pos hν (by positivity)) coer ((innerSL ℝ t).comp q1)
  refine ⟨v.fst, v.snd, fun y => ?_, fun y => ?_⟩
  · have h := hv (WithLp.toLp 2 (y, 0))
    have h1 : q1 (WithLp.toLp 2 (y, 0)) = g1 y := rfl
    have h0 : q0 (WithLp.toLp 2 (y, 0)) = 0 := map_zero g0
    have hT : (innerSL ℝ t).comp q1 (WithLp.toLp 2 (y, 0)) = ⟪t, g1 y⟫ := rfl
    rw [hB, hT, h1, h0, inner_zero_right, add_zero] at h
    exact h
  · have h := hv (WithLp.toLp 2 (0, y))
    have h1 : q1 (WithLp.toLp 2 (0, y)) = 0 := map_zero g1
    have h0 : q0 (WithLp.toLp 2 (0, y)) = g0 y := rfl
    have hT : (innerSL ℝ t).comp q1 (WithLp.toLp 2 (0, y)) = 0 := by
      change ⟪t, q1 (WithLp.toLp 2 (0, y))⟫ = 0
      rw [h1, inner_zero_right]
    rw [hB, hT, h1, h0, inner_zero_right, zero_add] at h
    exact h

end Spaces

open Spaces

namespace Spaces

private theorem sq_norm_real {μ : Measure Plane} (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  have h := norm_toLp_sq (Lp.memLp f)
  rw [Lp.toLp_coeFn] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

private theorem sq_norm_field {μ : Measure Plane} (f : Lp Plane 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := norm_toLp_sq (Lp.memLp f)
  rwa [Lp.toLp_coeFn] at h

private theorem poincare_norm {μ : Measure Plane} (f : Lp ℝ 2 μ) (g : Lp Plane 2 μ) {K : ℝ}
    (h : ∫ x, f x ^ 2 ∂μ ≤ K * ∫ x, ‖g x‖ ^ 2 ∂μ) : ‖f‖ ^ 2 + ‖g‖ ^ 2 ≤ (K + 1) * ‖g‖ ^ 2 := by
  rw [← sq_norm_real, ← sq_norm_field] at h
  linarith

private theorem exists_meanZero {S : Set Plane} [IsFiniteMeasure (volume.restrict S)]
    {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1 S u p) (h0 : ∫ x in S, u x = 0) :
    ∃ y : meanZeroSpace S,
      (y : WithLp 2 (Lp ℝ 2 (volume.restrict S) × Lp Plane 2 (volume.restrict S))).snd =
        h.gradMemLp.toLp p := by
  obtain ⟨F, hF⟩ : ∃ F : Lp ℝ 2 (volume.restrict S), F =ᵐ[volume.restrict S] u :=
    ⟨_, h.memLp.coeFn_toLp⟩
  have hG := h.gradMemLp.coeFn_toLp
  have h1 : IsH1 S F (h.gradMemLp.toLp p) := h.congr_ae hF.symm hG.symm
  have h2 : ∫ x in S, F x = 0 := (integral_congr_ae hF).trans h0
  exact ⟨⟨WithLp.toLp 2 (F, h.gradMemLp.toLp p), ⟨h1, h2⟩⟩, rfl⟩

private theorem meanZero_poincare {S : Set Plane} [IsFiniteMeasure (volume.restrict S)] {K : ℝ}
    (hP1 : ∀ u p, IsH1 S u p → ∫ x in S, u x = 0 → ∫ x in S, u x ^ 2 ≤ K * ∫ x in S, ‖p x‖ ^ 2)
    (x : meanZeroSpace S) : ‖x‖ ^ 2 ≤ (K + 1) *
      ‖(x : WithLp 2 (Lp ℝ 2 (volume.restrict S) × Lp Plane 2 (volume.restrict S))).snd‖ ^ 2 := by
  obtain ⟨y, hy⟩ := x
  have h := poincare_norm y.fst y.snd (hP1 _ _ hy.1 hy.2)
  rw [← WithLp.prod_norm_sq_eq_of_L2 y] at h
  exact h

private theorem h10_poincare {S : Set Plane} {K : ℝ}
    (hP0 : ∀ u p, IsH10 S u p → ∫ x in S, u x ^ 2 ≤ K * ∫ x in S, ‖p x‖ ^ 2)
    (x : Resolvent.H10Space S) :
    ‖x‖ ^ 2 ≤ (K + 1) * ‖Resolvent.H10Space.snd S x‖ ^ 2 := by
  have h := poincare_norm _ _ (hP0 _ _ (Resolvent.H10Space.isH10 x))
  rw [← Resolvent.H10Space.norm_sq x] at h
  exact h

/-- `H¹(S)` modulo constants as a Hilbert space with its gradient map. The space is hidden, which
keeps elaboration fast. -/
private theorem exists_meanZeroData {S : Set Plane} [IsFiniteMeasure (volume.restrict S)] {K : ℝ}
    (hP1 : ∀ u p, IsH1 S u p → ∫ x in S, u x = 0 → ∫ x in S, u x ^ 2 ≤ K * ∫ x in S, ‖p x‖ ^ 2) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
      (g1 : V →L[ℝ] Lp Plane 2 (volume.restrict S)),
      (∀ x, ‖x‖ ^ 2 ≤ (K + 1) * ‖g1 x‖ ^ 2) ∧ (∀ x, ∃ u, IsH1 S u (g1 x)) ∧
      ∀ u p (h : IsH1 S u p), ∫ x in S, u x = 0 → ∃ y, g1 y = h.gradMemLp.toLp p := by
  have : CompleteSpace (meanZeroSpace S) := (isClosed_meanZeroSpace S).completeSpace_coe
  refine ⟨meanZeroSpace S, inferInstance, inferInstance, this,
    (WithLp.sndL 2 ℝ _ _).comp (meanZeroSpace S).subtypeL, fun x => meanZero_poincare hP1 x,
    fun x => ⟨_, x.2.1⟩, fun u p h h0 => exists_meanZero h h0⟩

/-- The dual potential in a set on which both Poincaré inequalities hold. -/
private theorem exists_dual_of_poincare {S : Set Plane} [IsFiniteMeasure (volume.restrict S)]
    (hne : volume S ≠ 0) {ν K : ℝ} (hν : 0 < ν) (hK : 0 ≤ K) {ψ : Plane → ℝ}
    (hψ : MemLp ψ ∞ (volume.restrict S))
    (hP1 : ∀ u p, IsH1 S u p → ∫ x in S, u x = 0 → ∫ x in S, u x ^ 2 ≤ K * ∫ x in S, ‖p x‖ ^ 2)
    (hP0 : ∀ u p, IsH10 S u p → ∫ x in S, u x ^ 2 ≤ K * ∫ x in S, ‖p x‖ ^ 2) (e : Plane) :
    ∃ V pV w r, IsH1 S V pV ∧ IsH10 S w r ∧
      (∀ ζ q, IsH1 S ζ q →
        ∫ x in S, ⟪ν • pV x + ψ x • rot (r x), q x⟫ = ∫ x in S, ⟪e, q x⟫) ∧
      ∀ ζ q, IsH10 S ζ q → ∫ x in S, ⟪ν • r x + ψ x • rot (pV x), q x⟫ = 0 := by
  obtain ⟨W, _, _, _, g1, P1, mem1, lift1⟩ := exists_meanZeroData hP1
  have P0 : ∀ x : Resolvent.H10Space S, ‖x‖ ^ 2 ≤
      (K + 1) * ‖Resolvent.H10Space.snd S x‖ ^ 2 := fun x => h10_poincare hP0 x
  have hce : MemLp (fun _ : Plane => e) 2 (volume.restrict S) := memLp_const e
  obtain ⟨V1, w0, E1, E0⟩ := exists_coupled g1 (Resolvent.H10Space.snd S) (skewL hψ)
    (inner_skewL_comm hψ) hν hK P1 P0 (hce.toLp _)
  obtain ⟨V, hV⟩ := mem1 V1
  refine ⟨V, g1 V1, Resolvent.H10Space.fst S w0, Resolvent.H10Space.snd S w0, hV,
    Resolvent.H10Space.isH10 w0, fun ζ q hζ => ?_, fun ζ q hζ => ?_⟩
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ⨍ y in S, ζ y := ⟨_, rfl⟩
    have h0 : IsH1 S (fun x => ζ x - c) q := by
      have h := hζ.sub (IsH1.const c)
      rwa [sub_zero] at h
    have hmean : ∫ x in S, (ζ x - c) = 0 := by
      have : NeZero (volume.restrict S) := ⟨by simpa using hne⟩
      rw [hc]
      exact integral_sub_average _ ζ
    obtain ⟨y1, hy1⟩ := lift1 _ _ h0 hmean
    have h := inner_eq_inner_of_eq (E1 y1) hy1
    have l1 := inner_toLp_right _ h0.gradMemLp
      (coeFn_fluxLp hψ ν (g1 V1) (Resolvent.H10Space.snd S w0))
    have r1 := inner_toLp_right _ h0.gradMemLp hce.coeFn_toLp
    exact l1.symm.trans (h.trans r1)
  · have h := inner_eq_of_eq (E0 (Resolvent.H10Space.mk hζ)) (Resolvent.H10Space.snd_mk hζ)
    have l0 := inner_toLp_right _ hζ.gradMemLp
      (coeFn_fluxLp hψ ν (Resolvent.H10Space.snd S w0) (g1 V1))
    exact l0.symm.trans h

end Spaces

/-- The dual potential of (5.14). -/
theorem DualPotential.proof : DualPotential.Stmt := by
  intro z l hl ν hν ψ hψ e
  have hfin := isFiniteMeasure_openSquare z l
  obtain ⟨C, hC, hP⟩ := exists_poincare
  have hK : 0 ≤ C * l ^ 2 := by positivity
  refine exists_dual_of_poincare (volume_openSquare_ne_zero z hl) hν hK hψ
    (fun u p h h0 => ?_) (fun u p h => (hP z l hl u p).1 h) e
  have h1 := (hP z l hl u p).2 h
  have hav : ⨍ y in openSquare z l, u y = 0 := by
    rw [setAverage_eq, h0, smul_zero]
  simpa only [hav, sub_zero] using h1

end PlanarASD
