module

public import PlanarASD.Statements.Counting.Dimension
public import PlanarASD.Proofs.Closing.Close3
public import PlanarASD.Proofs.Gauss.Kernels.FieldLaw
public import PlanarASD.Proofs.Counting.OneSquare.SmallBall
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Proof of `OneScale` (step `u.onescale`, "One scale", proof of Proposition 7.1), from
`StreamHolder`, `StreamInvariance`, `StreamSupport` and `FieldLaw`. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarASD

namespace OneSquare

/-- The number `a_i = 1 + i/(k+1)` of the proof of Proposition 7.1, for the index `i - 1`. -/
@[expose] noncomputable def alignNode (k : ℕ) (i : Fin k) : ℝ := 1 + (i + 1) / (k + 1)

theorem alignNode_pos (k : ℕ) (i : Fin k) : 0 < alignNode k i := by
  unfold alignNode; positivity

theorem alignNode_le_two (k : ℕ) (i : Fin k) : alignNode k i ≤ 2 := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ i.2.le
  have h2 : (((i : ℕ) : ℝ) + 1) / (k + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact h
  unfold alignNode; linarith

/-- The points of `ℒ_δ(y,s)` range over a compact set. -/
theorem isClosed_alignedLevel (k : ℕ) (δ : ℝ) (y : Plane) (s : ℝ) :
    IsClosed (alignedLevel k δ y s) := by
  set K : Set (Plane × (Fin k → Plane)) := {p | ‖p.1‖ = 1 ∧
    ∀ i, ‖p.2 i - (y + (alignNode k i * s) • p.1)‖ ≤ δ * s} with hK
  have hKc : IsCompact K := by
    have hcl : IsClosed K := by
      refine (isClosed_eq (by fun_prop) continuous_const).and ?_
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    refine Metric.isCompact_of_isClosed_isBounded hcl ?_
    refine ((Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).prod
      (Bornology.IsBounded.pi fun i : Fin k => Metric.isBounded_closedBall (x := y)
        (r := |alignNode k i * s| + |δ * s|))).subset fun p hp => ⟨?_, fun i _ => ?_⟩
    · rw [mem_closedBall_zero_iff]; exact hp.1.le
    · rw [mem_closedBall_iff_norm]
      have h1 := (hp.2 i).trans (le_abs_self _)
      have h2 : ‖(alignNode k i * s) • p.1‖ = |alignNode k i * s| := by
        rw [norm_smul, hp.1, mul_one, Real.norm_eq_abs]
      have e : p.2 i - y =
          (p.2 i - (y + (alignNode k i * s) • p.1)) + (alignNode k i * s) • p.1 := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set F : Set (C(Plane, ℝ) × K) := {q | ∀ i j, q.1 (q.2.1.2 i) = q.1 (q.2.1.2 j)} with hF
  have hFc : IsClosed F := by
    simp only [hF, ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_ <;>
      exact continuous_eval.comp (continuous_fst.prodMk (by fun_prop))
  have e : alignedLevel k δ y s = Prod.fst '' F := by
    ext f
    constructor
    · rintro ⟨e, x, he, hx, h⟩
      exact ⟨(f, ⟨(e, x), he, hx⟩), h, rfl⟩
    · rintro ⟨⟨g, p, hp⟩, h, rfl⟩
      exact ⟨p.1, p.2, hp.1, hp.2, h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ hFc

/-- Scaling: `ℒ_δ(y,s)` is `ℒ_δ(0,1)` for the rebased function. -/
theorem mem_alignedLevel_rebase {k : ℕ} {δ γ s : ℝ} (hs : 0 < s) (y : Plane) (f : C(Plane, ℝ)) :
    f ∈ alignedLevel k δ y s ↔ rebase γ y s f ∈ alignedLevel k δ 0 1 := by
  have hsγ : 0 < s ^ (-γ) := Real.rpow_pos_of_pos hs _
  have key : ∀ u v : Plane, (rebase γ y s f u = rebase γ y s f v) ↔
      f (y + s • u) = f (y + s • v) := by
    intro u v
    change s ^ (-γ) * (f (y + s • u) - f y) = s ^ (-γ) * (f (y + s • v) - f y) ↔ _
    rw [mul_right_inj' hsγ.ne', sub_left_inj]
  have hn : ∀ (x e : Plane) (a : ℝ),
      ‖(y + s • x) - (y + (a * s) • e)‖ = s * ‖x - a • e‖ := by
    intro x e a
    rw [add_sub_add_left_eq_sub, mul_comm a s, mul_smul, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hs.le]
  constructor
  · rintro ⟨e, x, he, hx, h⟩
    have hx' : ∀ i, y + s • (s⁻¹ • (x i - y)) = x i := fun i => by
      rw [smul_inv_smul₀ hs.ne', add_sub_cancel]
    refine ⟨e, fun i => s⁻¹ • (x i - y), he, fun i => ?_, fun i j => ?_⟩
    · have h1 := hx i
      rw [← hx' i] at h1
      change ‖_ - (y + (alignNode k i * s) • e)‖ ≤ δ * s at h1
      rw [hn, mul_comm δ] at h1
      change ‖_ - (0 + (alignNode k i * 1) • e)‖ ≤ δ * 1
      rw [zero_add, mul_one, mul_one]
      exact le_of_mul_le_mul_left h1 hs
    · rw [key, hx', hx']
      exact h i j
  · rintro ⟨e, x, he, hx, h⟩
    refine ⟨e, fun i => y + s • x i, he, fun i => ?_, fun i j => (key _ _).1 (h i j)⟩
    have h1 := hx i
    change ‖_ - (0 + (alignNode k i * 1) • e)‖ ≤ δ * 1 at h1
    rw [zero_add, mul_one, mul_one] at h1
    change ‖_ - (y + (alignNode k i * s) • e)‖ ≤ δ * s
    rw [hn, mul_comm δ]
    exact mul_le_mul_of_nonneg_left h1 hs.le

theorem alignedLevel_mono {k : ℕ} {δ δ' : ℝ} (h : δ ≤ δ') :
    alignedLevel k δ 0 1 ⊆ alignedLevel k δ' 0 1 := by
  rintro f ⟨e, x, he, hx, hf⟩
  exact ⟨e, x, he, fun i => (hx i).trans (mul_le_mul_of_nonneg_right h zero_le_one), hf⟩

/-- The limit event: `ψ` takes one value at the points `a_i e`. -/
@[expose] def alignedLimit (k : ℕ) : Set C(Plane, ℝ) :=
  {f | ∃ e : Plane, ‖e‖ = 1 ∧ ∀ i j : Fin k, f (alignNode k i • e) = f (alignNode k j • e)}

/-- "By compactness and the continuity of `ψ`", proof of Proposition 7.1. -/
theorem iInter_alignedLevel_subset (k : ℕ) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ⋂ n, alignedLevel k (δ n) 0 1 ⊆ alignedLimit k := by
  intro f hf
  have h := fun n => mem_iInter.1 hf n
  choose e x he hx hfx using h
  obtain ⟨a, ha, σ, hσ, hlim⟩ := (isCompact_sphere (0 : Plane) 1).tendsto_subseq
    (x := e) fun n => by rw [mem_sphere_zero_iff_norm]; exact he n
  refine ⟨a, mem_sphere_zero_iff_norm.1 ha, fun i j => ?_⟩
  have hxl : ∀ i, Tendsto (fun n => x (σ n) i) atTop (𝓝 (alignNode k i • a)) := by
    intro i
    have h1 : Tendsto (fun n => x (σ n) i - alignNode k i • e (σ n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (hδ.comp hσ.tendsto_atTop)
      have h2 := hx (σ n) i
      change ‖_ - (0 + (alignNode k i * 1) • e (σ n))‖ ≤ δ (σ n) * 1 at h2
      rwa [zero_add, mul_one, mul_one] at h2
    have h3 := h1.add (hlim.const_smul (alignNode k i))
    rw [zero_add] at h3
    exact h3.congr fun n => sub_add_cancel _ _
  have h1 := (f.continuous.tendsto _).comp (hxl i)
  have h2 := (f.continuous.tendsto _).comp (hxl j)
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hfx (σ n) j i))

/-- The point of the unit circle with the angle `θ`. -/
noncomputable def circlePt (θ : ℝ) : Plane := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem norm_circlePt (θ : ℝ) : ‖circlePt θ‖ = 1 := by
  simp [circlePt, EuclideanSpace.norm_eq, Fin.sum_univ_two, sq_abs, Real.cos_sq_add_sin_sq]

theorem norm_circlePt_sub_le (θ θ' : ℝ) : ‖circlePt θ - circlePt θ'‖ ≤ |θ - θ'| := by
  have h : ‖circlePt θ - circlePt θ'‖ ^ 2 ≤ (θ - θ') ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [circlePt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ - θ')
    have h2 := Real.cos_sub θ θ'
    nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq θ']
  have := abs_le_of_sq_le_sq' (abs_nonneg (θ - θ') |> fun _ =>
    (show ‖circlePt θ - circlePt θ'‖ ^ 2 ≤ |θ - θ'| ^ 2 by rwa [sq_abs])) (abs_nonneg _)
  exact this.2

/-- A net of at most `9/ε` points of the unit circle with the mesh `ε`. -/
theorem exists_circle_net {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ T : Finset Plane,
    (∀ e ∈ T, ‖e‖ = 1) ∧ (T.card : ℝ) ≤ 9 / ε ∧ ∀ e : Plane, ‖e‖ = 1 → ∃ e' ∈ T, ‖e - e'‖ ≤ ε := by
  classical
  set N : ℕ := ⌊2 * Real.pi / ε⌋₊ + 1 with hN
  refine ⟨(Finset.range N).image fun j : ℕ => circlePt (-Real.pi + j * ε), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
    exact norm_circlePt _
  · refine (Nat.cast_le.2 (Finset.card_image_le.trans_eq (Finset.card_range N))).trans ?_
    have h1 := Nat.floor_le (show 0 ≤ 2 * Real.pi / ε by positivity)
    rw [hN, Nat.cast_add, Nat.cast_one, le_div_iff₀ hε]
    rw [le_div_iff₀ hε] at h1
    have := Real.pi_le_four
    nlinarith [Real.pi_pos]
  · intro e he
    set w : ℂ := ⟨e 0, e 1⟩ with hw
    have hw1 : ‖w‖ = 1 := by
      rw [← he, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    set θ := Complex.arg w with hθ
    have he' : e = circlePt θ := by
      have hw0 : w ≠ 0 := by rw [← norm_pos_iff, hw1]; exact one_pos
      have hc : Real.cos θ = e 0 := by rw [hθ, Complex.cos_arg hw0, hw1, div_one]
      have hs : Real.sin θ = e 1 := by rw [hθ, Complex.sin_arg, hw1, div_one]
      ext i
      fin_cases i <;> simp [circlePt, hc, hs]
    have hθ1 := Complex.neg_pi_lt_arg w
    have hθ2 := Complex.arg_le_pi w
    set j : ℕ := ⌊(θ + Real.pi) / ε⌋₊ with hj
    have h0 : 0 ≤ (θ + Real.pi) / ε := div_nonneg (by linarith) hε.le
    have hj1 := Nat.floor_le h0
    have hj2 := Nat.lt_floor_add_one ((θ + Real.pi) / ε)
    rw [← hj, le_div_iff₀ hε] at hj1
    rw [← hj, div_lt_iff₀ hε] at hj2
    refine ⟨circlePt (-Real.pi + j * ε), Finset.mem_image.2 ⟨j, Finset.mem_range.2 ?_, rfl⟩, ?_⟩
    · rw [hN, Nat.lt_succ_iff, hj]
      exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hε.le)
    · rw [he']
      refine (norm_circlePt_sub_le _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)

/-- A smooth function with compact support and prescribed values at the points `a_i e` of the
first axis. -/
theorem exists_bumps (k : ℕ) (w : Fin k → ℝ) : ∃ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    HasCompactSupport F ∧ ∀ j, F (alignNode k j • circlePt 0) = w j := by
  have hr : (0 : ℝ) < 1 / (2 * (k + 1)) := by positivity
  set B : (i : Fin k) → ContDiffBump (alignNode k i • circlePt 0) := fun _ =>
    ⟨1 / (2 * (k + 1)) / 2, 1 / (2 * (k + 1)), by positivity, half_lt_self hr⟩ with hB
  refine ⟨fun x => ∑ i, w i * B i x, ?_, ?_, fun j => ?_⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul (B i).contDiff
  · have : HasCompactSupport (∑ i, fun x => w i * B i x) :=
      HasCompactSupport.finset_sum fun i _ => (B i).hasCompactSupport.mul_left
    convert this using 1
    funext x
    rw [Finset.sum_apply]
  · change ∑ i, w i * B i (alignNode k j • circlePt 0) = w j
    rw [Finset.sum_eq_single j]
    · rw [(B j).one_of_mem_closedBall (Metric.mem_closedBall_self (B j).rIn_pos.le), mul_one]
    · intro i _ hij
      rw [(B i).zero_of_le_dist, mul_zero]
      change 1 / (2 * (k + 1)) ≤ dist (alignNode k j • circlePt 0) (alignNode k i • circlePt 0)
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_circlePt, mul_one, Real.norm_eq_abs]
      have h1 : alignNode k j - alignNode k i = (((j : ℕ) : ℝ) - (i : ℕ)) / (k + 1) := by
        unfold alignNode; ring
      have h2 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (i : ℕ)| := by
        have h3 : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
        have h4 : (1 : ℤ) ≤ |((j : ℕ) : ℤ) - (i : ℕ)| := Int.one_le_abs (by omega)
        exact_mod_cast h4
      rw [h1, abs_div, abs_of_pos (show (0 : ℝ) < k + 1 by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * (k + 1) by positivity)
      have : (0 : ℝ) ≤ k + 1 := by positivity
      linarith
    · exact fun h => absurd (Finset.mem_univ j) h

/-- "The claim" of the proof of Proposition 7.1: the limit event has probability zero. -/
theorem measure_alignedLimit {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ)
    (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 < n * γ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : Ω → C(Plane, ℝ)}
    (hψ : IsStream φ μ γ P ψ) : P {ω | ψ ω ∈ alignedLimit (n + 1)} = 0 := by
  have hψ' := hψ
  obtain ⟨W, hW, hF⟩ := hψ'
  have hn0 : (0 : ℝ) < n := by
    have h : (0 : ℝ) < n * γ := by linarith
    exact pos_of_mul_pos_left h hγ.1.le
  set p : Fin (n + 1) → Plane := fun i => alignNode (n + 1) i • circlePt 0 with hp
  choose g _ hg using fun i => hF.eval (p i)
  have hae : ∀ᵐ ω ∂P, ∀ i, ψ ω (p i) = W (g i) ω := ae_all_iff.2 hg
  -- the increments at the points of the first axis are not degenerate
  have hli : LinearIndependent ℝ fun i : Fin n => g i.succ - g 0 := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    by_contra! hne
    obtain ⟨i₀, hi₀⟩ := hne
    set S2 := ∑ i, c i ^ 2 with hS2
    set S1 := ∑ i, |c i| with hS1
    have hS20 : 0 < S2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨i₀, Finset.mem_univ _, by positivity⟩
    have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun i _ => abs_nonneg _
    set δ := S2 / (4 * S1 + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨F, hF1, hF2, hF3⟩ := exists_bumps (n + 1) (Fin.cons 0 c)
    have hpos := StreamSupport.proof φ μ hφ hμ γ hγ Ω P ψ hψ F hF1 hF2 2 δ hδ0
    have hzero : ∀ᵐ ω ∂P, ∑ i, c i * (ψ ω (p i.succ) - ψ ω (p 0)) = 0 := by
      have h1 := ae_sum_eq_zero hW (Sum.elim c fun i => -c i)
        (Sum.elim (fun i : Fin n => g i.succ) fun _ => g 0) (by
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib,
            ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← smul_sub]
          exact hc)
      filter_upwards [h1, hae] with ω hω hω'
      rw [Fintype.sum_sum_type] at hω
      simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
        ← Finset.sum_sub_distrib, ← mul_sub] at hω
      simpa only [hω'] using hω
    have hmem : ∀ i, p i ∈ Metric.closedBall (0 : Plane) 2 := fun i => by
      rw [mem_closedBall_zero_iff, hp, norm_smul, norm_circlePt, mul_one,
        Real.norm_of_nonneg (alignNode_pos _ _).le]
      exact alignNode_le_two _ _
    refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hzero] with ω hω hmω
    have h2 : ∀ i : Fin n, c i ^ 2 - 2 * δ * |c i| ≤ c i * (ψ ω (p i.succ) - ψ ω (p 0)) := by
      intro i
      have a := hmω (p i.succ) (hmem _)
      have b := hmω (p 0) (hmem _)
      have a' : F (p i.succ) = c i := (hF3 i.succ).trans (Fin.cons_succ _ _ _)
      have b' : F (p 0) = 0 := (hF3 0).trans (Fin.cons_zero _ _)
      rw [a'] at a
      rw [b', sub_zero] at b
      set e := ψ ω (p i.succ) - ψ ω (p 0) - c i with he
      have hb : |e| ≤ 2 * δ := by
        have h3 := abs_sub_le (ψ ω (p i.succ) - c i + F 0) 0 (ψ ω (p 0) + F 0)
        rw [sub_zero, zero_sub, abs_neg] at h3
        have e' : e = (ψ ω (p i.succ) - c i + F 0) - (ψ ω (p 0) + F 0) := by rw [he]; ring
        rw [e']
        linarith
      have h4 : |c i * e| ≤ |c i| * (2 * δ) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      have h5 := (abs_le.1 h4).1
      have e2 : c i * (ψ ω (p i.succ) - ψ ω (p 0)) = c i ^ 2 + c i * e := by rw [he]; ring
      rw [e2]
      linarith
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    rw [hω, Finset.sum_sub_distrib, ← hS2, ← Finset.mul_sum, ← hS1] at h3
    have h4 : δ * (4 * S1 + 1) = S2 := by rw [hδ]; field_simp
    have h5 : 0 ≤ δ * S1 := mul_nonneg hδ0.le hS10
    linarith
  obtain ⟨C, hC, hball⟩ := exists_smallBall hW g hli
  -- the Hölder bound
  set β : ℝ := ((n : ℝ)⁻¹ + γ) / 2 with hβ
  have hinv : (n : ℝ)⁻¹ < γ := by
    rw [inv_lt_iff_one_lt_mul₀' hn0]; exact hn
  have hβ1 : (n : ℝ)⁻¹ < β := by rw [hβ]; linarith
  have hβ2 : β < γ := by rw [hβ]; linarith
  have hβ0 : 0 < β := lt_trans (by positivity) hβ1
  have hnβ : 1 < n * β := by
    have := mul_lt_mul_of_pos_left hβ1 hn0
    rwa [mul_inv_cancel₀ hn0.ne'] at this
  set b₀ := min (min ((n : ℝ)⁻¹) (γ - β)) (1 - γ) with hb₀
  have hb₀0 : 0 < b₀ := lt_min (lt_min (by positivity) (by linarith)) (by linarith [hγ.2])
  obtain ⟨c, C', -, hH⟩ := StreamHolder.proof φ μ hφ hμ b₀ hb₀0
  have h1 : b₀ ≤ (n : ℝ)⁻¹ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : b₀ ≤ γ - β := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : b₀ ≤ 1 - γ := min_le_right _ _
  obtain ⟨N, hN, hH1, -⟩ := hH β γ (by linarith) (by linarith) (by linarith) Ω P ψ hψ 0 2
    two_pos
  set A : ℝ := (2 : ℝ) ^ (γ - β) with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos two_pos _
  -- for each bound `M` of the random number
  have hM : ∀ M : ℕ, P {ω | ψ ω ∈ alignedLimit (n + 1)} ≤ P {ω | (M : ℝ) < N ω} := by
    intro M
    set D : ℝ := 2 * (M * A) * 2 ^ β with hD
    have hD0 : 0 ≤ D := by positivity
    have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → P {ω | ψ ω ∈ alignedLimit (n + 1)} ≤
        P {ω | (M : ℝ) < N ω} + ENNReal.ofReal (9 * C * D ^ n * ε ^ (n * β - 1)) := by
      intro ε hε hε1
      obtain ⟨T, hT1, hT2, hT3⟩ := exists_circle_net hε hε1
      set η : ℝ := D * ε ^ β with hη
      have hη0 : 0 ≤ η := mul_nonneg hD0 (Real.rpow_nonneg hε.le _)
      set G : Plane → Set Ω := fun e =>
        {ω | ∀ i : Fin n, |ψ ω (alignNode (n + 1) i.succ • e) -
          ψ ω (alignNode (n + 1) 0 • e)| ≤ η} with hG
      have hPG : ∀ e ∈ T, P (G e) ≤ ENNReal.ofReal (C * η ^ n) := by
        intro e he
        have hnorm : ‖circlePt 0‖ = ‖e‖ := by rw [norm_circlePt, hT1 e he]
        set U := (ℝ ∙ (circlePt 0 - e))ᗮ.reflection with hU
        have hUe : U (circlePt 0) = e := Submodule.reflection_sub hnorm
        set R : C(Plane, ℝ) → C(Plane, ℝ) := fun f =>
          f.comp (U.toContinuousLinearEquiv : C(Plane, Plane)) with hR
        have hRm : Measurable R :=
          (ContinuousMap.continuous_precomp
            (U.toContinuousLinearEquiv : C(Plane, Plane))).measurable
        set Q : Set C(Plane, ℝ) := {f | ∀ i : Fin n, |f (p i.succ) - f (p 0)| ≤ η} with hQ
        have hQm : MeasurableSet Q := by
          have hcl : IsClosed Q := by
            simp only [hQ, ofPred_forall]
            exact isClosed_iInter fun i => isClosed_le
              (((continuous_eval_const _).sub (continuous_eval_const _)).abs) continuous_const
          exact hcl.measurableSet
        have hlaw := (StreamInvariance.proof φ μ hφ hμ γ hγ Ω P ψ hψ).2.2.1 U
        have e1 : G e = ψ ⁻¹' (R ⁻¹' Q) := by
          ext ω
          refine forall_congr' fun i => ?_
          have h4 : ∀ a : ℝ, U (a • circlePt 0) = a • e := fun a => by rw [map_smul, hUe]
          change _ ↔ |ψ ω (U (p i.succ)) - ψ ω (U (p 0))| ≤ η
          simp only [hp, h4]
        have e2 : P (G e) = P (ψ ⁻¹' Q) := by
          rw [e1, ← Measure.map_apply hF.measurable (hRm hQm), ← Measure.map_apply hRm hQm,
            Measure.map_map hRm hF.measurable, ← Measure.map_apply hF.measurable hQm]
          exact congrArg (fun m : Measure C(Plane, ℝ) => m Q) hlaw
        rw [e2]
        refine le_trans (measure_mono_ae ?_) (hball η hη0)
        filter_upwards [hae] with ω hω (h4 : ∀ i : Fin n, |ψ ω (p i.succ) - ψ ω (p 0)| ≤ η) i
        rw [← hω, ← hω]
        exact h4 i
      have hsub : {ω | ψ ω ∈ alignedLimit (n + 1)} ≤ᵐ[P]
          ({ω | (M : ℝ) < N ω} ∪ ⋃ e ∈ T, G e : Set Ω) := by
        filter_upwards [hH1] with ω hω (hL : ψ ω ∈ alignedLimit (n + 1))
        change ω ∈ ({ω | (M : ℝ) < N ω} ∪ ⋃ e ∈ T, G e : Set Ω)
        rcases lt_or_ge (M : ℝ) (N ω) with hNM | hNM
        · exact Or.inl hNM
        refine Or.inr ?_
        obtain ⟨e, he, heq⟩ := hL
        obtain ⟨e', he'T, hee'⟩ := hT3 e he
        refine mem_iUnion₂.2 ⟨e', he'T, fun i => ?_⟩
        have hmem : ∀ (j : Fin (n + 1)) (v : Plane), ‖v‖ = 1 →
            alignNode (n + 1) j • v ∈ Metric.closedBall (0 : Plane) 2 := fun j v hv => by
          rw [mem_closedBall_zero_iff, norm_smul, hv, mul_one,
            Real.norm_of_nonneg (alignNode_pos _ _).le]
          exact alignNode_le_two _ _
        have hinc : ∀ j : Fin (n + 1), |ψ ω (alignNode (n + 1) j • e') -
            ψ ω (alignNode (n + 1) j • e)| ≤ M * A * (2 * ε) ^ β := by
          intro j
          refine (hω _ (hmem j e' (hT1 e' he'T)) _ (hmem j e he)).trans ?_
          have h5 : ‖alignNode (n + 1) j • e' - alignNode (n + 1) j • e‖ ≤ 2 * ε := by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg (alignNode_pos _ _).le,
              norm_sub_rev]
            exact mul_le_mul (alignNode_le_two _ _) hee' (norm_nonneg _) zero_le_two
          exact mul_le_mul (mul_le_mul_of_nonneg_right hNM hA0.le)
            (Real.rpow_le_rpow (norm_nonneg _) h5 hβ0.le) (Real.rpow_nonneg (norm_nonneg _) _)
            (by positivity)
        have h6 := hinc i.succ
        have h7 := hinc 0
        rw [abs_sub_comm] at h7
        rw [heq i.succ 0] at h6
        refine (abs_sub_le _ (ψ ω (alignNode (n + 1) 0 • e)) _).trans ?_
        refine (add_le_add h6 h7).trans (le_of_eq ?_)
        rw [hη, hD, Real.mul_rpow zero_le_two hε.le]
        ring
      refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl ?_))
      refine (measure_biUnion_finset_le T G).trans ?_
      refine (Finset.sum_le_sum hPG).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : η ^ n = D ^ n * (ε ^ (n * β - 1) * ε) := by
        rw [hη, mul_pow, ← Real.rpow_natCast (ε ^ β), ← Real.rpow_mul hε.le]
        conv_rhs => arg 2; arg 2; rw [← Real.rpow_one ε]
        rw [← Real.rpow_add hε, mul_comm β]
        congr 2
        ring
      refine (mul_le_mul_of_nonneg_right hT2 (mul_nonneg hC (pow_nonneg hη0 _))).trans
        (le_of_eq ?_)
      rw [h8]
      field_simp
    have hlim : Tendsto (fun ε : ℝ => P {ω | (M : ℝ) < N ω} +
        ENNReal.ofReal (9 * C * D ^ n * ε ^ (n * β - 1))) (𝓝[>] 0)
        (𝓝 (P {ω | (M : ℝ) < N ω} + 0)) := by
      refine tendsto_const_nhds.add ?_
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h9 : Tendsto (fun ε : ℝ => ε ^ (n * β - 1)) (𝓝[>] 0) (𝓝 0) := by
        have h10 := (Real.continuousAt_rpow_const 0 (n * β - 1) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith : (n : ℝ) * β - 1 ≠ 0)] at h10
        exact h10.mono_left nhdsWithin_le_nhds
      simpa using h9.const_mul (9 * C * D ^ n)
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    exact hbound ε hε.1 hε.2
  have hNlim : Tendsto (fun M : ℕ => P {ω | (M : ℝ) < N ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := fun M : ℕ => {ω | (M : ℝ) < N ω})
      (fun M => (measurableSet_lt measurable_const hN).nullMeasurableSet)
      (fun a b hab ω (h : (b : ℝ) < N ω) => lt_of_le_of_lt (Nat.cast_le.2 hab) h)
      ⟨0, measure_ne_top _ _⟩
    have e : ⋂ M : ℕ, {ω | (M : ℝ) < N ω} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨M, hM'⟩ := exists_nat_ge (N ω)
      exact absurd (mem_iInter.1 hω M) (not_lt.2 hM')
    rwa [e, measure_empty] at h
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hNlim hM)

end OneSquare

open OneSquare

/-- "One scale", proof of Proposition 7.1. -/
theorem OneScale.proof : OneScale.Stmt := by
  intro φ μ _ hφ hμ γ hγ k hk ε hε
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := by
    rcases k with _ | n
    · exfalso
      rw [Nat.cast_zero] at hk
      linarith [hγ.1]
    · exact ⟨n, rfl⟩
  have hn : 1 < (n : ℝ) * γ := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hk
    exact hk
  set δ : ℕ → ℝ := fun m => 1 / (m + (n + 1 : ℕ) + 2) with hδ
  have hδ0 : ∀ m, 0 < δ m := fun m => by positivity
  have hδk : ∀ m, δ m < 1 / ((n + 1 : ℕ) + 1) := fun m => by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  -- one stream is enough, since the law is the same for all of them
  have key : ∃ m, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ →
        P {ω | ψ ω ∈ alignedLevel (n + 1) (δ m) 0 1} ≤ ENNReal.ofReal ε := by
    by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (ψ : Ω → C(Plane, ℝ)), IsProbabilityMeasure P ∧ IsStream φ μ γ P ψ
    · obtain ⟨Ω₀, _, P₀, ψ₀, _, h₀⟩ := hex
      have h₀' := h₀
      obtain ⟨W₀, hW₀, hF₀⟩ := h₀'
      have hlim : Tendsto (fun m => P₀ {ω | ψ₀ ω ∈ alignedLevel (n + 1) (δ m) 0 1}) atTop
          (𝓝 (P₀ (⋂ m, {ω | ψ₀ ω ∈ alignedLevel (n + 1) (δ m) 0 1}))) := by
        refine tendsto_measure_iInter_atTop (fun m => (hF₀.measurable
          (isClosed_alignedLevel _ _ _ _).measurableSet).nullMeasurableSet) (fun a b hab => ?_)
          ⟨0, measure_ne_top _ _⟩
        refine preimage_mono (alignedLevel_mono ?_)
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
        linarith
      have hzero : P₀ (⋂ m, {ω | ψ₀ ω ∈ alignedLevel (n + 1) (δ m) 0 1}) = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (measure_alignedLimit hφ hμ hγ hn h₀)
        have hδt : Tendsto δ atTop (𝓝 0) := by
          have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h2 := h1.comp (tendsto_add_atTop_nat (n + 2))
          refine h2.congr fun m => ?_
          simp only [hδ, Function.comp_apply]
          push_cast
          ring
        refine iInter_alignedLevel_subset (n + 1) hδt ?_
        rw [mem_iInter] at hω ⊢
        exact hω
      rw [hzero] at hlim
      obtain ⟨m, hm⟩ := (hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
      refine ⟨m, fun Ω _ P _ ψ hψ => ?_⟩
      obtain ⟨W, hW, hF⟩ := hψ
      have hlaw : P.map ψ = P₀.map ψ₀ :=
        FieldLaw.proof μ Ω Ω₀ P P₀ W W₀ hW hW₀ _ _ ψ ψ₀ hF hF₀ fun _ _ => rfl
      have hm' := (isClosed_alignedLevel (n + 1) (δ m) 0 1).measurableSet
      have e : P {ω | ψ ω ∈ alignedLevel (n + 1) (δ m) 0 1} =
          P₀ {ω | ψ₀ ω ∈ alignedLevel (n + 1) (δ m) 0 1} := by
        have h1 := Measure.map_apply (μ := P) hF.measurable hm'
        have h2 := Measure.map_apply (μ := P₀) hF₀.measurable hm'
        rw [hlaw] at h1
        exact h1.symm.trans h2
      rw [e]
      exact hm
    · exact ⟨0, fun Ω _ P _ ψ hψ => absurd ⟨Ω, _, P, ψ, ‹_›, hψ⟩ hex⟩
  obtain ⟨m, hm⟩ := key
  refine ⟨δ m, ⟨hδ0 m, hδk m⟩, fun Ω _ P _ ψ hψ y s hs => ?_⟩
  have hs0 : 0 < s := by obtain ⟨j, rfl⟩ := hs; positivity
  have hmeas := (isClosed_alignedLevel (n + 1) (δ m) y s).measurableSet
  refine ⟨hmeas, ?_⟩
  have h01 := (isClosed_alignedLevel (n + 1) (δ m) 0 1).measurableSet
  have hψm : Measurable ψ := by
    obtain ⟨W, -, hF⟩ := hψ
    exact hF.measurable
  obtain ⟨j, hj⟩ := hs
  have hlaw := (StreamInvariance.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 y j
  rw [← hj] at hlaw
  have hrm : Measurable (rebase γ y s) := by
    refine Continuous.measurable ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : C(Plane, ℝ) × Plane =>
      s ^ (-γ) * (q.1 (y + s • q.2) - q.1 y)
    refine continuous_const.mul ((continuous_eval.comp
      (continuous_fst.prodMk (continuous_const.add (continuous_snd.const_smul s)))).sub ?_)
    exact continuous_eval.comp (continuous_fst.prodMk continuous_const)
  have e : P {ω | ψ ω ∈ alignedLevel (n + 1) (δ m) y s} =
      P {ω | ψ ω ∈ alignedLevel (n + 1) (δ m) 0 1} := by
    have e1 : {ω | ψ ω ∈ alignedLevel (n + 1) (δ m) y s} =
        (fun ω => rebase γ y s (ψ ω)) ⁻¹' alignedLevel (n + 1) (δ m) 0 1 := by
      ext ω
      exact mem_alignedLevel_rebase hs0 y (ψ ω)
    rw [e1, ← Measure.map_apply (f := fun ω => rebase γ y s (ψ ω)) (hrm.comp hψm) h01, hlaw,
      Measure.map_apply hψm h01]
    rfl
  rw [e]
  exact hm Ω P ψ hψ

end PlanarASD
