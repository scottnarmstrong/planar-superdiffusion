module

public import PlanarASD.Statements.Insertion.Sites
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PlanarASD.Proofs.Field.AssemblyStream
import PlanarASD.Proofs.Gauss.Kernels.PartField
import PlanarASD.Proofs.Insertion.AssemblyRareTools
import PlanarASD.Proofs.Insertion.NewLaw.Geometry
import PlanarASD.Proofs.Insertion.NewLaw.Paths

/-! # One ready site

The noise that is replaced contributes only to the disk, (10.8), §10.4, and the function `g_j`
of the proof of Lemma 10.8 satisfies the hypotheses of Lemma 10.7. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.NewLaw

/-- The replaced noise lies in the shells `l ≤ 1`. -/
theorem replacedNoise_subset {lam ρ₀ R : ℝ} {y : Plane} (h : lam * R ≤ 1) :
    replacedNoise lam ρ₀ y R ⊆ shells (Iic 0) := by
  intro p hp
  have h1 : (3 : ℝ) ^ p.1 ≤ 3 ^ (0 : ℤ) := by
    rw [zpow_zero]
    exact hp.1.trans h
  exact (zpow_le_zpow_iff_right₀ (by norm_num)).1 h1

/-- (10.8): the part `Y` vanishes outside the disk. -/
theorem part_eq_zero {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ)
    (hμ : IsScaleMeasure μ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {d : SiteData} (hd : d.Valid φ μ γ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : NoiseSpace μ → Ω → ℝ} (hW : IsIsonormal W P) {y : Plane} {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) {Y : Ω → C(Plane, ℝ)}
    (hY : IsFieldOf (partKernel (replacedNoise d.lam d.ρ₀ y R) (shellKernel γ φ)) W P Y) :
    ∀ᵐ ω ∂P, ∀ x, (2 - d.ρ₀ / 8) * R ≤ dist x y → Y ω x = 0 := by
  have hS : replacedNoise d.lam d.ρ₀ y R ⊆ shells (Iic 0) := replacedNoise_subset (by
    nlinarith [hd.lam_le])
  have hJ : MeasurableSet (shells (Iic 0)) := measurable_fst (measurableSet_Iic (a := (0 : ℤ)))
  obtain ⟨Ψ, hΨ⟩ := (PartFieldExists.proof φ μ hφ hμ Ω P W hW γ hγ _ hJ).2.2 0 Subset.rfl
  have h := (ShellRestriction.proof φ μ hμ γ d.A₀ hd.support Ω P W hW (Iic 0)
    (replacedNoise d.lam d.ρ₀ y R) Ψ Y hΨ (by rwa [inter_eq_right.2 hS])).2
    {x | (2 - d.ρ₀ / 8) * R ≤ dist x y} fun p hp _ x hx => ?_
  · exact h
  have h1 : d.A₀ * (3 : ℝ) ^ p.1 ≤ d.ρ₀ / 8 * R := by
    calc d.A₀ * (3 : ℝ) ^ p.1 ≤ d.A₀ * (d.lam * R) := mul_le_mul_of_nonneg_left hp.1 hd.A₀_pos.le
      _ = d.A₀ * d.lam * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd.lam_rho hR.le
  have h2 := dist_triangle x (physicalPoint p) y
  have h3 := Metric.mem_ball.1 hp.2
  have h4 : (2 - d.ρ₀ / 8) * R ≤ dist x y := hx
  rw [← dist_eq_norm]
  linarith

/-- Two disjoint disks have disjoint parts of the noise, proof of Lemma 10.8. -/
theorem replacedNoise_disjoint {lam ρ₀ R R' : ℝ} {y y' : Plane} (hρ : 0 < ρ₀) (hR : 0 < R)
    (hR' : 0 < R') (h : Disjoint (Metric.closedBall y (2 * R)) (Metric.closedBall y' (2 * R'))) :
    Disjoint (replacedNoise lam ρ₀ y R) (replacedNoise lam ρ₀ y' R') := by
  have key : ∀ (v : Plane) (s : ℝ), 0 < s →
      Metric.ball v ((2 - ρ₀ / 4) * s) ⊆ Metric.closedBall v (2 * s) := fun v s hs =>
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by nlinarith))
  exact disjoint_left.2 fun p hp hp' => disjoint_left.1 h (key y R hR hp.2) (key y' R' hR' hp'.2)

/-- A constant does not change the derivatives. -/
theorem smoothBound_add_const {M : ℝ} {g g' : Plane → ℝ} (h : HasSmoothBound M g) (c : ℝ)
    (hg : ∀ x, g' x = g x + c) : HasSmoothBound M g' := by
  obtain rfl : g' = fun x => g x + c := funext hg
  obtain ⟨⟨U, hU, hKU, hs⟩, hb⟩ := h
  have hf : fderiv ℝ (fun x => g x + c) = fderiv ℝ g := funext fun x => fderiv_add_const c
  refine ⟨⟨U, hU, hKU, hs.add contDiffOn_const⟩, fun x hx => ?_⟩
  refine le_trans (le_of_eq ?_) (hb x hx)
  rw [← norm_iteratedFDeriv_fderiv (n := 0), ← norm_iteratedFDeriv_fderiv (n := 1), hf,
    norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]

/-- The function `g_j` of the proof of Lemma 10.8 satisfies the hypotheses of Lemma 10.7. -/
theorem local_hyps {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {d : SiteData} (hd : d.Valid φ μ γ) {D : RareData} {Λ : Set Plane} {w L b : ℝ}
    {f Y : C(Plane, ℝ)} {i : Site} (hR : 0 < i.2.2) (h : IsReady d D Λ γ w L b f Y i)
    {q q' : Plane} (hq : HasAccess d D γ w b i.2.1 i.2.2 f q q') :
    let g := zoom γ i.2.1 i.2.2 (f - .const _ b) - zoom γ i.2.1 i.2.2 Y
    q ≠ q' ∧ (∀ x ∈ Metric.closedBall (0 : Plane) 2, |g x| ≤ 2 * d.M₀ + 2) ∧
      HasSmoothBound d.M₁ g ∧
      (∀ x ∈ Metric.closedBall 0 2 ∩ Metric.ball q d.ρ₀, 3 / 4 * d.ζ < g x) ∧
      ∀ x ∈ Metric.closedBall 0 2 ∩ Metric.ball q' d.ρ₀, g x < -(3 / 4 * d.ζ) := by
  intro g
  set y := i.2.1
  set R := i.2.2
  have hRγ : 0 < R ^ γ := by positivity
  have hinv : R ^ (-γ) * R ^ γ = 1 := by
    rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
  have hRn : 0 < R ^ (-γ) := by positivity
  have hg : ∀ x, g x = R ^ (-γ) * (f (y + R • x) - b) - zoom γ y R Y x := fun x => rfl
  have hζ := hd.zeta
  have hmem : ∀ x ∈ Metric.closedBall (0 : Plane) 2, y + R • x ∈ Metric.closedBall y (2 * R) :=
    fun x hx => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hx) hR.le
  have hmem' : ∀ v x : Plane, x ∈ Metric.ball v d.ρ₀ →
      y + R • x ∈ Metric.ball (y + R • v) (d.ρ₀ * R) := fun v x hx => by
    rw [mem_ball_iff_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hR.le, mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_iff_norm.1 hx) hR
  have hYs : ∀ x ∈ Metric.closedBall (0 : Plane) 2, |zoom γ y R Y x| ≤ d.ζ / 4 := h.typical.small
  have h1 : ∀ x ∈ Metric.closedBall 0 2 ∩ Metric.ball q d.ρ₀, 3 / 4 * d.ζ < g x := fun x hx => by
    have a1 := mul_lt_mul_of_pos_left (hq.above _ ⟨hmem x hx.1, hmem' q x hx.2⟩) hRn
    have a2 := (abs_le.1 (hYs x hx.1)).2
    have a3 : R ^ (-γ) * (d.ζ * R ^ γ) = d.ζ := by
      rw [mul_left_comm, hinv, mul_one]
    rw [a3] at a1
    rw [hg]
    linarith
  have h2 : ∀ x ∈ Metric.closedBall 0 2 ∩ Metric.ball q' d.ρ₀, g x < -(3 / 4 * d.ζ) :=
    fun x hx => by
      have a1 := mul_lt_mul_of_pos_left (hq.below _ ⟨hmem x hx.1, hmem' q' x hx.2⟩) hRn
      have a2 := (abs_le.1 (hYs x hx.1)).1
      have a3 : R ^ (-γ) * -(d.ζ * R ^ γ) = -d.ζ := by
        rw [mul_neg, mul_left_comm, hinv, mul_one]
      rw [a3] at a1
      rw [hg]
      linarith
  refine ⟨fun e => ?_, fun x hx => ?_, ?_, h1, h2⟩
  · have hq2 : q ∈ Metric.closedBall (0 : Plane) 2 :=
      mem_closedBall_zero_iff.2 (hd.net_norm q hq.mem.1).le
    have b1 := h1 q ⟨hq2, Metric.mem_ball_self hd.rho.1⟩
    have b2 := h2 q ⟨hq2, e ▸ Metric.mem_ball_self hd.rho.1⟩
    linarith [hζ.1]
  · have b1 := abs_sub_le_of_ready hγ hd.one_le_M₀ (by linarith [hζ.2]) hR h _ (hmem x hx)
    have b2 := mul_le_mul_of_nonneg_left b1 hRn.le
    have b3 : R ^ (-γ) * ((2 * d.M₀ + 1) * R ^ γ) = 2 * d.M₀ + 1 := by
      rw [mul_left_comm, hinv, mul_one]
    change R ^ (-γ) * |f (y + R • x) - b| ≤ R ^ (-γ) * ((2 * d.M₀ + 1) * R ^ γ) at b2
    have b5 : |R ^ (-γ) * (f (y + R • x) - b)| = R ^ (-γ) * |f (y + R • x) - b| := by
      rw [abs_mul, abs_of_pos hRn]
    rw [b3, ← b5] at b2
    rw [hg]
    have b4 := abs_sub (R ^ (-γ) * (f (y + R • x) - b)) (zoom γ y R Y x)
    linarith [hYs x hx, hζ.2]
  · refine smoothBound_add_const h.typical.smooth (R ^ (-γ) * (f y - b)) fun x => ?_
    rw [hg]
    simp only [Pi.sub_apply, rebase, ContinuousMap.coe_mk]
    ring

end PlanarASD.NewLaw
