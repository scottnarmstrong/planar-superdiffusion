module

public import PlanarASD.Statements.Borderline.Amplitude
import PlanarASD.Proofs.Borderline.AssemblyRetained
import PlanarASD.Proofs.Borderline.AssemblySolution
import PlanarASD.Proofs.Borderline.Cells.AmplitudeCover
import PlanarASD.Proofs.Borderline.Cells.AmplitudeStep
import PlanarASD.Proofs.Borderline.Cells.Skew
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.PDE.Resolvent.Basic
import PlanarASD.Proofs.PDE.Spaces.Basic
import PlanarASD.Proofs.PDE.Spaces.Equations

/-! # The expansion in the amplitude

Proof of `AmplitudeExpansion` (proof of Lemma 11.4). The functions `w_m` are solutions of (11.12);
the bounds are iterated. The partial sums of the series are compared with `u[f + t H_Q]` directly:
the differences satisfy the same recursion as the functions `w_m`, with the factor `t`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

open InverseAsm BCells

variable {N : ℕ} {ν : ℝ} {f : C(Plane, ℝ)} {σ : ℝ} {c : Fin N → Plane} {s : ℝ}
  {h : Plane → ℝ} {hi : Fin N → Plane → ℝ} {A a : ℝ}

/-- The solution of (11.12), proof of Lemma 11.4. -/
private theorem exists_next (H : IsCover ringDomain ν f σ c s h hi A a) (hν : 0 < ν)
    {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH1 ringDomain w r) :
    ∃ w' r', IsH10 ringDomain w' r' ∧ IsNext ringDomain ν f h r' r := by
  obtain ⟨B, hB⟩ := H.h_bdd
  have hr := memLp_rot hw.gradMemLp
  have hg : MemLp (fun x => -(h x • rot (r x))) 2 (volume.restrict ringDomain) := by
    refine MemLp.neg (hr.of_le_mul (c := B)
      (H.smooth.continuous.aestronglyMeasurable.smul hr.aestronglyMeasurable)
      (.of_forall fun x => ?_))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  obtain ⟨u, p, h1, -, h3, -⟩ := DirichletProblem.proof ringDomain isOpen_ringDomain
    isBounded_ringDomain ν hν (fun x => -f x) (memLp_top_ring_neg f) (fun _ => 0) (fun _ => 0)
    Resolvent.isH10_zero.toIsH1 (fun _ => 0) _ MemLp.zero' hg
  refine ⟨u, p, h1.congr_ae (.of_forall fun x => by simp) (.of_forall fun x => by simp),
    fun v φ hφ => ?_⟩
  rw [h3 v φ hφ]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [zero_mul, inner_neg_left, real_inner_smul_left]
  ring

/-- The expansion of `u[f + t H_Q]` in powers of `t`, proof of Lemma 11.4. -/
theorem AmplitudeExpansion.proof : AmplitudeExpansion.Stmt := by
  intro γ hγ χ N b hχ
  obtain ⟨G, hG, hcov⟩ := exists_isCover (γ := γ) hχ
  set σ := cellExponent γ with hσdef
  have hσ : σ ∈ Ioo (0 : ℝ) (1 / 2) := by
    rw [hσdef, cellExponent]
    exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  obtain ⟨C, hC, hS⟩ := CellNormSkew.proof σ hσ
  have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
  refine ⟨(N * (N + 2) + 2) * (C * G), by positivity, fun K M hK hM j k hQ ν hν f hf u p hu => ?_⟩
  obtain ⟨hi, H⟩ := hcov K M hK hM j k hQ ν f hf
  have hl := depthLen_pos j
  set l := depthLen j with hldef
  set a := M * l ^ (-(γ / 2)) with ha
  set A := K * l ^ γ * G with hA
  set h : Plane → ℝ := ⇑(ringBump γ χ K j k) with hh
  set c := coverCentre b j k with hc
  set ρ := (N * (N + 2) + 2) * (C * G) * K * M ^ 2 with hρ
  have a0 : 0 < a := H.a_pos
  have hD : (N * (N + 2) + 2) * (C * A * a ^ 2) = ρ := by
    have e1 : a ^ 2 = M ^ 2 * l ^ (-γ) := by
      rw [ha, mul_pow, ← Real.rpow_natCast (l ^ (-(γ / 2))), ← Real.rpow_mul hl.le]
      congr 2; push_cast; ring
    have e2 : l ^ γ * l ^ (-γ) = 1 := by rw [← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero]
    rw [e1, hA, hρ]
    linear_combination ((N : ℝ) * (N + 2) + 2) * C * K * G * M ^ 2 * e2
  have D0 : 0 ≤ C * A * a ^ 2 := by have := H.A_nonneg; positivity
  have ρ0 : 0 ≤ ρ := by rw [← hD]; positivity
  -- the energy in `V_Q`
  set V := coverSet b j k with hV
  have hVU : V ⊆ ringDomain := coverSet_subset_ring hχ hQ
  have hBV : ∀ i, openSquare (c i) (l / 3) ⊆ V := fun i x hx =>
    mem_iUnion.2 ⟨i, openSquare_subset_closed _ _ hx⟩
  set E := √(ν * ∫ x in V, ‖p x‖ ^ 2) with hE
  have E0 : 0 ≤ E := Real.sqrt_nonneg _
  have hu1 : IsH1 ringDomain u p := hu.isWeakSolution.toIsH1
  have hS0 : starNorm σ c (l / 3) p ≤ N * (a * E) :=
    H.starNorm_zero_le hσ.1.le hν hVU hBV hu1 fun v φ hφ => hu.eqn hφ
  -- one step with a factor
  have key : ∀ {w w' : Plane → ℝ} {r r' : Plane → Plane} {t e : ℝ}, 0 ≤ e →
      IsH1 ringDomain w r → IsH10 ringDomain w' r' →
      IsNext ringDomain ν f h r' (fun x => t • r x) →
      starNorm σ c (l / 3) r ≤ e * (N * (a * E)) →
      √(ν * ∫ x in ringDomain, ‖r' x‖ ^ 2) ≤ |t| * ρ * e * E ∧
        starNorm σ c (l / 3) r' ≤ |t| * ρ * e * (N * (a * E)) := by
    intro w w' r r' t e e0 hw hw' heq hr
    obtain ⟨h1, h2⟩ := H.step hσ.1.le hν hC hS (hw.const_smul t) hw' heq
    have h3 := (H.starNorm_smul_le hσ.1.le hw.gradMemLp t).trans
      (mul_le_mul_of_nonneg_left hr (abs_nonneg t))
    constructor
    · refine le_of_mul_le_mul_left ?_ a0
      calc _ ≤ (N + 2) * (C * A * a ^ 2) * (|t| * (e * (N * (a * E)))) :=
            h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = N * (N + 2) * (C * A * a ^ 2) * (|t| * e * (a * E)) := by ring
        _ ≤ (N * (N + 2) + 2) * (C * A * a ^ 2) * (|t| * e * (a * E)) := by gcongr; linarith
        _ = _ := by rw [hD]; ring
    · calc _ ≤ (N * (N + 2) + 2) * (C * A * a ^ 2) * (|t| * (e * (N * (a * E)))) :=
            h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = _ := by rw [hD]; ring
  -- the functions `w_m`
  let T := {x : (Plane → ℝ) × (Plane → Plane) // IsH1 ringDomain x.1 x.2}
  have hnext : ∀ x : T, ∃ y : T, IsH10 ringDomain y.1.1 y.1.2 ∧
      IsNext ringDomain ν f h y.1.2 x.1.2 := fun x => by
    obtain ⟨w', r', h1, h2⟩ := exists_next H hν x.2
    exact ⟨⟨(w', r'), h1.toIsH1⟩, h1, h2⟩
  choose F hF10 hFn using hnext
  let W : ℕ → T := fun m => Nat.rec ⟨(u, p), hu1⟩ (fun _ x => F x) m
  have hW : ∀ m, IsH1 ringDomain (W m).1.1 (W m).1.2 := fun m => (W m).2
  have hWm := fun m => (hW m).gradMemLp
  have hW10 : ∀ m, IsH10 ringDomain (W (m + 1)).1.1 (W (m + 1)).1.2 := fun m => hF10 (W m)
  have hWn : ∀ m, IsNext ringDomain ν f h (W (m + 1)).1.2 (W m).1.2 := fun m => hFn (W m)
  have hWS : ∀ m, starNorm σ c (l / 3) (W m).1.2 ≤ ρ ^ m * (N * (a * E)) ∧
      √(ν * ∫ x in ringDomain, ‖(W (m + 1)).1.2 x‖ ^ 2) ≤ ρ ^ (m + 1) * E := by
    have hstep : ∀ m, starNorm σ c (l / 3) (W m).1.2 ≤ ρ ^ m * (N * (a * E)) → _ := fun m hm =>
      key (t := 1) (pow_nonneg ρ0 m) (hW m) (hW10 m) (by simpa only [one_smul] using hWn m) hm
    have h1 : ∀ m, starNorm σ c (l / 3) (W m).1.2 ≤ ρ ^ m * (N * (a * E)) := fun m => by
      induction m with
      | zero => rw [pow_zero, one_mul]; exact hS0
      | succ m ih =>
        refine (hstep m ih).2.trans (le_of_eq ?_)
        rw [abs_one, pow_succ]; ring
    refine fun m => ⟨h1 m, (hstep m (h1 m)).1.trans (le_of_eq ?_)⟩
    rw [abs_one, pow_succ]; ring
  refine ⟨fun m => (W m).1.2, rfl, hWm, fun m hm => ?_, fun t ht u' p' hu' n hn => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm)
    exact (hWS m).2
  -- the remainders
  have hu1' : IsH1 ringDomain u' p' := hu'.isWeakSolution.toIsH1
  let R : ℕ → Plane → Plane := fun n x => p' x - ∑ m ∈ Finset.range n, t ^ m • (W m).1.2 x
  let Y : ℕ → Plane → ℝ := fun n x => u' x - ∑ m ∈ Finset.range n, t ^ m * (W m).1.1 x
  have R0 : R 0 = p' := by funext x; simp [R]
  have Y0 : Y 0 = u' := by funext x; simp [Y]
  have Rs : ∀ n, R (n + 1) = fun x => R n x - t ^ n • (W n).1.2 x := fun n => by
    funext x; simp only [R, Finset.sum_range_succ]; abel
  have Ys : ∀ n, Y (n + 1) = fun x => Y n x - t ^ n * (W n).1.1 x := fun n => by
    funext x; simp only [Y, Finset.sum_range_succ]; ring
  have hR1 : ∀ n, IsH1 ringDomain (Y n) (R n) := fun n => by
    induction n with
    | zero => rw [R0, Y0]; exact hu1'
    | succ n ih => rw [Rs, Ys]; exact ih.sub ((hW n).const_smul (t ^ n))
  have hR10 : ∀ n, IsH10 ringDomain (Y (n + 1)) (R (n + 1)) := fun n => by
    induction n with
    | zero =>
      obtain ⟨Z, hZ, hZ1⟩ := exists_ringCutoff
      have h1 := (hu'.isH10_sub hZ hZ1).sub (hu.isH10_sub hZ hZ1)
      refine h1.congr_ae (.of_forall fun x => ?_) (.of_forall fun x => ?_)
      · simp [Y, W]
      · simp [R, W]
    | succ n ih =>
      rw [Rs, Ys]; exact ih.sub ((hW10 n).const_smul (t ^ (n + 1)))
  have hRn : ∀ n, IsNext ringDomain ν f h (R (n + 1)) (fun x => t • R n x) := fun n => by
    induction n with
    | zero =>
      have h1 : IsNext ringDomain ν f h p' (fun x => t • p' x) := by
        intro v φ hφ
        have h2 := hu'.eqn hφ
        have hφm := hφ.gradMemLp
        have i1 := integrable_inner (memLp_flux (ν := ν) (memLp_top_ring_neg f) hu1'.gradMemLp) hφm
        have i2 := H.integrable_mul (hu1'.const_smul t).gradMemLp hφm
        refine sub_eq_zero.1 ((integral_sub i1 i2).symm.trans (Eq.trans ?_ h2))
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [flux, Pi.smul_apply, rot_smul, inner_add_left, real_inner_smul_left, hh,
          ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
        ring
      have h2 : IsNext ringDomain ν f h p (fun _ => 0) := by
        intro v φ hφ
        rw [hu.eqn hφ]
        have : rot (0 : Plane) = 0 := by simpa using rot_smul 0 (0 : Plane)
        simp [this]
      have h3 := H.isNext_sub_smul isBounded_ringDomain (hu1'.const_smul t).gradMemLp
        hu1'.gradMemLp MemLp.zero' hu1.gradMemLp h1 h2 1
      simpa [R, W] using! h3
    | succ n ih =>
      have h3 := H.isNext_sub_smul isBounded_ringDomain ((hR1 n).const_smul t).gradMemLp
        (hR1 (n + 1)).gradMemLp (hWm n) (hWm (n + 1)) ih (hWn n) (t ^ (n + 1))
      rw [Rs (n + 1)]
      convert h3 using 1
      funext x
      rw [Rs n]
      simp only [Pi.smul_apply, smul_sub, smul_smul, pow_succ']
  -- the first remainder
  have hq : |t| * ρ ≤ 1 / 2 := ht
  have hq0 : 0 ≤ |t| * ρ := mul_nonneg (abs_nonneg t) ρ0
  have hT0 : starNorm σ c (l / 3) (R 0) ≤ 2 * (N * (a * E)) := by
    have h1 := (H.step hσ.1.le hν hC hS ((hR1 0).const_smul t) (hR10 0) (hRn 0)).2
    have h2 := H.starNorm_smul_le hσ.1.le (hR1 0).gradMemLp t
    have h3 := H.starNorm_add_le hσ.1.le (hR1 1).gradMemLp hu1.gradMemLp
    have e : (fun x => R 1 x + p x) = R 0 := by funext x; simp [R, W]
    rw [e] at h3
    rw [hD] at h1
    have h4 : starNorm σ c (l / 3) (R 1) ≤ 1 / 2 * starNorm σ c (l / 3) (R 0) := by
      calc _ ≤ ρ * (|t| * starNorm σ c (l / 3) (R 0)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 ρ0)
        _ = |t| * ρ * starNorm σ c (l / 3) (R 0) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hq (starNorm_nonneg _)
    linarith
  have hTn : ∀ n, starNorm σ c (l / 3) (R n) ≤ 2 * (|t| * ρ) ^ n * (N * (a * E)) := fun n => by
    induction n with
    | zero => rw [pow_zero, mul_one]; exact hT0
    | succ n ih =>
      refine (key (by positivity) (hR1 n) (hR10 n) (hRn n) ih).2.trans (le_of_eq ?_)
      rw [pow_succ]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
  refine (key (by positivity) (hR1 m) (hR10 m) (hRn m) (hTn m)).1.trans (le_of_eq ?_)
  rw [pow_succ]; ring

end PlanarASD
