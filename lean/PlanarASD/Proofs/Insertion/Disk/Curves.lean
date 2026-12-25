module

public import PlanarASD.Defs.Sites
import PlanarASD.Proofs.Topology.CutOffs
import Mathlib.Topology.MetricSpace.Thickening

/-! # The curves of the insertion

For `OneDisk`, proof of Lemma 10.7: two disjoint curves from `± ι e₁` to the points `q`, `q'` of the
circle of radius `2`, and a smooth function that is equal to `M` on the first and to `-M` on the
second curve, except near their ends. Instead of any two simple curves we take the twisted radial
curves of Lemma 6.7, so that no fact on annuli is necessary. -/

public section

open Set
open scoped ENNReal

namespace PlanarASD.OneDisk

private theorem circlePoint_zero : circlePoint 0 = e₁ := by
  ext i; fin_cases i <;> simp [circlePoint, e₁]

private theorem circlePoint_pi : circlePoint Real.pi = -e₁ := by
  ext i; fin_cases i <;> simp [circlePoint, e₁]

private theorem continuous_circlePoint : Continuous circlePoint := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private noncomputable def ramp (s : ℝ) : ℝ := max 0 (min 1 (s - 1 / 2))

private theorem ramp_mem (s : ℝ) : ramp s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem ramp_zero {s : ℝ} (h : s ≤ 1 / 2) : ramp s = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem ramp_one {s : ℝ} (h : 3 / 2 ≤ s) : ramp s = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

private theorem norm_le_of_mem_square {x : Plane} (hx : x ∈ closedSquare 0 (2 / 27)) :
    ‖x‖ ≤ 2 / 27 := by
  have h0 := abs_le.1 (hx 0)
  have h1 := abs_le.1 (hx 1)
  simp only [PiLp.zero_apply, sub_zero] at h0 h1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- What is used of a curve from `± ι e₁` to `q`. -/
private structure IsArm (e q : Plane) (σ : ℝ → Plane) : Prop where
  cont : Continuous σ
  norm : ∀ s ∈ Icc (1 / 27 : ℝ) 2, ‖σ s‖ = s
  start : σ (1 / 27) = (1 / 27 : ℝ) • e
  stop : σ 2 = q
  near : ∀ s ∈ Icc (3 / 2 : ℝ) 2, dist (σ s) q = 2 - s
  outside : ∀ s ∈ Ioc (1 / 27 : ℝ) 2, σ s ∉ closedSquare 0 (2 / 27)

private theorem isArm {e q : Plane} {a b : ℝ} (he : circlePoint a = e) (he0 : |e 0| = 1)
    (hq : (2 : ℝ) • circlePoint b = q) :
    IsArm e q fun s => s • circlePoint (a + (b - a) * ramp s) := by
  have hn : ∀ s ∈ Icc (1 / 27 : ℝ) 2, ‖s • circlePoint (a + (b - a) * ramp s)‖ = s := by
    intro s hs
    rw [norm_smul, norm_circlePoint, mul_one, Real.norm_of_nonneg (by linarith [hs.1])]
  refine ⟨?_, hn, ?_, ?_, ?_, ?_⟩
  · exact continuous_id.smul (continuous_circlePoint.comp
      (continuous_const.add (continuous_const.mul continuous_ramp)))
  · rw [ramp_zero (by norm_num), mul_zero, add_zero, he]
  · rw [ramp_one (by norm_num), mul_one, add_sub_cancel, hq]
  · intro s hs
    rw [ramp_one hs.1, mul_one, add_sub_cancel, ← hq, dist_eq_norm, ← sub_smul, norm_smul,
      norm_circlePoint, mul_one, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
  · intro s hs hx
    rcases le_or_gt s (2 / 27) with h | h
    · simp only [ramp_zero (show s ≤ 1 / 2 by linarith), mul_zero, add_zero, he] at hx
      have h0 := hx 0
      simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, abs_mul, he0, mul_one]
        at h0
      rw [abs_of_nonneg (by linarith [hs.1])] at h0
      linarith [hs.1]
    · have := norm_le_of_mem_square hx
      rw [hn s ⟨hs.1.le, hs.2⟩] at this
      linarith

/-- The two curves, proof of Lemma 10.7. -/
private theorem exists_arms {q q' : Plane} (hq : ‖q‖ = 2) (hq' : ‖q'‖ = 2) (hne : q ≠ q') :
    ∃ σ σ' : ℝ → Plane, IsArm e₁ q σ ∧ IsArm (-e₁) q' σ' ∧
      Disjoint (σ '' Icc (1 / 27) 2) (σ' '' Icc (1 / 27) 2) := by
  have hh : ∀ v : Plane, ‖v‖ = 2 → ‖(1 / 2 : ℝ) • v‖ = 1 := fun v hv => by
    rw [norm_smul, hv]; norm_num
  have hb : ∀ v : Plane, (2 : ℝ) • (1 / 2 : ℝ) • v = v := fun v => by
    rw [smul_smul]; norm_num
  obtain ⟨a, ha, ea⟩ := exists_eq_circlePoint_add (hh q hq) 0
  obtain ⟨b, hbm, eb⟩ := exists_eq_circlePoint_add (hh q' hq') a
  rw [zero_add] at ea
  have hb0 : 0 < b := by
    refine lt_of_le_of_ne hbm.1 fun h => hne ?_
    rw [← h, add_zero, ← ea] at eb
    rw [← hb q, ← hb q', eb]
  have h0 : |e₁ 0| = 1 := by simp [e₁]
  refine ⟨_, _, isArm circlePoint_zero h0 (by rw [← ea, hb]),
    isArm circlePoint_pi (by simp [e₁]) (by rw [← eb, hb]), ?_⟩
  refine twisted_radial_disjoint (fun s hs => by linarith [hs.1]) fun s _ => ?_
  have hu := ramp_mem s
  have hπ := Real.pi_pos
  have h1 : 0 ≤ Real.pi * (1 - ramp s) := mul_nonneg hπ.le (by linarith [hu.2])
  have h2 : 0 ≤ b * ramp s := mul_nonneg hb0.le hu.1
  have h3 : 0 ≤ (2 * Real.pi - b) * ramp s := mul_nonneg (by linarith [hbm.2]) hu.1
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]; constructor <;> linarith
  · have h4 : 0 < b * ramp s := mul_pos hb0 h
    have h5 : 0 < (2 * Real.pi - b) * ramp s := mul_pos (by linarith [hbm.2]) h
    constructor <;> nlinarith

/-- A cut-off whose support has a positive distance from the closed set. -/
private theorem exists_cutoff {K C : Set Plane} (hK : IsCompact K) (hC : IsClosed C)
    (h : Disjoint K C) : ∃ χ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ (∀ z ∈ K, χ z = 1) ∧ (∀ z ∈ C, χ z = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ∀ z ∈ tsupport χ, δ ≤ dist z x := by
  obtain ⟨δ, hδ, hd⟩ := h.exists_cthickenings hK hC
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := exists_smooth_cutoff hK (Metric.isClosed_cthickening (E := C))
    (hd.mono_left (Metric.self_subset_cthickening K))
  refine ⟨χ, h1, h2, h3, h4, fun z hz => h5 z (Metric.self_subset_cthickening C hz), δ, hδ,
    fun x hx z hz => ?_⟩
  by_contra hlt
  have hU : Metric.thickening δ C ⊆ (tsupport χ)ᶜ := by
    refine subset_compl_iff_disjoint_left.2 ?_
    refine Disjoint.closure_left (disjoint_left.2 fun w hw hw' => hw ?_) Metric.isOpen_thickening
    exact h5 w (Metric.thickening_subset_cthickening _ _ hw')
  exact hU (Metric.mem_thickening_iff.2 ⟨x, hx, not_le.1 hlt⟩) hz

private theorem arm_joined {e q : Plane} {σ : ℝ → Plane} (h : IsArm e q σ) {S : Set Plane}
    (hS : ∀ s ∈ Icc (1 / 27 : ℝ) 2, σ s ∈ S) : JoinedIn S ((1 / 27 : ℝ) • e) q := by
  have hp : IsPathConnected (σ '' Icc (1 / 27) 2) :=
    ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 (by norm_num))).image h.cont
  have := hp.joinedIn _ (mem_image_of_mem _ (left_mem_Icc.2 (by norm_num))) _
    (mem_image_of_mem _ (right_mem_Icc.2 (by norm_num)))
  rw [h.start, h.stop] at this
  refine this.mono ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hS s hs

/-- The set of the points on the curve where the cut-off must be equal to one, proof of Lemma 10.7.
-/
private theorem arm_cutoff {e q e' q' : Plane} {σ σ' : ℝ → Plane} (h : IsArm e q σ)
    (h' : IsArm e' q' σ') (hd : Disjoint (σ '' Icc (1 / 27) 2) (σ' '' Icc (1 / 27) 2))
    {κ ρ₀ : ℝ} (hκ : 0 < κ) (hρ : ρ₀ ∈ Ioc (0 : ℝ) (1 / 4)) :
    ∃ χ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ z, χ z ∈ Icc 0 1) ∧
      (∀ s ∈ Icc (1 / 27 : ℝ) 2, σ s ∈ Metric.ball ((1 / 27 : ℝ) • e) κ ∨ σ s ∈ Metric.ball q ρ₀ ∨
        χ (σ s) = 1) ∧ (∀ s ∈ Icc (1 / 27 : ℝ) 2, χ (σ' s) = 0) ∧
      (tsupport χ ⊆ Metric.closedBall 0 (2 - ρ₀ / 2)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedSquare 0 (2 / 27), ∀ z ∈ tsupport χ, δ ≤ dist z x := by
  have hcI : IsCompact (Icc (1 / 27 : ℝ) 2) := isCompact_Icc
  have hsq : IsClosed (closedSquare 0 (2 / 27)) := by
    unfold closedSquare
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hfar : IsClosed {x : Plane | 2 - ρ₀ / 2 ≤ ‖x‖} :=
    isClosed_le continuous_const continuous_norm
  obtain ⟨χ, h1, h2, h3, h4, h5, δ, hδ, h6⟩ := exists_cutoff
    (K := σ '' Icc (1 / 27) 2 \ (Metric.ball q ρ₀ ∪ Metric.ball ((1 / 27 : ℝ) • e) κ))
    (C := σ' '' Icc (1 / 27) 2 ∪ (closedSquare 0 (2 / 27) ∪ {x : Plane | 2 - ρ₀ / 2 ≤ ‖x‖}))
    ((hcI.image h.cont).diff (Metric.isOpen_ball.union Metric.isOpen_ball))
    ((hcI.image h'.cont).isClosed.union (hsq.union hfar)) (by
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨s, hs, rfl⟩, hn⟩ (hc | hc | hc)
      · exact disjoint_left.1 hd (mem_image_of_mem _ hs) hc
      · rcases hs.1.eq_or_lt with h0 | h0
        · refine hn (Or.inr ?_)
          rw [← h0, h.start]
          exact Metric.mem_ball_self hκ
        · exact h.outside s ⟨h0, hs.2⟩ hc
      · have h0 : 2 - ρ₀ / 2 ≤ s := by rw [← h.norm s hs]; exact hc
        refine hn (Or.inl ?_)
        rw [Metric.mem_ball, h.near s ⟨by linarith [hρ.2], hs.2⟩]
        linarith [hρ.1])
  refine ⟨χ, h1, h2, h3, fun s hs => ?_, fun s hs => h5 _ (Or.inl (mem_image_of_mem _ hs)),
    fun z hz => ?_, δ, hδ, fun x hx z hz => h6 x (Or.inr (Or.inl hx)) z hz⟩
  · by_contra hc
    push Not at hc
    exact hc.2.2 (h4 _ ⟨mem_image_of_mem _ hs, by
      rintro (h0 | h0)
      exacts [hc.2.1 h0, hc.1 h0]⟩)
  · rw [mem_closedBall_zero_iff]
    by_contra hc
    have := h6 z (Or.inr (Or.inr (not_le.1 hc).le)) z hz
    rw [dist_self] at this
    linarith

/-- The function that is added by the shift, proof of Lemma 10.7: large and positive along a curve
from `ι e₁` to `q`, large and negative along a curve from `-ι e₁` to `q'`, up to the error `ε`. -/
structure IsBridge (κ ρ₀ M ε : ℝ) (q q' : Plane) (H : Plane → ℝ) : Prop where
  bound : ∀ x, |H x| ≤ M + ε
  zero : ∀ x ∈ closedSquare 0 (2 / 27), H x = 0
  above : JoinedIn (Metric.closedBall 0 2 ∩ {x | -ε ≤ H x ∧
    (x ∈ Metric.ball ((1 / 27 : ℝ) • e₁) κ ∨ x ∈ Metric.ball q ρ₀ ∨ M - ε ≤ H x)})
    ((1 / 27 : ℝ) • e₁) q
  below : JoinedIn (Metric.closedBall 0 2 ∩ {x | H x ≤ ε ∧
    (x ∈ Metric.ball (-((1 / 27 : ℝ) • e₁)) κ ∨ x ∈ Metric.ball q' ρ₀ ∨ H x ≤ -(M - ε))})
    (-((1 / 27 : ℝ) • e₁)) q'

/-- The function `M (χ₊ - χ₋)`, proof of Lemma 10.7, and all functions near it that vanish near the
centre. -/
theorem exists_bridge {q q' : Plane} (hq : ‖q‖ = 2) (hq' : ‖q'‖ = 2) (hne : q ≠ q') {κ ρ₀ M : ℝ}
    (hκ : 0 < κ) (hρ : ρ₀ ∈ Ioc (0 : ℝ) (1 / 4)) (hM : 0 ≤ M) :
    ∃ F : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      tsupport F ⊆ Metric.closedBall 0 (2 - ρ₀ / 2) ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, ∀ H : Plane → ℝ, (∀ x, |H x - F x| ≤ ε) →
        tsupport H ⊆ Metric.cthickening δ (tsupport F) → IsBridge κ ρ₀ M ε q q' H := by
  obtain ⟨σ, σ', hσ, hσ', hd⟩ := exists_arms hq hq' hne
  obtain ⟨χ, a1, a2, a3, a4, a5, a6, δ, hδ, a7⟩ := arm_cutoff hσ hσ' hd hκ hρ
  obtain ⟨χ', b1, b2, b3, b4, b5, b6, δ', hδ', b7⟩ := arm_cutoff hσ' hσ hd.symm hκ hρ
  have hts : tsupport (fun x => M * (χ x - χ' x)) ⊆ tsupport χ ∪ tsupport χ' := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra hc
    rw [mem_union, not_or] at hc
    exact hx (by simp only [image_eq_zero_of_notMem_tsupport hc.1,
      image_eq_zero_of_notMem_tsupport hc.2, sub_zero, mul_zero])
  refine ⟨fun x => M * (χ x - χ' x), contDiff_const.mul (a1.sub b1), ?_,
    hts.trans (union_subset a6 b6), min δ δ' / 2, by positivity, fun ε H hH hsup => ?_⟩
  · exact (a2.isCompact.union b2.isCompact).of_isClosed_subset (isClosed_tsupport _) hts
  have hmin : 0 < min δ δ' := lt_min hδ hδ'
  refine ⟨fun x => ?_, fun x hx => ?_, ?_, ?_⟩
  · have h1 : |M * (χ x - χ' x)| ≤ M := by
      rw [abs_mul, abs_of_nonneg hM]
      refine mul_le_of_le_one_right hM (abs_le.2 ⟨?_, ?_⟩) <;>
        linarith [(a3 x).1, (a3 x).2, (b3 x).1, (b3 x).2]
    have h2 := abs_add_le (M * (χ x - χ' x)) (H x - M * (χ x - χ' x))
    rw [add_sub_cancel] at h2
    linarith [hH x]
  · refine image_eq_zero_of_notMem_tsupport fun hc => ?_
    have h1 := hsup hc
    rw [(isClosed_tsupport _).cthickening_eq_biUnion_closedBall (by positivity)] at h1
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.1 h1
    rw [Metric.mem_closedBall, dist_comm] at hzx
    rcases hts hz with h | h
    · linarith [a7 x hx z h, min_le_left δ δ']
    · linarith [b7 x hx z h, min_le_right δ δ']
  · refine arm_joined hσ fun s hs => ?_
    have h1 := abs_le.1 (hH (σ s))
    have h2 := mul_nonneg hM (a3 (σ s)).1
    simp only [b5 s hs, sub_zero] at h1
    refine ⟨by rw [mem_closedBall_zero_iff, hσ.norm s hs]; exact hs.2, by linarith [h1.1], ?_⟩
    refine (a4 s hs).imp_right (Or.imp_right fun h => ?_)
    rw [h, mul_one] at h1
    linarith [h1.1]
  · have hj := arm_joined hσ' (S := Metric.closedBall 0 2 ∩ {x | H x ≤ ε ∧
      (x ∈ Metric.ball (-((1 / 27 : ℝ) • e₁)) κ ∨ x ∈ Metric.ball q' ρ₀ ∨ H x ≤ -(M - ε))})
      fun s hs => ?_
    · rwa [smul_neg] at hj
    have h1 := abs_le.1 (hH (σ' s))
    have h2 := mul_nonneg hM (b3 (σ' s)).1
    simp only [a5 s hs, zero_sub, mul_neg] at h1
    refine ⟨by rw [mem_closedBall_zero_iff, hσ'.norm s hs]; exact hs.2, by linarith [h1.2], ?_⟩
    rw [← smul_neg]
    refine (b4 s hs).imp_right (Or.imp_right fun h => ?_)
    rw [h, mul_one] at h1
    linarith [h1.2]

end PlanarASD.OneDisk
