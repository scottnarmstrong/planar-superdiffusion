module

public import PlanarASD.Proofs.Borderline.Cells.AmplitudeStep
import Mathlib.Geometry.Manifold.PartitionOfUnity
import PlanarASD.Proofs.Borderline.AssemblyLoss
import PlanarASD.Proofs.Borderline.AssemblyRetained
import PlanarASD.Proofs.Borderline.AssemblySolution
import PlanarASD.Proofs.Borderline.Cells.SkewBoundary
import PlanarASD.Proofs.Inverse.AssemblyBasic

/-! # The squares `B_{Q,i}` and the partition of `H_Q`

For `AmplitudeExpansion`, proof of Lemma 11.4: a partition of unity on the support of `χ`, and the
bounds `l ‖∇H‖ + l² ‖∇²H‖ ≤ C K l^γ` of `H_Q` and of its parts. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold

namespace PlanarASD.BCells

open InverseAsm

/-- The parts of `χ`, and one bound for all derivatives that are needed. -/
theorem exists_shape_parts {χ : C(Plane, ℝ)} {N : ℕ} {b : Fin N → Plane} (hχ : IsRingShape χ b) :
    ∃ (g : Fin N → Plane → ℝ) (G : ℝ), 0 < G ∧ (∀ i, ContDiff ℝ 2 (g i)) ∧
      (∀ x, χ x = ∑ i, g i x) ∧ (∀ i x, x ∉ openSquare (b i) (1 / 3) → g i x = 0) ∧
      (∀ i x, |g i x| ≤ G) ∧
      (∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n χ x‖ ≤ G) ∧
      ∀ i, ∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n (g i) x‖ ≤ G := by
  have hc : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (5 / 2)) fun x hx => ?_
    refine hχ.eq_zero x fun h => hx ?_
    simpa using h.2
  obtain ⟨θ, hθ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ Plane)
    (isClosed_tsupport χ) (fun i => openSquare (b i) (1 / 3)) (fun i => isOpen_openSquare _ _)
    hχ.cover
  let g : Fin N → Plane → ℝ := fun i x => θ i x * χ x
  have hg : ∀ i, ContDiff ℝ 2 (g i) := fun i =>
    contDiff_infty.1 ((θ i).contMDiff.contDiff.mul hχ.contDiff) 2
  have hχ2 : ContDiff ℝ 2 χ := contDiff_infty.1 hχ.contDiff 2
  have hgc : ∀ i, HasCompactSupport (g i) := fun i => hc.mul_left
  -- bounds
  have hb : ∀ f : Plane → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B := by
    intro f hf hfc
    have h1 : ∀ n : ℕ, ∃ B : ℝ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B := fun n => by
      by_cases hn : n ≤ 2
      · obtain ⟨B, hB⟩ := (hfc.iteratedFDeriv n).exists_bound_of_continuous
          (hf.continuous_iteratedFDeriv (by exact_mod_cast hn))
        exact ⟨B, fun _ => hB⟩
      · exact ⟨0, fun h => absurd h hn⟩
    choose B hB using h1
    refine ⟨∑ n ∈ Finset.range 3, |B n|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun n hn x => (hB n hn x).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun n => |B n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  obtain ⟨B, B0, hB⟩ := hb χ hχ2 hc
  choose D D0 hD using fun i => hb (g i) (hg i) (hgc i)
  have hDG : ∀ i, D i ≤ B + ∑ i, D i + 1 := fun i => by
    have := Finset.single_le_sum (f := D) (fun i _ => D0 i) (Finset.mem_univ i)
    linarith
  have S0 : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => D0 i
  refine ⟨g, B + ∑ i, D i + 1, by positivity, hg, fun x => ?_, fun i x hx => ?_, fun i x => ?_,
    fun n hn x => (hB n hn x).trans (by linarith), fun i n hn x => (hD i n hn x).trans (hDG i)⟩
  · by_cases hx : x ∈ tsupport χ
    · have h1 := θ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h1
      simp only [g]
      rw [← Finset.sum_mul, h1, one_mul]
    · simp [g, image_eq_zero_of_notMem_tsupport hx]
  · have : θ i x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hθ i h)
    simp only [g, this, zero_mul]
  · have := hD i 0 (by norm_num) x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans (hDG i)

/-- The derivatives of `K l^γ g((x - z)/l)`. -/
theorem scaled_bound {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) {G E l : ℝ} (hE : 0 ≤ E)
    (hl : 0 < l) (z : Plane) {n : ℕ} (hn : n ≤ 2)
    (hG : ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) (x : Plane) :
    l ^ n * ‖iteratedFDeriv ℝ n (fun x => E * g (l⁻¹ • (x - z))) x‖ ≤ E * G := by
  have h1 : ContDiff ℝ n fun y : Plane => g (l⁻¹ • y) :=
    (hg.of_le (by exact_mod_cast hn)).comp (contDiff_const_smul _)
  have h2 : ContDiff ℝ n fun x : Plane => g (l⁻¹ • (x - z)) :=
    h1.comp (contDiff_id.sub contDiff_const)
  have h3 := iteratedFDeriv_const_smul_apply' (a := E) h2.contDiffAt (x := x)
  simp only [smul_eq_mul] at h3
  have h4 := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun y : Plane => g (l⁻¹ • y)) n z x
  rw [h3, h4, iteratedFDeriv_comp_const_smul _ (hg.of_le (by exact_mod_cast hn)), norm_smul,
    norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hE]
  have h5 : l ^ n * l⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hl.ne', one_pow]
  calc _ = l ^ n * l⁻¹ ^ n * (E * ‖iteratedFDeriv ℝ n g (l⁻¹ • (x - z))‖) := by ring
    _ = E * ‖iteratedFDeriv ℝ n g (l⁻¹ • (x - z))‖ := by rw [h5, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hG _) hE

variable {γ : ℝ} {χ : C(Plane, ℝ)} {N : ℕ} {b : Fin N → Plane}

/-- The squares `B_{Q,i}` with the parts of `H_Q` form a cover in the sense of `IsCover`, with
`A = K l^γ G` and `a = M l^{-γ/2}`. -/
theorem exists_isCover (hχ : IsRingShape χ b) : ∃ G : ℝ, 0 < G ∧ ∀ K M : ℝ, 1 ≤ K → 1 ≤ M →
    ∀ (j : ℕ) (k : Fin 2 → ℤ), IsRingCell j k → ∀ ν : ℝ, ∀ f : C(Plane, ℝ),
      HasCellBounds γ b M ν j k f → ∃ hi : Fin N → Plane → ℝ,
        IsCover ringDomain ν f (cellExponent γ) (coverCentre b j k) (depthLen j / 3)
          (ringBump γ χ K j k) hi (K * depthLen j ^ γ * G) (M * depthLen j ^ (-(γ / 2))) := by
  obtain ⟨g, G, G0, h1, h2, h3, h4, h5, h6⟩ := exists_shape_parts hχ
  refine ⟨G, G0, fun K M hK hM j k hQ ν f hb => ?_⟩
  have hl := depthLen_pos j
  set l := depthLen j with hldef
  set E := K * l ^ γ with hE
  have E0 : 0 ≤ E := by positivity
  have hs : 0 < l / 3 := by positivity
  have hχ2 : ContDiff ℝ 2 χ := contDiff_infty.1 hχ.contDiff 2
  have hsm : ∀ g : Plane → ℝ, ContDiff ℝ 2 g →
      ContDiff ℝ 2 fun x => E * g (l⁻¹ • (x - ringCentre j k)) := fun g hg =>
    contDiff_const.mul (hg.comp ((contDiff_id.sub contDiff_const).const_smul _))
  have hbd : ∀ g : Plane → ℝ, ContDiff ℝ 2 g → (∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ G) →
      ∀ c, ∀ x ∈ closedSquare c (l / 3),
      l / 3 * ‖iteratedFDerivWithin ℝ 1 (fun x => E * g (l⁻¹ • (x - ringCentre j k)))
        (closedSquare c (l / 3)) x‖ ≤ E * G ∧
      (l / 3) ^ 2 * ‖iteratedFDerivWithin ℝ 2 (fun x => E * g (l⁻¹ • (x - ringCentre j k)))
        (closedSquare c (l / 3)) x‖ ≤ E * G := by
    intro g hg hG c x hx
    have hne : (interior (closedSquare c (l / 3))).Nonempty :=
      ⟨c, interior_maximal (openSquare_subset_closed c _) (isOpen_openSquare c _)
        fun i => by simpa using hs⟩
    have hu : UniqueDiffOn ℝ (closedSquare c (l / 3)) :=
      uniqueDiffOn_convex (convex_square c _).1 hne
    have b1 := scaled_bound hg E0 hl (ringCentre j k) one_le_two (hG 1 one_le_two) x
    have b2 := scaled_bound hg E0 hl (ringCentre j k) le_rfl (hG 2 le_rfl) x
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu
        ((hsm g hg).of_le (by norm_num)).contDiffAt hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hsm g hg).contDiffAt hx]
    have n1 := norm_nonneg (iteratedFDeriv ℝ 1 (fun x => E * g (l⁻¹ • (x - ringCentre j k))) x)
    have n2 := norm_nonneg (iteratedFDeriv ℝ 2 (fun x => E * g (l⁻¹ • (x - ringCentre j k))) x)
    constructor
    · refine le_trans ?_ b1
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith) n1
    · refine le_trans ?_ b2
      exact mul_le_mul_of_nonneg_right (by nlinarith) n2
  refine ⟨fun i x => E * g i (l⁻¹ • (x - ringCentre j k)), ?_⟩
  refine
    { isOpen := isOpen_ringDomain
      subset := fun i x hx => coverSet_subset_ring hχ hQ (mem_iUnion.2 ⟨i, hx⟩)
      side := hs
      sum := fun x => ?_
      smooth := hsm χ hχ2
      smooth_i := fun i => hsm _ (h1 i)
      zero := fun i x hx => ?_
      bound := fun i => hbd χ hχ2 h5 _
      bound_i := fun i => hbd _ (h1 i) (h6 i) _
      bdd := ⟨E * G, fun i x => ?_⟩
      A_nonneg := by positivity
      a_pos := by positivity
      cont := f.continuous
      coarse := fun i m k' => ?_ }
  · rw [ringBump_apply, h2, Finset.mul_sum]
  · rw [h3 i _ fun h => hx fun a => ?_, mul_zero]
    have h7 : |(l⁻¹ • (x - ringCentre j k)) a - b i a| < 1 / 3 / 2 := h a
    have h8 : (l⁻¹ • (x - ringCentre j k)) a - b i a =
        (x a - (ringCentre j k a + l * b i a)) / l := by
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp; ring
    rw [h8, abs_div, abs_of_pos hl, div_lt_iff₀ hl] at h7
    change |x a - (ringCentre j k a + l * b i a)| < l / 3 / 2
    linarith
  · rw [abs_mul, abs_of_nonneg E0]
    exact mul_le_mul_of_nonneg_left (h4 i _) E0
  · refine (hb i m k').trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (l ^ (-(γ / 2))), ← Real.rpow_mul hl.le]
    congr 3
    push_cast; ring

end PlanarASD.BCells
