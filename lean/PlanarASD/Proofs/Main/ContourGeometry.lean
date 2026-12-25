module

public import PlanarASD.Defs.Contour
public import PlanarASD.Defs.Counting
public import PlanarASD.Statements.Background.Topology.Contours
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
import PlanarASD.Proofs.Topology.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Card.Arithmetic

/-! Corollary 1.1, "one contour that is seen at infinitely many scales" and "its box dimension",
proof of Corollary 1.1, for one function `f` and one height `h`. -/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarASD

/-- `r = 3^{-n}`. -/
@[expose] noncomputable def triSide (n : ℕ) : ℝ := (3 : ℝ) ^ (-(n : ℤ))

theorem triSide_pos (n : ℕ) : 0 < triSide n := by unfold triSide; positivity

theorem triSide_eq {j n : ℕ} (h : j ≤ n) : triSide j = triSide n * 3 ^ (n - j) := by
  rw [triSide, triSide, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 1; omega

/-- The squares that are counted in (iv) of Proposition 3.2. -/
@[expose] def accessibleSet (f : Plane → ℝ) (γ c r h : ℝ) : Set (Fin 2 → ℤ) :=
  {k | (meshSquare r k ∩ closedSquare 0 1).Nonempty ∧
    IsAccessible f (closedSquare 0 2) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 (-1)) (c * r ^ γ) h (meshSquare r k)}

/-- The indices of the mesh squares of side `3^{-j}` that can meet `[-1,1]²`. -/
@[expose] def bigMesh (j : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(3 : ℤ) ^ j - 1) (3 ^ j)

/-- The sum on the left of (7.17), proof of Corollary 1.1, with `r = 3^{-n}` and `l = 3^{-j}`. -/
@[expose] noncomputable def coarseSum (f : Plane → ℝ) (h : ℝ) (n j : ℕ) : ℝ≥0∞ :=
  ∑ S ∈ bigMesh j, (armCount f (triSide n) (1 / 4) (closedSquare (meshCentre (triSide j) S)
    (triSide j)) h h : ℝ≥0∞) ^ 2

theorem card_bigMesh_le (j : ℕ) : ((bigMesh j).card : ℝ) ≤ 16 * triSide j ^ (-2 : ℤ) := by
  have h1 : (bigMesh j).card = (2 * 3 ^ j + 2) ^ 2 := by
    rw [bigMesh, Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have : ((3 : ℤ) ^ j + 1 - (-(3 : ℤ) ^ j - 1)) = ((2 * 3 ^ j + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h2 : triSide j ^ (-2 : ℤ) = ((3 : ℝ) ^ j) ^ 2 := by
    rw [triSide, ← zpow_mul, ← pow_mul, ← zpow_natCast]; congr 1; push_cast; ring
  have h3 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  rw [h1, h2]
  push_cast
  nlinarith

theorem mem_bigMesh {j : ℕ} {S : Fin 2 → ℤ} {x : Plane} (hx : x ∈ closedSquare 0 2)
    (hS : x ∈ meshSquare (triSide j) S) : S ∈ bigMesh j := by
  have hr := triSide_pos j
  have h3 : triSide j * (3 : ℝ) ^ j = 1 := by
    rw [triSide, zpow_neg, zpow_natCast]; exact inv_mul_cancel₀ (by positivity)
  rw [bigMesh, Fintype.mem_piFinset]
  refine fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩
  · have h1 := (mem_meshSquare.1 hS i).2
    have h2 := (abs_le.1 (hx i)).1
    simp only [PiLp.zero_apply, sub_zero] at h2
    have : triSide j * (-(3 : ℝ) ^ j) ≤ triSide j * (S i + 1) := by linarith
    have := le_of_mul_le_mul_left this hr
    have h4 : (-(3 : ℤ) ^ j) ≤ S i + 1 := by exact_mod_cast this
    linarith
  · have h1 := (mem_meshSquare.1 hS i).1
    have h2 := (abs_le.1 (hx i)).2
    simp only [PiLp.zero_apply, sub_zero] at h2
    have : triSide j * (S i : ℝ) ≤ triSide j * (3 : ℝ) ^ j := by linarith
    have := le_of_mul_le_mul_left this hr
    exact_mod_cast this

/-- Mesh squares are nested. -/
theorem meshSquare_subset {j n : ℕ} (h : j ≤ n) (k : Fin 2 → ℤ) :
    meshSquare (triSide n) k ⊆ meshSquare (triSide j) fun i => k i / 3 ^ (n - j) := by
  intro x hx
  rw [mem_meshSquare] at hx ⊢
  intro i
  have hr := triSide_pos n
  have hm : (0 : ℤ) < 3 ^ (n - j) := by positivity
  have h1 : (3 : ℤ) ^ (n - j) * (k i / 3 ^ (n - j)) ≤ k i := Int.mul_ediv_self_le hm.ne'
  have h2 : k i + 1 ≤ (3 : ℤ) ^ (n - j) * (k i / 3 ^ (n - j) + 1) := by
    have := Int.lt_mul_ediv_self_add (x := k i) hm
    rw [mul_add, mul_one]; omega
  have h1' : (3 : ℝ) ^ (n - j) * ((k i / 3 ^ (n - j) : ℤ) : ℝ) ≤ k i := by exact_mod_cast h1
  have h2' : (k i : ℝ) + 1 ≤ (3 : ℝ) ^ (n - j) * (((k i / 3 ^ (n - j) : ℤ) : ℝ) + 1) := by
    exact_mod_cast h2
  obtain ⟨h3, h4⟩ := hx i
  rw [triSide_eq h]
  constructor
  · calc _ = triSide n * ((3 : ℝ) ^ (n - j) * ((k i / 3 ^ (n - j) : ℤ) : ℝ)) := by ring
      _ ≤ triSide n * k i := by gcongr
      _ ≤ _ := h3
  · calc x i ≤ triSide n * (k i + 1) := h4
      _ ≤ triSide n * ((3 : ℝ) ^ (n - j) * (((k i / 3 ^ (n - j) : ℤ) : ℝ) + 1)) := by gcongr
      _ = _ := by ring

/-- A path to a point outside a disk crosses its boundary; it is cut there. -/
theorem JoinedIn.escapes {U : Set Plane} {x p z : Plane} {s ρ : ℝ} (h : JoinedIn U x p)
    (hx : x ∈ Metric.closedBall z s) (hs : s ≤ ρ) (hp : ρ ≤ dist p z) : Escapes U z s ρ := by
  obtain ⟨c, hc⟩ := h
  have hcont : Continuous fun t => dist (c t) z := by fun_prop
  obtain ⟨τ, hτ⟩ := mem_range_of_exists_le_of_exists_ge hcont (c := ρ)
    ⟨0, by simpa using hx.trans hs⟩ ⟨1, by simpa using hp⟩
  refine ⟨⟨fun t => c (τ * t), by fun_prop⟩, by simpa using hx, ?_, fun t => hc _⟩
  change dist (c (τ * 1)) z = ρ
  rwa [mul_one]

theorem norm_sub_centre_le {r : ℝ} (hr : 0 ≤ r) {k : Fin 2 → ℤ} {x : Plane}
    (hx : x ∈ meshSquare r k) : ‖x - meshCentre r k‖ ≤ 2 * r := by
  have h0 := hx 0
  have h1 := hx 1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have a0 := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
  have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  nlinarith

/-- An accessible square has two arms, proof of Corollary 1.1. -/
theorem hasArms_of_accessible {f : Plane → ℝ} {γ c h r : ℝ} (hc : 0 ≤ c) (hr0 : 0 < r)
    (hr : r ≤ 1 / 36) {k : Fin 2 → ℤ} (hk : k ∈ accessibleSet f γ c r h) :
    HasArms f r (1 / 4) k h h := by
  obtain ⟨⟨y, hyQ, hyB⟩, ⟨x, hx, hxp⟩, x', hx', hxq⟩ := hk
  have hw : 0 ≤ c * r ^ γ := by positivity
  have hz : |meshCentre r k 0| ≤ 1 / 2 + r / 2 := by
    have h1 := abs_le.1 (hyQ 0)
    have h2 := abs_le.1 (hyB 0)
    simp only [PiLp.zero_apply, sub_zero] at h2
    rw [abs_le]; constructor <;> linarith
  have hz := abs_le.1 hz
  have hdist : ∀ a : ℝ, |a| = 1 → 1 / 4 ≤ dist (EuclideanSpace.single 0 a : Plane)
      (meshCentre r k) := fun a ha => by
    rw [dist_eq_norm]
    refine le_trans ?_ (PiLp.norm_apply_le _ 0)
    rw [Real.norm_eq_abs, PiLp.sub_apply]
    simp only [PiLp.single_apply, ite_true]
    rcases (abs_eq one_pos.le).1 ha with rfl | rfl
    · rw [le_abs]; left; linarith
    · rw [le_abs]; right; linarith
  have hball : ∀ v ∈ meshSquare r k, v ∈ Metric.closedBall (meshCentre r k) (2 * r) :=
    fun v hv => by rw [mem_closedBall_iff_norm]; exact norm_sub_centre_le hr0.le hv
  constructor
  · refine JoinedIn.escapes (hxp.mono fun v hv => ?_) (hball x hx) (by linarith) (hdist 1 (by simp))
    have : h + c * r ^ γ < f v := hv.2
    change h < f v
    linarith
  · refine JoinedIn.escapes (hxq.mono fun v hv => ?_) (hball x' hx') (by linarith)
      (hdist (-1) (by simp))
    have : f v < h - c * r ^ γ := hv.2
    change f v < h
    linarith

theorem convex_closedSquare (z : Plane) (l : ℝ) : Convex ℝ (closedSquare z l) := by
  have e : closedSquare z l = ⋂ i, {x : Plane | x i ∈ Icc (z i - l / 2) (z i + l / 2)} := by
    ext x
    simp only [closedSquare, mem_ofPred_eq, mem_iInter, mem_Icc, abs_le]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e]
  exact convex_iInter fun i => (convex_Icc _ _).linear_preimage (EuclideanSpace.proj i).toLinearMap

theorem isClosed_closedSquare (z : Plane) (l : ℝ) : IsClosed (closedSquare z l) := by
  simp only [closedSquare, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

/-- One connected part `K` of the level set meets every accessible square of every side, proof of
Corollary 1.1. -/
theorem exists_common_level {f : C(Plane, ℝ)} {γ c h r₀ : ℝ} (hc : 0 ≤ c) (hr₀ : 0 ≤ r₀)
    (hne : (accessibleSet f γ c r₀ h).Nonempty) :
    ∃ K : Set Plane, IsConnected K ∧ K ⊆ closedSquare 0 2 ∧ (∀ x ∈ K, f x = h) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → ∀ k ∈ accessibleSet f γ c r h,
        (K ∩ meshSquare r k).Nonempty := by
  set B := closedSquare (0 : Plane) 2
  set p : Plane := EuclideanSpace.single 0 1
  set q : Plane := EuclideanSpace.single 0 (-1)
  obtain ⟨k₀, -, ⟨x₀, -, hp⟩, y₀, -, hq⟩ := hne
  have hw : ∀ r : ℝ, 0 ≤ r → 0 ≤ c * r ^ γ := fun r hr => by positivity
  have hp1 := hp.target_mem
  have hq1 := hq.target_mem
  have hfp : h < f p := by have : h + c * r₀ ^ γ < f p := hp1.2; linarith [hw r₀ hr₀]
  have hfq : f q < h := by have : f q < h - c * r₀ ^ γ := hq1.2; linarith [hw r₀ hr₀]
  obtain ⟨K, hKF, -, hKc, hK⟩ := exists_connected_separates_of_convex (F := {y | f y = h})
    (convex_closedSquare 0 2) (isClosed_closedSquare 0 2)
    (isClosed_eq (by fun_prop) continuous_const) hp1.1 hq1.1 hfp.ne' hfq.ne (by
      intro S _ hS hpS hqS
      obtain ⟨z, hz, hz'⟩ := hS.intermediate_value hqS hpS f.continuous.continuousOn
        ⟨hfq.le, hfp.le⟩
      exact ⟨z, hz, hz'⟩)
  refine ⟨K, hKc, fun x hx => (hKF hx).2, fun x hx => (hKF hx).1, fun r hr0 hr k hk => ?_⟩
  obtain ⟨⟨u, huQ, huB⟩, ⟨x, hx, c₁, hc₁⟩, y, hy, c₂, hc₂⟩ := hk
  have hQB : meshSquare r k ⊆ B := fun v hv i => by
    have h1 := abs_le.1 (huQ i)
    have h2 := abs_le.1 (huB i)
    have h3 := abs_le.1 (hv i)
    simp only [PiLp.zero_apply, sub_zero] at h2 ⊢
    rw [abs_le]; constructor <;> linarith
  have hpre : IsPreconnected (range c₁ ∪ meshSquare r k ∪ range c₂) := by
    refine IsPreconnected.union y (Or.inr hy) ⟨0, by simp⟩ ?_
      (isPreconnected_range c₂.continuous)
    exact IsPreconnected.union x ⟨0, by simp⟩ hx (isPreconnected_range c₁.continuous)
      (convex_closedSquare _ _).isPreconnected
  obtain ⟨v, hv, hvK⟩ := hK _ (by
    rintro v ((⟨t, rfl⟩ | hv) | ⟨t, rfl⟩)
    · exact (hc₁ t).1
    · exact hQB hv
    · exact (hc₂ t).1) hpre (Or.inl (Or.inl ⟨1, by simp⟩)) (Or.inr ⟨1, by simp⟩)
  have hfv : f v = h := (hKF hvK).1
  rcases hv with (⟨t, rfl⟩ | hv) | ⟨t, rfl⟩
  · have : h + c * r ^ γ < f (c₁ t) := (hc₁ t).2
    linarith [hw r hr0]
  · exact ⟨v, hvK, hv⟩
  · have : f (c₂ t) < h - c * r ^ γ := (hc₂ t).2
    linarith [hw r hr0]

/-- The inequality of Cauchy and Schwarz in `[0,∞]`. -/
theorem sq_sum_le {ι : Type*} (s : Finset ι) (N : ι → ℝ≥0∞) :
    (∑ i ∈ s, N i) ^ 2 ≤ s.card * ∑ i ∈ s, N i ^ 2 := by
  have h := ENNReal.inner_le_Lp_mul_Lq s (fun _ => 1) N Real.HolderConjugate.two_two
  simp only [one_mul, ENNReal.rpow_two, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  calc (∑ i ∈ s, N i) ^ 2 ≤ ((s.card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (∑ i ∈ s, N i ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, h2, h2]

/-- "Its box dimension", proof of Corollary 1.1: the bound for the number of squares of side
`3^{-j}`. -/
theorem card_big_squares {f : C(Plane, ℝ)} {γ c h D L : ℝ} (hc : 0 < c) (hL : 0 < L)
    {K : Set Plane} (hKB : K ⊆ closedSquare 0 2) {n j : ℕ} (hjn : j ≤ n)
    (hn : triSide n ≤ 1 / 36)
    (hK : ∀ k ∈ accessibleSet f γ c (triSide n) h, (K ∩ meshSquare (triSide n) k).Nonempty)
    (h1 : ENNReal.ofReal (c * triSide n ^ (-D)) ≤ (accessibleSet f γ c (triSide n) h).encard)
    (h2 : coarseSum f h n j ≤
      ENNReal.ofReal (L * (1 + j) ^ 2 * triSide n ^ (-(2 * D)) * triSide j ^ D)) :
    ENNReal.ofReal (c ^ 2 / (L * (1 + j) ^ 2) * triSide j ^ (-D)) ≤
      ({k | (K ∩ meshSquare (triSide j) k).Nonempty}.encard : ℝ≥0∞) := by
  classical
  have hr := triSide_pos n
  have hl := triSide_pos j
  let M : Finset (Fin 2 → ℤ) :=
    (bigMesh j).filter fun S => (K ∩ meshSquare (triSide j) S).Nonempty
  let N : (Fin 2 → ℤ) → Set (Fin 2 → ℤ) := fun S =>
    {k | meshSquare (triSide n) k ⊆ closedSquare (meshCentre (triSide j) S) (triSide j) ∧
      HasArms f (triSide n) (1 / 4) k h h}
  have hsub : accessibleSet f γ c (triSide n) h ⊆ ⋃ S ∈ M, N S := by
    intro k hk
    obtain ⟨x, hxK, hx⟩ := hK k hk
    have hS := meshSquare_subset hjn k
    refine mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨mem_bigMesh (hKB hxK) (hS hx), x, hxK, hS hx⟩,
      hS, hasArms_of_accessible hc.le hr hn hk⟩
  have h3 : ((accessibleSet f γ c (triSide n) h).encard : ℝ≥0∞) ≤
      ∑ S ∈ M, ((N S).encard : ℝ≥0∞) := by
    have h4 : (⋃ S ∈ M, N S).encard ≤ ∑ S ∈ M, (N S).encard := M.set_encard_biUnion_le N
    calc _ ≤ (((∑ S ∈ M, (N S).encard : ℕ∞)) : ℝ≥0∞) :=
          ENat.toENNReal_mono ((encard_le_encard hsub).trans h4)
      _ = _ := map_sum ENat.toENNRealRingHom _ _
  have h5 : ∑ S ∈ M, ((N S).encard : ℝ≥0∞) ^ 2 ≤ coarseSum f h n j :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h6 : ENNReal.ofReal (c * triSide n ^ (-D)) ^ 2 ≤ M.card *
      ENNReal.ofReal (L * (1 + j) ^ 2 * triSide n ^ (-(2 * D)) * triSide j ^ D) :=
    calc _ ≤ (∑ S ∈ M, ((N S).encard : ℝ≥0∞)) ^ 2 := by gcongr; exact h1.trans h3
      _ ≤ _ := sq_sum_le M _
      _ ≤ _ := by gcongr; exact h5.trans h2
  have hMle : (M.card : ℝ≥0∞) ≤
      ({k | (K ∩ meshSquare (triSide j) k).Nonempty}.encard : ℝ≥0∞) := by
    have : (M : Set (Fin 2 → ℤ)).encard ≤
        {k | (K ∩ meshSquare (triSide j) k).Nonempty}.encard :=
      encard_le_encard fun S hS => (Finset.mem_filter.1 hS).2
    rw [encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast ENat.toENNReal_mono this
  refine le_trans ?_ hMle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (c * triSide n ^ (-D)) ^ 2 = c ^ 2 * triSide n ^ (-(2 * D)) := by
    rw [mul_pow, ← Real.rpow_natCast (triSide n ^ (-D)), ← Real.rpow_mul hr.le]
    congr 2; push_cast; ring
  have hR : 0 < triSide n ^ (-(2 * D)) := by positivity
  have h7 : c ^ 2 ≤ M.card * (L * (1 + j) ^ 2 * triSide j ^ D) := by
    refine le_of_mul_le_mul_right ?_ hR
    rw [← e1]; refine h6.trans (le_of_eq (by ring))
  rw [Real.rpow_neg hl.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    mul_inv_le_iff₀ (by positivity)]
  exact h7.trans (le_of_eq (by ring))

/-- Constants and powers of `j` are absorbed by a small power of `3^j`. -/
theorem eventually_poly_le (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, A * (1 + (j : ℝ)) ^ 2 ≤ (3 : ℝ) ^ (j * ε) := by
  have h3 : (1 : ℝ) < (3 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 h3).const_mul (4 * |A|)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with j hj hj1
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hp : (0 : ℝ) < ((3 : ℝ) ^ ε) ^ j := by positivity
  rw [← mul_div_assoc, div_lt_one hp] at hj
  have e : (3 : ℝ) ^ (j * ε) = ((3 : ℝ) ^ ε) ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [e]
  calc A * (1 + (j : ℝ)) ^ 2 ≤ |A| * (2 * j) ^ 2 := by
        gcongr
        · exact le_abs_self A
        · linarith
    _ = 4 * |A| * j ^ 2 := by ring
    _ ≤ _ := hj.le

/-- Proof of Corollary 1.1: if the bounds of (iv) and (7.17) hold together for infinitely many `r`,
there is a contour of lower box dimension at least `D`. -/
theorem exists_contour_lower (hB : BoxDimension.Stmt) {f : C(Plane, ℝ)} {γ c h D L : ℝ}
    (hc : 0 < c) (hL : 0 < L)
    (H : ∃ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c * triSide n ^ (-D)) ≤ (accessibleSet f γ c (triSide n) h).encard ∧
      ∀ j ≤ n, coarseSum f h n j ≤
        ENNReal.ofReal (L * (1 + j) ^ 2 * triSide n ^ (-(2 * D)) * triSide j ^ D)) :
    ∃ K, IsContour f K ∧ LowerBoxDimGE K D := by
  have hne : ∀ n : ℕ, ENNReal.ofReal (c * triSide n ^ (-D)) ≤
      (accessibleSet f γ c (triSide n) h).encard →
      (accessibleSet f γ c (triSide n) h).Nonempty := fun n hn => by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have := triSide_pos n
    rw [hcon, encard_empty, ENat.toENNReal_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hn
    exact absurd hn (not_le.2 (by positivity))
  obtain ⟨n₀, hn₀, -⟩ := H.exists
  obtain ⟨K, hKc, hKB, hKh, hK⟩ := exists_common_level (r₀ := triSide n₀) hc.le
    (triSide_pos _).le (hne _ hn₀)
  obtain ⟨x, hx⟩ := hKc.nonempty
  refine ⟨connectedComponentIn {y | f y = f x} x, ⟨x, rfl⟩, ?_⟩
  have hsub : K ⊆ connectedComponentIn {y | f y = f x} x :=
    hKc.isPreconnected.subset_connectedComponentIn hx fun y hy => by
      change f y = f x
      rw [hKh y hy, hKh x hx]
  have hsmall : ∀ᶠ n : ℕ in atTop, triSide n ≤ 1 / 36 := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have h1 := triSide_eq hn
    have h2 : triSide 4 = 1 / 81 := by rw [triSide]; norm_num
    have h3 : (1 : ℝ) ≤ 3 ^ (n - 4) := one_le_pow₀ (by norm_num)
    have h4 := triSide_pos n
    nlinarith
  rw [(hB _ _).2.1]
  intro ε hε
  filter_upwards [eventually_poly_le (L / c ^ 2) hε] with j hj
  obtain ⟨n, ⟨h1, h2⟩, h3, h4⟩ := (H.and_eventually (hsmall.and (eventually_ge_atTop j))).exists
  have h5 := card_big_squares hc hL hKB h4 h3 (hK _ (triSide_pos n).le (by linarith)) h1 (h2 j h4)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h5.trans (ENat.toENNReal_mono (encard_le_encard
    fun k hk => hk.mono (inter_subset_inter_left _ hsub))))
  have e : triSide j ^ (-D) = (3 : ℝ) ^ (j * (D - ε)) * (3 : ℝ) ^ (j * ε) := by
    rw [triSide, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  rw [e]
  have h6 : 0 < (3 : ℝ) ^ (j * (D - ε)) := by positivity
  have h7 : 1 ≤ c ^ 2 / (L * (1 + j) ^ 2) * (3 : ℝ) ^ (j * ε) := by
    calc (1 : ℝ) = c ^ 2 / (L * (1 + j) ^ 2) * (L / c ^ 2 * (1 + (j : ℝ)) ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  calc (3 : ℝ) ^ (j * (D - ε)) ≤ (3 : ℝ) ^ (j * (D - ε)) *
        (c ^ 2 / (L * (1 + j) ^ 2) * (3 : ℝ) ^ (j * ε)) := le_mul_of_one_le_right h6.le h7
    _ = _ := by ring

end PlanarASD
