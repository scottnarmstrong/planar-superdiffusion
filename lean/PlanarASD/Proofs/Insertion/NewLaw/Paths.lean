module

public import PlanarASD.Statements.Insertion.Sites
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PlanarASD.Proofs.Insertion.AssemblyRareTools
import PlanarASD.Proofs.Insertion.NewLaw.Geometry
import PlanarASD.Proofs.Insertion.Shores.Scales

/-! # The new stream shows the sites

Proof of `NewPaths.Stmt`, (10.15), proof of Lemma 10.8. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

open NewLaw

theorem NewLaw.zoom_apply (γ : ℝ) (y : Plane) (R : ℝ) (f : C(Plane, ℝ)) (x : Plane) :
    zoom γ y R f x = R ^ (-γ) * f (y + R • x) := rfl

/-- In the disk the new stream is `b + R^γ ĝ((x - y)/R)`, proof of Lemma 10.8. -/
theorem NewLaw.newLocal_eq {γ b R : ℝ} (hR : 0 < R) (y : Plane) (f Y Y' : C(Plane, ℝ)) (x : Plane) :
    b + R ^ γ * newLocal γ b y R f Y Y' x =
      f (y + R • x) + (Y' (y + R • x) - Y (y + R • x)) := by
  have h : R ^ γ * R ^ (-γ) = 1 := by
    rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
  have e : newLocal γ b y R f Y Y' x =
      R ^ (-γ) * (f (y + R • x) - b - Y (y + R • x) + Y' (y + R • x)) := by
    simp only [newLocal, ContinuousMap.add_apply, ContinuousMap.sub_apply, zoom_apply,
      ContinuousMap.const_apply]
    ring
  rw [e, ← mul_assoc, h]
  ring

/-- Many squares near a site, proof of Lemma 10.8. -/
private theorem many_squares {D : RareData} {F g : C(Plane, ℝ)} {κ₂ M₃ c₁ γ α a R L b : ℝ}
    {y q q' : Plane} {k n : Fin 2 → ℤ} (ha : 0 < a) (hR : 54 * a ≤ R) (hRL : 2 * R ≤ L)
    (hy : y ∈ meshSquare L k) (hyn : ∀ i, y i = a * n i)
    (hF : ∀ x ∈ Metric.closedBall (0 : Plane) 2, F (y + R • x) = b + R ^ γ * g x)
    (hB : Metric.closedBall y (2 * R) ⊆ D.B)
    (hg : HasInsertion κ₂ M₃ c₁ γ α (27 * a / R) q q' g) (hκ : c₁ * a ^ γ ≤ κ₂ * R ^ γ)
    (hp : JoinedIn (D.B ∩ {x | b + c₁ * a ^ γ < F x}) (y + R • q) D.p)
    (hq : JoinedIn (D.B ∩ {x | F x < b - c₁ * a ^ γ}) (y + R • q') D.q) :
    ENNReal.ofReal (c₁ * (27 * a / R) ^ (-(2 - γ - α))) ≤
      ((accessibleIn D F (c₁ * a ^ γ) a b (bigSite L 2 k)).encard : ℝ≥0∞) := by
  have hR0 : 0 < R := by linarith
  have hRγ : 0 < R ^ γ := by positivity
  set r := 27 * a / R with hr
  have hra : R / 27 * r = a := by rw [hr]; field_simp
  have hTB : ∀ x ∈ Metric.closedBall (0 : Plane) 2, y + R • x ∈ D.B := fun x hx => hB (by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR0.le]
    rw [mem_closedBall_zero_iff] at hx
    nlinarith)
  have hsq : ∀ x ∈ closedSquare (0 : Plane) 2, (1 / 27 : ℝ) • x ∈ Metric.closedBall (0 : Plane) 2 :=
    fun x hx => by
      have h1 : ‖x‖ ≤ 2 * 1 := norm_le_two_mul fun i => by simpa using hx i
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
  have hpow : R ^ γ * (1 / 27 : ℝ) ^ γ * r ^ γ = a ^ γ := by
    rw [← Real.mul_rpow hR0.le (by norm_num), ← Real.mul_rpow (by positivity) (by positivity),
      ← hra]
    ring_nf
  have hzoom : ∀ x, R ^ γ * g ((1 / 27 : ℝ) • x) =
      R ^ γ * (1 / 27 : ℝ) ^ γ * zoom γ 0 (1 / 27) g x := fun x => by
    have h1 : (1 / 27 : ℝ) ^ γ * (1 / 27 : ℝ) ^ (-γ) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    rw [zoom_apply, zero_add, ← mul_assoc, mul_assoc (R ^ γ), h1, mul_one]
  have hpp : 0 < R ^ γ * (1 / 27 : ℝ) ^ γ := by positivity
  have hT : Continuous fun x : Plane => y + R • (1 / 27 : ℝ) • x := by fun_prop
  have hT' : Continuous fun x : Plane => y + R • x := by fun_prop
  have hTm : ∀ (k' : Fin 2 → ℤ) (x : Plane), x ∈ meshSquare r k' →
      y + R • (1 / 27 : ℝ) • x ∈ meshSquare a (k' + n) := fun k' x hx => by
    rw [mem_meshSquare] at hx ⊢
    intro i
    obtain ⟨h1, h2⟩ := hx i
    have h3 : (y + R • (1 / 27 : ℝ) • x) i = a * n i + R / 27 * x i := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hyn]
      ring
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ R / 27)
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ R / 27)
    rw [← mul_assoc, hra] at h4 h5
    rw [h3, Pi.add_apply]
    push_cast
    constructor <;> linarith
  refine hg.pattern.trans (ENat.toENNReal_mono ?_)
  have hinj : Function.Injective fun k' : Fin 2 → ℤ => k' + n := add_left_injective n
  rw [← hinj.encard_image]
  refine encard_le_encard ?_
  rintro _ ⟨k', ⟨⟨x₀, hx₀, hx₀'⟩, ⟨x, hx, hxe⟩, ⟨x', hx', hxe'⟩⟩, rfl⟩
  refine ⟨fun u hu i => ?_, ⟨_, hTm k' x hx, ?_⟩, ⟨_, hTm k' x' hx', ?_⟩⟩
  · have h1 := mem_meshSquare.1 hu i
    have h2 := mem_meshSquare.1 (hTm k' x₀ hx₀) i
    have h3 : (y + R • (1 / 27 : ℝ) • x₀) i = y i + R / 27 * x₀ i := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h4 := abs_le.1 (hx₀' i)
    have h5 := abs_le.1 (hy i)
    rw [PiLp.zero_apply, sub_zero] at h4
    rw [h3] at h2
    have h6 := mul_le_mul_of_nonneg_left h4.1 (by positivity : 0 ≤ R / 27)
    have h7 := mul_le_mul_of_nonneg_left h4.2 (by positivity : 0 ≤ R / 27)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]
  · have h1 := joinedIn_image (G := D.B ∩ {x | b + c₁ * a ^ γ < F x}) hxe hT fun z hz => by
      have h2 := hsq z hz.1
      refine ⟨hTB _ h2, ?_⟩
      have h3 : 0 + c₁ * r ^ γ < zoom γ 0 (1 / 27) g z := hz.2
      have h4 := mul_lt_mul_of_pos_left h3 hpp
      change b + _ < F _
      rw [hF _ h2, hzoom, ← hpow]
      linarith
    refine h1.trans ((joinedIn_image hg.join_above hT' fun z hz => ?_).trans hp)
    refine ⟨hTB _ hz.1, ?_⟩
    have h3 : κ₂ < g z := hz.2
    change b + _ < F _
    rw [hF _ hz.1]
    nlinarith
  · have h1 := joinedIn_image (G := D.B ∩ {x | F x < b - c₁ * a ^ γ}) hxe' hT fun z hz => by
      have h2 := hsq z hz.1
      refine ⟨hTB _ h2, ?_⟩
      have h3 : zoom γ 0 (1 / 27) g z < 0 - c₁ * r ^ γ := hz.2
      have h4 := mul_lt_mul_of_pos_left h3 hpp
      change F _ < b - _
      rw [hF _ h2, hzoom, ← hpow]
      linarith
    rw [smul_neg] at h1
    refine h1.trans ((joinedIn_image hg.join_below hT' fun z hz => ?_).trans hq)
    refine ⟨hTB _ hz.1, ?_⟩
    have h3 : g z < -κ₂ := hz.2
    change F _ < b - _
    rw [hF _ hz.1]
    nlinarith

/-- `y ∈ L₁ ℤ² ⊆ a ℤ²`, proof of Lemma 10.8. -/
private theorem lattice_mesh {a L : ℝ} (ha : IsTriadic a) (hL0 : 0 < L) (hL : L ≤ 1 / 27)
    (haL : a ≤ (3 * L) ^ 4) {y : Plane} (hy : y ∈ siteLattice L) :
    ∃ n : Fin 2 → ℤ, ∀ i, y i = a * n i := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨-, -, h1⟩ := triadicFloor_spec (Real.rpow_pos_of_pos hL0 (13 / 10))
  have h2 : L ^ 2 ≤ L ^ (13 / 10 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hL0 (by linarith) (by norm_num)
  have h3 : a ≤ triadicFloor (L ^ (13 / 10 : ℝ)) := by
    have h4 : L ^ 2 ≤ 1 / 729 := by nlinarith
    have h5 : (3 * L) ^ 4 = 81 * L ^ 2 * L ^ 2 := by ring
    nlinarith [sq_nonneg L]
  obtain ⟨e, rfl⟩ := ha
  unfold triadicFloor at h3 hm
  set e' := Int.log 3 (L ^ (13 / 10 : ℝ))
  have h6 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h3
  refine ⟨fun i => 3 ^ (e' - e).toNat * m i, fun i => ?_⟩
  rw [hm i]
  push_cast
  rw [← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by lia), ← zpow_add₀ (by norm_num)]
  congr 2
  lia

/-- `m ≤ c₁ r_j^{-D}`, proof of Lemma 10.8. -/
private theorem siteCount_le {c₁ γ α L a R : ℝ} (hc₁ : 0 < c₁) (hD : 0 ≤ 2 - γ - α) (ha : 0 < a)
    (hL : 0 < L) (hR : L ^ (6 / 5 : ℝ) ≤ R) :
    siteCount c₁ γ α L a ≤ c₁ * (27 * a / R) ^ (-(2 - γ - α)) := by
  have hR0 : 0 < R := (Real.rpow_pos_of_pos hL _).trans_le hR
  rw [siteCount, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right hR (by positivity)) hD) hc₁.le

/-- The stream on the disk of a ready site, proof of Lemma 10.8. -/
theorem NewLaw.abs_sub_le_of_ready {d : SiteData} {D : RareData} {Λ : Set Plane}
    {γ w L b : ℝ} {f Y : C(Plane, ℝ)} {i : Site} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hM : 1 ≤ d.M₀)
    (hζ : d.ζ ≤ 1) (hR : 0 < i.2.2) (h : IsReady d D Λ γ w L b f Y i) :
    ∀ x ∈ Metric.closedBall i.2.1 (2 * i.2.2), |f x - b| ≤ (2 * d.M₀ + 1) * i.2.2 ^ γ := by
  intro x hx
  set y := i.2.1
  set R := i.2.2
  have hRγ : 0 < R ^ γ := by positivity
  set v : Plane := R⁻¹ • (x - y) with hv
  have hxv : y + R • v = x := by rw [hv, smul_inv_smul₀ hR.ne', add_sub_cancel]
  have hv2 : ‖v‖ ≤ 2 := by
    rw [mem_closedBall_iff_norm] at hx
    rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
    linarith
  have h1 := h.typical.holder v (mem_closedBall_zero_iff.2 hv2) 0 (by simp)
  have e1 : rebase γ y R f v - rebase γ y R f 0 = R ^ (-γ) * (f x - f y) := by
    simp only [rebase, ContinuousMap.coe_mk, smul_zero, add_zero, sub_self, mul_zero, sub_zero, hxv]
  rw [e1, sub_zero, abs_mul, abs_of_pos (by positivity), Real.rpow_neg hR.le,
    inv_mul_le_iff₀ hRγ] at h1
  have h2 : ‖v‖ ^ (γ / 2) ≤ 2 := by
    calc ‖v‖ ^ (γ / 2) ≤ 2 ^ (γ / 2) :=
          Real.rpow_le_rpow (norm_nonneg _) hv2 (by linarith [hγ.1])
      _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ.2])
      _ = 2 := Real.rpow_one 2
  have h3 := h.near
  have h4 : R ^ γ * (d.M₀ * ‖v‖ ^ (γ / 2)) ≤ R ^ γ * (d.M₀ * 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith)) hRγ.le
  have h5 : d.ζ / 4 * R ^ γ ≤ 1 * R ^ γ := mul_le_mul_of_nonneg_right (by linarith) hRγ.le
  have h6 := abs_sub_le (f x) (f y) b
  linarith

/-- Step `u.new.paths`, (10.15), proof of Lemma 10.8. -/
theorem NewPaths.proof : NewPaths.Stmt := by
  intro φ μ _ _ _ γ hγ α c₁ hα hα1 hc₁ d hd D hD ω hω κ₂ M₃ hκ₂
  have hM₀ := hd.one_le_M₀
  set K := 54 + 4 * (2 * d.M₀ + 1) + 4 * |M₃| + 1 / κ₂ with hK
  have hκ' : 0 < 1 / κ₂ := by positivity
  have hM₃ := abs_nonneg M₃
  obtain ⟨a₀, ha₀, hsc⟩ := ScalesOrder.proof γ hγ ω hω c₁ K hc₁ (by positivity)
  obtain ⟨a₂, ha₂, hsmall⟩ := exists_siteScale_le hω.1
    (lt_min (div_pos hD.c_pos (by norm_num : (0 : ℝ) < 30)) (by norm_num : (0 : ℝ) < 1 / 27))
  refine ⟨min a₀ a₂, lt_min ha₀.1 ha₂, ?_⟩
  intro a hat haa Λ b k i q q' f Y Y' L w m hsites hsep hready hY hins hfew
  have ha : 0 < a := by obtain ⟨e, rfl⟩ := hat; positivity
  have hLt := siteScale_spec (ω := ω) ha
  have hL0 : 0 < L := by
    obtain ⟨e, he⟩ := hLt.1
    change 0 < siteScale ω a
    rw [he]
    positivity
  obtain ⟨haL, -, hR⟩ := hsc a ⟨ha, haa.trans (min_le_left _ _)⟩
  have hLs := hsmall a ha (haa.trans (min_le_right _ _))
  have hLc : 30 * L ≤ D.c := by
    have := hLs.trans (min_le_left _ _)
    change L ≤ _ at this
    linarith
  have hL9 : L ≤ 1 / 27 := hLs.trans (min_le_right _ _)
  have hw0 : 0 < w := by positivity
  set τ := saddleGap γ L with hτ
  obtain ⟨hVB, hpV, hqV⟩ := Vp_subset hD
  -- the disks and the squares
  have hRj : ∀ j, 54 * a ≤ (i j).2.2 ∧ 2 * (i j).2.2 ≤ L ∧ w ≤ κ₂ * (i j).2.2 ^ γ ∧
      (2 * d.M₀ + 1) * (i j).2.2 ^ γ ≤ τ / 4 ∧ M₃ * (i j).2.2 ^ γ ≤ τ / 4 ∧ w ≤ τ / 4 := by
    intro j
    obtain ⟨h1, h2, h3, h4, -⟩ := hR (i j).2.2 (hsites j).2.2
    have hR0 : 0 < (i j).2.2 := by
      have h5 : 0 < K := by positivity
      nlinarith
    have hRγ : 0 < (i j).2.2 ^ γ := by positivity
    change K * w ≤ _ at h3
    change K * _ ≤ τ at h4
    change K * _ ≤ L at h2
    have hle : ∀ t v : ℝ, t ≤ K → 0 < v → t * v ≤ K * v := fun t v h hv =>
      mul_le_mul_of_nonneg_right h hv.le
    have e1 := hle 54 a (by rw [hK]; linarith) ha
    have e2 := hle 2 _ (by rw [hK]; linarith) hR0
    have e3 := hle (1 / κ₂) w (by rw [hK]; linarith) hw0
    have e4 := hle (4 * (2 * d.M₀ + 1)) _ (by rw [hK]; linarith) hRγ
    have e5 := hle (4 * |M₃|) _ (by rw [hK]; linarith) hRγ
    have e6 := hle 1 w (by rw [hK]; linarith) hw0
    have e7 := hle 4 _ (by rw [hK]; linarith) hRγ
    have e8 := mul_le_mul_of_nonneg_right (le_abs_self M₃) hRγ.le
    refine ⟨e1.trans h1, e2.trans h2, ?_, by linarith, by linarith, by linarith⟩
    rw [one_div, inv_mul_le_iff₀ hκ₂] at e3
    exact e3.trans (mul_le_mul_of_nonneg_left h3 hκ₂.le)
  have hR0 : ∀ j, 0 < (i j).2.2 := fun j => by linarith [(hRj j).1]
  let z : Fin k → Plane := fun j => meshCentre L (i j).1
  let y : Fin k → Plane := fun j => (i j).2.1
  let R : Fin k → ℝ := fun j => (i j).2.2
  let u : Fin k → C(Plane, ℝ) := fun j => Y' j - Y j
  have hVj : ∀ j, closedSquare (z j) (20 * L) ⊆ D.Vp := fun j =>
    bigSite_subset_Vp hL0 hLc (hsites j).1 le_rfl
  have hyS : ∀ j, y j ∈ closedSquare (z j) L := fun j => (hsites j).2.1.1
  have hdis : Pairwise fun j l =>
      Disjoint (closedSquare (z j) (20 * L)) (closedSquare (z l) (20 * L)) := fun j l hjl =>
    (hsep hjl).mono (square_mono (by linarith)) (square_mono (by linarith))
  have hball : ∀ j, Metric.closedBall (y j) (2 * R j) ⊆ closedSquare (z j) (20 * L) := fun j =>
    closedBall_subset_square (hyS j) (by
      have := (hRj j).2.1
      change L + 2 * (2 * (i j).2.2) ≤ _
      linarith)
  have hu : ∀ j x, 2 * R j ≤ dist x (y j) → u j x = 0 := fun j x hx => by
    have h1 : (2 - d.ρ₀ / 8) * (i j).2.2 ≤ dist x (i j).2.1 := by
      refine le_trans ?_ hx
      change _ ≤ 2 * (i j).2.2
      nlinarith [hR0 j, hd.rho.1]
    simp only [u, ContinuousMap.sub_apply, (hY j x h1).1, (hY j x h1).2, sub_zero]
  have hloc : ∀ j, ∀ x ∈ Metric.closedBall (0 : Plane) 2, f (y j + R j • x) + u j (y j + R j • x) =
      b + R j ^ γ * newLocal γ b (y j) (R j) f (Y j) (Y' j) x := fun j x _ => by
    rw [newLocal_eq (hR0 j)]
    rfl
  have hbd : ∀ j, ∀ x ∈ Metric.closedBall (y j) (2 * R j),
      |f x - b| ≤ τ / 4 ∧ |f x + u j x - b| ≤ τ / 4 := by
    intro j x hx
    refine ⟨(abs_sub_le_of_ready hγ hM₀ (by linarith [hd.zeta.2]) (hR0 j) (hready j).1 x hx).trans
      (hRj j).2.2.2.1, ?_⟩
    have hv : ((R j)⁻¹ • (x - y j)) ∈ Metric.closedBall (0 : Plane) 2 := by
      rw [mem_closedBall_iff_norm] at hx
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hR0 j).le,
        inv_mul_le_iff₀ (hR0 j)]
      change ‖x - y j‖ ≤ R j * 2
      linarith
    have h1 := hloc j _ hv
    rw [smul_inv_smul₀ (hR0 j).ne', add_sub_cancel] at h1
    rw [h1, add_sub_cancel_left, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hR0 j) _), mul_comm]
    exact (mul_le_mul_of_nonneg_right ((hins j).bound _ hv)
      (Real.rpow_pos_of_pos (hR0 j) _).le).trans (hRj j).2.2.2.2.1
  have hchange := fun (hwτ : w ≤ τ / 4) (G : Set Plane) (hG : G ⊆ D.B) (p p' : Plane)
      (hp : p ∈ D.B) (hp' : p' ∈ D.B) => change_all (fun j => (hVj j).trans hVB)
    (fun j => (hready j).1.stable) hyS (fun j => (hRj j).2.1) hdis hu hbd hw0.le hwτ hG hp hp'
  set F : C(Plane, ℝ) := f + ∑ j, u j with hF
  have hFj : ∀ j, ∀ x ∈ closedSquare (z j) (20 * L), F x = f x + u j x := fun j x hx => by
    rw [hF, ContinuousMap.add_apply, ContinuousMap.sum_apply, Finset.sum_eq_single j]
    · intro l _ hl
      exact hu l x (le_of_not_ge fun h => disjoint_left.1 (hdis hl) (hball l h) hx)
    · simp
  have hD0 : 0 ≤ 2 - γ - α := by linarith [hγ.2]
  -- the paths outside the disks
  have hpaths : ∀ j, JoinedIn (D.B ∩ {x | b + w < F x}) (y j + R j • q j) D.p ∧
      JoinedIn (D.B ∩ {x | F x < b - w}) (y j + R j • q' j) D.q := by
    classical
    intro j
    have hacc := (hready j).2
    set G := D.B \ Metric.ball (y j) (2 * R j) with hG
    have hGs : ∀ l ∈ Finset.univ.erase j, closedSquare (z l) (20 * L) ⊆ G := fun l hl x hx =>
      ⟨hVB (hVj l hx), fun h => disjoint_left.1 (hdis (Finset.ne_of_mem_erase hl)) hx
        (hball j (Metric.ball_subset_closedBall h))⟩
    have hq2 : ∀ v : Plane, ‖v‖ = 2 → y j + R j • v ∈ Metric.closedBall (y j) (2 * R j) :=
      fun v hv => by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hv,
          Real.norm_of_nonneg (hR0 j).le, mul_comm]
    have hqs : ∀ v : Plane, ‖v‖ = 2 → ∀ l ∈ Finset.univ.erase j,
        y j + R j • v ∉ closedSquare (z l) (20 * L) := fun v hv l hl h =>
      disjoint_left.1 (hdis (Finset.ne_of_mem_erase hl)) h (hball j (hq2 v hv))
    have hFG : ∀ x ∈ G, F x = (f + ∑ l ∈ Finset.univ.erase j, u l) x := fun x hx => by
      rw [hF, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [ContinuousMap.add_apply]
      rw [hu j x (not_lt.1 fun h => hx.2 h), zero_add]
    have n1 := hd.net_norm _ hacc.mem.1
    have n2 := hd.net_norm _ hacc.mem.2
    have hwτ := (hRj j).2.2.2.2.2
    have e1 : (D.B ∩ {x | b + w < f x}) \ Metric.ball (y j) (2 * R j) = G ∩ {x | b + w < f x} := by
      ext x
      simp only [hG, mem_sdiff, mem_inter_iff]
      tauto
    have e2 : (D.B ∩ {x | f x < b - w}) \ Metric.ball (y j) (2 * R j) = G ∩ {x | f x < b - w} := by
      ext x
      simp only [hG, mem_sdiff, mem_inter_iff]
      tauto
    have j1 : JoinedIn (G ∩ {x | b + w < f x}) (y j + R j • q j) D.p := e1 ▸ hacc.join_above
    have j2 : JoinedIn (G ∩ {x | f x < b - w}) (y j + R j • q' j) D.q := e2 ▸ hacc.join_below
    have c1 := (hchange hwτ G sdiff_subset _ D.p j1.source_mem.1.1 hD.p_mem _ hGs fun l hl =>
      ⟨hqs _ n1 l hl, fun h => hpV (hVj l h)⟩).1.1 j1
    have c2 := (hchange hwτ G sdiff_subset _ D.q j2.source_mem.1.1 hD.q_mem _ hGs fun l hl =>
      ⟨hqs _ n2 l hl, fun h => hqV (hVj l h)⟩).2.1 j2
    refine ⟨c1.mono fun x hx => ⟨hx.1.1, ?_⟩, c2.mono fun x hx => ⟨hx.1.1, ?_⟩⟩
    · change b + w < F x
      rw [hFG x hx.1]
      exact hx.2
    · change F x < b - w
      rw [hFG x hx.1]
      exact hx.2
  change ShowsSites D w a L m b i F
  refine ⟨fun j => ?_, lt_of_le_of_lt (ENat.toENNReal_mono (encard_le_encard ?_)) hfew⟩
  · obtain ⟨n, hn⟩ := lattice_mesh hat hL0 hL9 haL (hsites j).2.1.2
    refine (ENNReal.ofReal_le_ofReal (siteCount_le hc₁ hD0 ha hL0 (hsites j).2.2.2.1)).trans ?_
    refine many_squares ha (hRj j).1 (hRj j).2.1 (hsites j).2.1.1 hn (fun x hx => ?_)
      ((hball j).trans ((hVj j).trans hVB)) (hins j) (hRj j).2.2.1 (hpaths j).1 (hpaths j).2
    have hm : (i j).2.1 + (i j).2.2 • x ∈ Metric.closedBall (y j) (2 * R j) := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hR0 j).le,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hx) (hR0 j).le
    rw [hFj j _ (hball j hm)]
    exact hloc j x hx
  · rintro κ ⟨⟨hκV, ⟨x, hx, hxp⟩, ⟨x', hx', hxq⟩⟩, hκd⟩
    refine ⟨hκV, ?_⟩
    rcases k.eq_zero_or_pos with rfl | hk
    · have e : F = f := by rw [hF]; simp
      rw [e] at hxp hxq
      exact ⟨⟨x, hx, hxp⟩, ⟨x', hx', hxq⟩⟩
    have hwτ := (hRj ⟨0, hk⟩).2.2.2.2.2
    exact ⟨⟨x, hx, (hchange hwτ D.B Subset.rfl x D.p hxp.source_mem.1 hD.p_mem Finset.univ
        (fun l _ => (hVj l).trans hVB) fun l _ => ⟨disjoint_left.1 (hκd l) hx,
          fun h => hpV (hVj l h)⟩).1.2 hxp⟩,
      ⟨x', hx', (hchange hwτ D.B Subset.rfl x' D.q hxq.source_mem.1 hD.q_mem Finset.univ
        (fun l _ => (hVj l).trans hVB) fun l _ => ⟨disjoint_left.1 (hκd l) hx',
          fun h => hqV (hVj l h)⟩).2.2 hxq⟩⟩

end PlanarASD
