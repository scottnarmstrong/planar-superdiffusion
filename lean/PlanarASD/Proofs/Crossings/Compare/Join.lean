module

public import PlanarASD.Statements.Crossings.Access
public import PlanarASD.Statements.Crossings.Ratio
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.Compare.Annulus

/-! # Joining two crossings with good ends

The deterministic part of the lower bound of Proposition 6.1 (i): rescaling of the
paths, the values of the stream near the ends of the two crossings, and the shift along the curves
of Lemma 6.7 which joins them. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarASD.Compare

/-- A path which starts on the circle of radius `r` and leaves the disk of radius `s` has a first
part which crosses `K(r,s)`. -/
theorem exists_first_point {V : Set Plane} {r R s : ℝ} (hrs : r ≤ s) {x y : Plane}
    (hx : ‖x‖ = r) (hy : s ≤ ‖y‖) (h : JoinedIn (annulus 0 r R ∩ V) x y) :
    ∃ z : Plane, ‖z‖ = s ∧ JoinedIn (annulus 0 r s ∩ V) x z ∧
      JoinedIn (annulus 0 r R ∩ V) z y := by
  set g : C(ℝ, Plane) := h.somePath.extend with hg
  have hgc : Continuous g := g.continuous
  have hgU : ∀ t, g t ∈ annulus 0 r R ∩ V := fun t => by
    have : g t ∈ range h.somePath := by
      rw [← Path.extend_range]
      exact mem_range_self t
    obtain ⟨u, hu⟩ := this
    exact hu ▸ h.somePath_mem u
  have hg0 : g 0 = x := h.somePath.extend_zero
  have hg1 : g 1 = y := h.somePath.extend_one
  set S : Set ℝ := Icc 0 1 ∩ {t | s ≤ ‖g t‖} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hgc.norm)
  have h1S : (1 : ℝ) ∈ S := by
    refine ⟨right_mem_Icc.2 zero_le_one, ?_⟩
    change s ≤ ‖g 1‖
    rwa [hg1]
  set t₀ := sInf S with ht₀
  have ht : t₀ ∈ S := hSc.sInf_mem ⟨1, h1S⟩
  have hlt : ∀ t ∈ Ico 0 t₀, ‖g t‖ < s := fun t ht' => by
    by_contra hle
    exact absurd (csInf_le hSc.bddBelow
      (show t ∈ S from ⟨⟨ht'.1, ht'.2.le.trans ht.1.2⟩, not_lt.1 hle⟩)) (not_le.2 ht'.2)
  have hle : ∀ t ∈ Icc 0 t₀, ‖g t‖ ≤ s := by
    rcases eq_or_lt_of_le ht.1.1 with h0 | h0
    · intro t ht'
      rw [← h0] at ht'
      have : t = 0 := le_antisymm ht'.2 ht'.1
      rw [this, hg0, hx]
      exact hrs
    · have hcl : Icc 0 t₀ ⊆ {t | ‖g t‖ ≤ s} := by
        rw [← closure_Ico h0.ne]
        exact closure_minimal (fun t ht' => (hlt t ht').le)
          (isClosed_le hgc.norm continuous_const)
      exact hcl
  have heq : ‖g t₀‖ = s := le_antisymm (hle t₀ (right_mem_Icc.2 ht.1.1)) ht.2
  have hpath : ∀ u v : ℝ, u ≤ v → JoinedIn (g '' Icc u v) (g u) (g v) := fun u v huv =>
    (((convex_Icc u v).isPathConnected (nonempty_Icc.2 huv)).image hgc).joinedIn _
      (mem_image_of_mem _ (left_mem_Icc.2 huv)) _ (mem_image_of_mem _ (right_mem_Icc.2 huv))
  refine ⟨g t₀, heq, ?_, ?_⟩
  · have h1 := hpath 0 t₀ ht.1.1
    rw [hg0] at h1
    refine h1.mono (image_subset_iff.2 fun t ht' => ⟨⟨?_, ?_⟩, (hgU t).2⟩)
    · exact (hgU t).1.1
    · rw [sub_zero]
      exact hle t ht'
  · have h1 := hpath t₀ 1 ht.1.2
    rw [hg1] at h1
    exact h1.mono (image_subset_iff.2 fun t _ => hgU t)

private theorem mem_scale_iff {γ ρ a b h : ℝ} (hρ : 0 < ρ) (σ : ℤˣ) (f : C(Plane, ℝ))
    (x : Plane) : ρ • x ∈ annulus 0 (ρ * a) (ρ * b) ∩ signAbove 0 σ f (ρ ^ γ * h) ↔
      x ∈ annulus 0 a b ∩ signAbove 0 σ (rebase γ 0 ρ f) h := by
  have hv : ((σ : ℤ) : ℝ) * (rebase γ 0 ρ f x - rebase γ 0 ρ f 0) =
      (ρ ^ γ)⁻¹ * (((σ : ℤ) : ℝ) * (f (ρ • x) - f 0)) := by
    change ((σ : ℤ) : ℝ) * (ρ ^ (-γ) * (f (0 + ρ • x) - f 0) -
      ρ ^ (-γ) * (f (0 + ρ • (0 : Plane)) - f 0)) = _
    rw [smul_zero, add_zero, zero_add, sub_self, mul_zero, sub_zero, Real.rpow_neg hρ.le]
    ring
  simp only [mem_inter_iff, annulus, signAbove, mem_ofPred_eq, sub_zero, norm_smul,
    Real.norm_eq_abs, abs_of_pos hρ, mul_le_mul_iff_right₀ hρ, hv]
  rw [lt_inv_mul_iff₀ (Real.rpow_pos_of_pos hρ γ)]

/-- A path for the rescaled stream is a path for the stream. -/
theorem joinedIn_of_rebase {γ ρ a b h : ℝ} (hρ : 0 < ρ) {σ : ℤˣ} {f : C(Plane, ℝ)} {x y : Plane}
    (hj : JoinedIn (annulus 0 a b ∩ signAbove 0 σ (rebase γ 0 ρ f) h) x y) :
    JoinedIn (annulus 0 (ρ * a) (ρ * b) ∩ signAbove 0 σ f (ρ ^ γ * h)) (ρ • x) (ρ • y) := by
  refine (hj.map (continuous_const_smul ρ).continuousOn).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (mem_scale_iff hρ σ f v).2 hv

/-- A path for the stream is a path for the rescaled stream. -/
theorem joinedIn_rebase {γ ρ a b h : ℝ} (hρ : 0 < ρ) {σ : ℤˣ} {f : C(Plane, ℝ)} {x y : Plane}
    (hj : JoinedIn (annulus 0 (ρ * a) (ρ * b) ∩ signAbove 0 σ f (ρ ^ γ * h)) x y) :
    JoinedIn (annulus 0 a b ∩ signAbove 0 σ (rebase γ 0 ρ f) h) (ρ⁻¹ • x) (ρ⁻¹ • y) := by
  refine (hj.map (continuous_const_smul ρ⁻¹).continuousOn).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  refine (mem_scale_iff hρ σ f _).1 ?_
  rwa [smul_inv_smul₀ hρ.ne']

theorem rebase_signAbove {γ ρ h : ℝ} (hρ : 0 < ρ) {σ : ℤˣ} {f : C(Plane, ℝ)} {x : Plane}
    (hx : x ∈ signAbove 0 σ (rebase γ 0 ρ f) h) :
    ρ ^ γ * h < ((σ : ℤ) : ℝ) * (f (ρ • x) - f 0) := by
  have hm : x ∈ annulus 0 ‖x‖ ‖x‖ ∩ signAbove 0 σ (rebase γ 0 ρ f) h :=
    ⟨by simp [annulus], hx⟩
  exact ((mem_scale_iff hρ σ f x).2 hm).2

/-- The bounds of `u.Xj` on the annulus `K(3^k, 3^{k+1})`. -/
theorem norm_bounds (hN : AnnulusNormFacts.Stmt) {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    {f : C(Plane, ℝ)} (k : ℕ) (hX : annulusNorm γ (k + 1 : ℕ) f ≤ ENNReal.ofReal M)
    {x y : Plane} (hx : (3 : ℝ) ^ k ≤ ‖x‖ ∧ ‖x‖ ≤ 3 ^ (k + 1))
    (hy : (3 : ℝ) ^ k ≤ ‖y‖ ∧ ‖y‖ ≤ 3 ^ (k + 1)) :
    |f x - f 0| ≤ ((3 : ℝ) ^ (k + 1)) ^ γ * M ∧
      |f x - f y| ≤ ((3 : ℝ) ^ (k + 1)) ^ γ * M *
        (((3 : ℝ) ^ (k + 1))⁻¹ * ‖x - y‖) ^ (γ / 2) := by
  have h := (hN γ (k + 1 : ℕ) hγ).2.2 f M hM hX
  have h1 : (3 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1) = 3 ^ k := by
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, zpow_natCast]
  rw [h1, zpow_natCast] at h
  have hm : ∀ w : Plane, (3 : ℝ) ^ k ≤ ‖w‖ ∧ ‖w‖ ≤ 3 ^ (k + 1) →
      w ∈ annulus 0 ((3 : ℝ) ^ k) (3 ^ (k + 1)) := fun w hw => by
    simpa [annulus] using hw
  exact ⟨(h x (hm x hx)).1, (h x (hm x hx)).2 y (hm y hy)⟩

/-- The good ends of two crossings, for one sign. -/
structure GoodEnds (γ κ R R' T : ℝ) (σ : ℤˣ) (f : C(Plane, ℝ)) (x y : Plane) : Prop where
  inner : ∃ u : Plane, ‖u‖ = 1 ∧ JoinedIn (annulus 0 1 R ∩ signAbove 0 σ f 0) u x
  inner_value : 2 * κ * R ^ γ < ((σ : ℤ) : ℝ) * (f x - f 0)
  outer : ∃ v : Plane, ‖v‖ = T ∧ JoinedIn (annulus 0 R' T ∩ signAbove 0 σ f 0) y v
  outer_value : 2 * κ * R' ^ γ < ((σ : ℤ) : ℝ) * (f y - f 0)

/-- The values near the ends are positive, and the ends for the two signs are far apart,
proof of Proposition 6.1. -/
theorem ends_facts (hN : AnnulusNormFacts.Stmt) {γ κ M ρ a : ℝ} (ha : 0 < a) (haγ : a ≤ γ)
    (hγ1 : γ ≤ 1) (hκ : 0 < κ) (hM : 0 < M) (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hρκ : 3 * M * ρ ^ (a / 2) ≤ κ) {m g : ℕ} (hg : 1 ≤ g) {f : C(Plane, ℝ)}
    (hX : ∀ j ∈ Finset.Ioc m (m + g), annulusNorm γ j f ≤ ENNReal.ofReal M)
    {T : ℝ} {x y : ℤˣ → Plane} (hx : ∀ σ, ‖x σ‖ = 3 ^ m) (hy : ∀ σ, ‖y σ‖ = 3 ^ (m + g))
    (h : ∀ σ, GoodEnds γ κ (3 ^ m) (3 ^ (m + g)) T σ f (x σ) (y σ)) :
    (∀ σ : ℤˣ, ∀ w : Plane, 3 ^ m ≤ ‖w‖ → ‖w - x σ‖ ≤ ρ * 3 ^ m →
      0 < ((σ : ℤ) : ℝ) * (f w - f 0)) ∧
    (∀ σ : ℤˣ, ∀ w : Plane, ‖w‖ ≤ 3 ^ (m + g) → ‖w - y σ‖ ≤ ρ * 3 ^ (m + g) →
      0 < ((σ : ℤ) : ℝ) * (f w - f 0)) ∧
    ρ * 3 ^ m ≤ ‖x 1 - x (-1)‖ ∧ ρ * 3 ^ (m + g) ≤ ‖y 1 - y (-1)‖ := by
  have hγ0 : 0 < γ := ha.trans_le haγ
  have hρ1 : ρ ≤ 1 := hρ4.trans (by norm_num)
  have hpow : ρ ^ (γ / 2) ≤ ρ ^ (a / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hsmall : 3 * M * ρ ^ (γ / 2) ≤ κ :=
    (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hρκ
  have h3γ : (3 : ℝ) ^ γ ≤ 3 := by
    conv_rhs => rw [← Real.rpow_one 3]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
  have hsign : ∀ σ : ℤˣ, ∀ u v : Plane, ∀ c : ℝ, |f u - f v| ≤ c →
      ((σ : ℤ) : ℝ) * (f v - f 0) - c ≤ ((σ : ℤ) : ℝ) * (f u - f 0) := by
    intro σ u v c huv
    have h2 : |((σ : ℤ) : ℝ) * (f u - f v)| ≤ c := by rwa [abs_mul, abs_units_cast, one_mul]
    have h3 := (abs_le.1 h2).1
    rw [mul_sub] at h3 ⊢
    rw [mul_sub ((σ : ℤ) : ℝ) (f u)]
    linarith
  -- the inner ends
  have hin : ∀ u v : Plane, (3 : ℝ) ^ m ≤ ‖u‖ → ‖v‖ = 3 ^ m → ‖u - v‖ ≤ ρ * 3 ^ m →
      |f u - f v| ≤ κ * (3 ^ m) ^ γ := by
    intro u v hu hv huv
    have h3m : (0 : ℝ) < 3 ^ m := by positivity
    have hu3 : ‖u‖ ≤ 3 ^ (m + 1) := by
      have h1 := norm_le_norm_add_norm_sub' u v
      have h2 : ρ * 3 ^ m ≤ 1 * 3 ^ m := mul_le_mul_of_nonneg_right hρ1 h3m.le
      rw [pow_succ]
      linarith
    have hv3 : (3 : ℝ) ^ m ≤ ‖v‖ ∧ ‖v‖ ≤ 3 ^ (m + 1) := by
      rw [hv, pow_succ]
      exact ⟨le_rfl, by linarith⟩
    have hb := (norm_bounds hN hγ0 hM.le m (hX _ (Finset.mem_Ioc.2 ⟨by lia, by lia⟩))
      ⟨hu, hu3⟩ hv3).2
    have h1 : ((3 : ℝ) ^ (m + 1))⁻¹ * ‖u - v‖ ≤ ρ := by
      rw [inv_mul_le_iff₀ (by positivity), pow_succ]
      nlinarith
    refine hb.trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1
      (by positivity)) (by positivity)).trans ?_
    rw [pow_succ, Real.mul_rpow h3m.le zero_le_three]
    calc (3 ^ m : ℝ) ^ γ * 3 ^ γ * M * ρ ^ (γ / 2)
        = (3 ^ m : ℝ) ^ γ * (3 ^ γ * M * ρ ^ (γ / 2)) := by ring
      _ ≤ (3 ^ m : ℝ) ^ γ * κ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hsmall) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3γ hM.le) (by positivity)
      _ = κ * (3 ^ m) ^ γ := mul_comm _ _
  -- the outer ends
  have hout : ∀ u v : Plane, ‖u‖ ≤ 3 ^ (m + g) → ‖v‖ = 3 ^ (m + g) →
      ‖u - v‖ ≤ ρ * 3 ^ (m + g) → |f u - f v| ≤ κ * (3 ^ (m + g)) ^ γ := by
    intro u v hu hv huv
    obtain ⟨k, hk⟩ : ∃ k, m + g = k + 1 := ⟨m + g - 1, by lia⟩
    rw [hk] at hu hv huv ⊢
    have h3k : (0 : ℝ) < 3 ^ k := by positivity
    have hu1 : (3 : ℝ) ^ k ≤ ‖u‖ := by
      have h1 := norm_le_norm_add_norm_sub' v u
      rw [norm_sub_rev] at h1
      have h2 : ρ * 3 ^ (k + 1) ≤ 1 / 4 * 3 ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hρ4 (by positivity)
      rw [pow_succ] at h2 hv huv
      linarith
    have hv1 : (3 : ℝ) ^ k ≤ ‖v‖ ∧ ‖v‖ ≤ 3 ^ (k + 1) := by
      rw [hv, pow_succ]
      exact ⟨by linarith, le_rfl⟩
    have hb := (norm_bounds hN hγ0 hM.le k (hX _ (Finset.mem_Ioc.2 ⟨by lia, by lia⟩))
      ⟨hu1, hu⟩ hv1).2
    have h1 : ((3 : ℝ) ^ (k + 1))⁻¹ * ‖u - v‖ ≤ ρ := by
      rw [inv_mul_le_iff₀ (by positivity), mul_comm]
      exact huv
    refine hb.trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1
      (by positivity)) (by positivity)).trans ?_
    rw [mul_assoc, mul_comm κ]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsmall) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hκm : 0 < κ * (3 ^ m : ℝ) ^ γ := by positivity
  have hκg : 0 < κ * (3 ^ (m + g) : ℝ) ^ γ := by positivity
  refine ⟨fun σ w hw hwx => ?_, fun σ w hw hwy => ?_, ?_, ?_⟩
  · have h1 := hsign σ w (x σ) _ (hin w (x σ) hw (hx σ) hwx)
    have h2 := (h σ).inner_value
    linarith
  · have h1 := hsign σ w (y σ) _ (hout w (y σ) hw (hy σ) hwy)
    have h2 := (h σ).outer_value
    linarith
  · by_contra hlt
    have h1 := hin (x 1) (x (-1)) (hx 1).ge (hx (-1)) (not_le.1 hlt).le
    have h2 := (h 1).inner_value
    have h3 := (h (-1)).inner_value
    simp only [Units.val_one, Int.cast_one, one_mul] at h2
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h3
    have h4 := (abs_le.1 h1).2
    linarith
  · by_contra hlt
    have h1 := hout (y 1) (y (-1)) (hy 1).le (hy (-1)) (not_le.1 hlt).le
    have h2 := (h 1).outer_value
    have h3 := (h (-1)).outer_value
    simp only [Units.val_one, Int.cast_one, one_mul] at h2
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h3
    have h4 := (abs_le.1 h1).2
    linarith

/-- The shift along the curves joins the two crossings, proof of Proposition 6.1. -/
theorem join_crossings (hN : AnnulusNormFacts.Stmt) {γ κ M ρ : ℝ} (hγ0 : 0 < γ)
    (hM : 0 < M) {m g n : ℕ} {f H : C(Plane, ℝ)}
    (hX : ∀ j ∈ Finset.Ioc m (m + g), annulusNorm γ j f ≤ ENNReal.ofReal M)
    {x y : ℤˣ → Plane} {Γ : ℤˣ → ℝ → Plane}
    (hends : ∀ σ, GoodEnds γ κ (3 ^ m) (3 ^ (m + g)) (3 ^ (m + g + n)) σ f (x σ) (y σ))
    (hballx : ∀ σ : ℤˣ, ∀ w : Plane, 3 ^ m ≤ ‖w‖ → ‖w - x σ‖ ≤ ρ * 3 ^ m →
      0 < ((σ : ℤ) : ℝ) * (f w - f 0))
    (hbally : ∀ σ : ℤˣ, ∀ w : Plane, ‖w‖ ≤ 3 ^ (m + g) → ‖w - y σ‖ ≤ ρ * 3 ^ (m + g) →
      0 < ((σ : ℤ) : ℝ) * (f w - f 0))
    (hH : ∀ z : Plane, ‖z‖ ≤ 3 ^ m ∨ 3 ^ g * 3 ^ m ≤ ‖z‖ → H z = 0)
    (hΓ : ∀ σ : ℤˣ, ContinuousOn (Γ σ) (Icc (3 ^ m) (3 ^ g * 3 ^ m)) ∧ Γ σ (3 ^ m) = x σ ∧
      Γ σ (3 ^ g * 3 ^ m) = y σ ∧ ∀ s ∈ Icc (3 ^ m : ℝ) (3 ^ g * 3 ^ m), ‖Γ σ s‖ = s ∧
        0 ≤ ((σ : ℤ) : ℝ) * H (Γ σ s) ∧ ∀ j ∈ Finset.Icc 1 g, 3 ^ (j - 1) * 3 ^ m ≤ s →
          s ≤ 3 ^ j * 3 ^ m → ρ * 3 ^ m ≤ ‖Γ σ s - x σ‖ →
          ρ * (3 ^ g * 3 ^ m) ≤ ‖Γ σ s - y σ‖ →
          2 * max M 1 * (3 ^ j * 3 ^ m) ^ γ ≤ ((σ : ℤ) : ℝ) * H (Γ σ s))
    (hg : 1 ≤ g) :
    f + H ∈ crossingAt 0 1 (3 ^ (m + g + n)) 0 := by
  have h3 : ∀ k : ℕ, (1 : ℝ) ≤ 3 ^ k := fun k => one_le_pow₀ (by norm_num)
  have hR' : (3 : ℝ) ^ g * 3 ^ m = 3 ^ (m + g) := by rw [← pow_add, add_comm]
  have hRR' : (3 : ℝ) ^ m ≤ 3 ^ (m + g) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have hRT : (3 : ℝ) ^ (m + g) ≤ 3 ^ (m + g + n) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have hH0 : H 0 = 0 := hH 0 (Or.inl (by simp))
  refine ((CrossingEvents.proof 0 1 (3 ^ (m + g + n)) 0 one_pos (h3 _)).1 _).2 fun σ => ?_
  obtain ⟨u, hu, hux⟩ := (hends σ).inner
  obtain ⟨v, hv, hyv⟩ := (hends σ).outer
  refine ⟨u, v, by rwa [sub_zero], by rwa [sub_zero], ?_⟩
  set W := annulus (0 : Plane) 1 (3 ^ (m + g + n)) ∩ signAbove 0 σ (f + H) 0 with hW
  have hmem : ∀ w : Plane, 1 ≤ ‖w‖ → ‖w‖ ≤ 3 ^ (m + g + n) →
      0 < ((σ : ℤ) : ℝ) * (f w - f 0) + ((σ : ℤ) : ℝ) * H w → w ∈ W := by
    intro w h1 h2 hpos
    refine ⟨by simpa [annulus] using ⟨h1, h2⟩, ?_⟩
    change 0 < ((σ : ℤ) : ℝ) * ((f w + H w) - (f 0 + H 0))
    rw [hH0, add_zero, ← mul_add] at *
    rwa [add_sub_right_comm]
  have h1 : JoinedIn W u (x σ) := by
    refine hux.mono fun w hw => ?_
    have hw1 : 1 ≤ ‖w‖ := by simpa using hw.1.1
    have hw2 : ‖w‖ ≤ 3 ^ m := by simpa using hw.1.2
    refine hmem w hw1 (hw2.trans (hRR'.trans hRT)) ?_
    rw [hH w (Or.inl hw2), mul_zero, add_zero]
    exact hw.2
  have h2 : JoinedIn W (y σ) v := by
    refine hyv.mono fun w hw => ?_
    have hw1 : 3 ^ (m + g) ≤ ‖w‖ := by simpa using hw.1.1
    have hw2 : ‖w‖ ≤ 3 ^ (m + g + n) := by simpa using hw.1.2
    refine hmem w ((h3 _).trans hw1) hw2 ?_
    rw [hH w (Or.inr (hR' ▸ hw1)), mul_zero, add_zero]
    exact hw.2
  have hcurve : ∀ s ∈ Icc (3 ^ m : ℝ) (3 ^ g * 3 ^ m), Γ σ s ∈ W := by
    intro s hs
    obtain ⟨hnorm, hHnn, hbig⟩ := (hΓ σ).2.2.2 s hs
    have hs2 : s ≤ 3 ^ (m + g) := hR' ▸ hs.2
    have hw1 : 1 ≤ ‖Γ σ s‖ := by
      rw [hnorm]
      exact (h3 m).trans hs.1
    have hw2 : ‖Γ σ s‖ ≤ 3 ^ (m + g + n) := by
      rw [hnorm]
      exact hs2.trans hRT
    refine hmem _ hw1 hw2 ?_
    by_cases hx : ‖Γ σ s - x σ‖ ≤ ρ * 3 ^ m
    · have := hballx σ _ (hnorm.symm ▸ hs.1) hx
      linarith
    by_cases hy : ‖Γ σ s - y σ‖ ≤ ρ * 3 ^ (m + g)
    · have := hbally σ _ (hnorm.symm ▸ hs2) hy
      linarith
    -- far from the ends
    obtain ⟨j, hj, hj1, hj2⟩ : ∃ j ∈ Finset.Icc 1 g, 3 ^ (j - 1) * 3 ^ m ≤ s ∧
        s ≤ 3 ^ j * 3 ^ m := by
      have hex : ∃ j, s ≤ 3 ^ j * 3 ^ m := ⟨g, hs.2⟩
      classical
      set j := Nat.find hex with hj
      have hjs : s ≤ 3 ^ j * 3 ^ m := Nat.find_spec hex
      have hjg : j ≤ g := Nat.find_min' hex hs.2
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · refine ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hg⟩, by simpa using hs.1, ?_⟩
        rw [h0, pow_zero, one_mul] at hjs
        exact hjs.trans (le_mul_of_one_le_left (by positivity) (h3 1))
      · refine ⟨j, Finset.mem_Icc.2 ⟨h0, hjg⟩, ?_, hjs⟩
        exact (not_le.1 (Nat.find_min hex (show j - 1 < Nat.find hex by lia))).le
    have hbig' := hbig j hj hj1 hj2 (not_le.1 hx).le (hR'.symm ▸ (not_le.1 hy).le)
    obtain ⟨hj1g, hjg⟩ := Finset.mem_Icc.1 hj
    obtain ⟨k, hk⟩ : ∃ k, m + j = k + 1 := ⟨m + j - 1, by lia⟩
    have hsk : (3 : ℝ) ^ k ≤ ‖Γ σ s‖ ∧ ‖Γ σ s‖ ≤ 3 ^ (k + 1) := by
      rw [hnorm, ← hk, show k = j - 1 + m by lia, pow_add, pow_add, mul_comm (3 ^ m : ℝ)]
      exact ⟨hj1, hj2⟩
    have hb := (norm_bounds hN hγ0 hM.le k (hX _ (Finset.mem_Ioc.2 ⟨by lia, by lia⟩))
      hsk hsk).1
    rw [← hk, pow_add, mul_comm (3 ^ m : ℝ)] at hb
    have h5 : |((σ : ℤ) : ℝ) * (f (Γ σ s) - f 0)| ≤ (3 ^ j * 3 ^ m : ℝ) ^ γ * M := by
      rwa [abs_mul, abs_units_cast, one_mul]
    have h6 := (abs_le.1 h5).1
    have h7 : 0 < (3 ^ j * 3 ^ m : ℝ) ^ γ := by positivity
    have h8 : (3 ^ j * 3 ^ m : ℝ) ^ γ * M < 2 * max M 1 * (3 ^ j * 3 ^ m) ^ γ := by
      rw [mul_comm]
      refine mul_lt_mul_of_pos_right ?_ h7
      linarith [le_max_left M 1]
    linarith
  have hmid : JoinedIn W (x σ) (y σ) := by
    have hle : (3 : ℝ) ^ m ≤ 3 ^ g * 3 ^ m := hR'.symm ▸ hRR'
    have h := (((convex_Icc (3 ^ m : ℝ) (3 ^ g * 3 ^ m)).isPathConnected
      (nonempty_Icc.2 hle)).image' (hΓ σ).1).joinedIn _
      (mem_image_of_mem _ (left_mem_Icc.2 hle)) _ (mem_image_of_mem _ (right_mem_Icc.2 hle))
    rw [(hΓ σ).2.1, (hΓ σ).2.2.1] at h
    exact h.mono (image_subset_iff.2 hcurve)
  exact (h1.trans hmid).trans h2

/-- The events with given end points are Borel sets. -/
theorem measurableSet_goodEnds (γ κ R R' T : ℝ) (σ : ℤˣ) (x y : Plane) :
    MeasurableSet {f : C(Plane, ℝ) | GoodEnds γ κ R R' T σ f x y} := by
  have hc : Continuous fun f : C(Plane, ℝ) =>
      (((σ : ℤ) : ℝ) • (f - .const _ (f 0)), (0 : ℝ)) :=
    ((continuous_id.sub ((ContinuousMap.continuous_const' (X := Plane)).comp
      (continuous_eval_const 0))).const_smul ((σ : ℤ) : ℝ)).prodMk continuous_const
  have hv : ∀ (w : Plane) (c : ℝ), MeasurableSet
      {f : C(Plane, ℝ) | c < ((σ : ℤ) : ℝ) * (f w - f 0)} := fun w c =>
    (isOpen_lt continuous_const (continuous_const.mul
      ((continuous_eval_const (F := C(Plane, ℝ)) w).sub
        (continuous_eval_const 0)))).measurableSet
  have h1 : MeasurableSet {f : C(Plane, ℝ) | ∃ u ∈ {u : Plane | ‖u‖ = 1}, ∃ z ∈ ({x} : Set Plane),
      JoinedIn (annulus 0 1 R ∩ signAbove 0 σ f 0) u z} :=
    ((PathEventsOpen.proof (annulus 0 1 R) {u : Plane | ‖u‖ = 1} {x}).preimage hc).measurableSet
  have h2 : MeasurableSet {f : C(Plane, ℝ) | ∃ z ∈ ({y} : Set Plane), ∃ v ∈ {v : Plane | ‖v‖ = T},
      JoinedIn (annulus 0 R' T ∩ signAbove 0 σ f 0) z v} :=
    ((PathEventsOpen.proof (annulus 0 R' T) {y} {v : Plane | ‖v‖ = T}).preimage hc).measurableSet
  have h : {f : C(Plane, ℝ) | GoodEnds γ κ R R' T σ f x y} =
      ({f : C(Plane, ℝ) | ∃ u ∈ {u : Plane | ‖u‖ = 1}, ∃ z ∈ ({x} : Set Plane),
        JoinedIn (annulus 0 1 R ∩ signAbove 0 σ f 0) u z} ∩
      {f : C(Plane, ℝ) | 2 * κ * R ^ γ < ((σ : ℤ) : ℝ) * (f x - f 0)}) ∩
      ({f : C(Plane, ℝ) | ∃ z ∈ ({y} : Set Plane), ∃ v ∈ {v : Plane | ‖v‖ = T},
        JoinedIn (annulus 0 R' T ∩ signAbove 0 σ f 0) z v} ∩
      {f : C(Plane, ℝ) | 2 * κ * R' ^ γ < ((σ : ℤ) : ℝ) * (f y - f 0)}) := by
    ext f
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩⟩
  rw [h]
  exact (h1.inter (hv _ _)).inter (h2.inter (hv _ _))

end PlanarASD.Compare
