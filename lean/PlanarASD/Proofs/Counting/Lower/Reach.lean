module

public import PlanarASD.Statements.Counting.Lower
public import PlanarASD.Statements.Crossings.Power
public import PlanarASD.Statements.Counting.OneSquare
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Closing.Close10
import PlanarASD.Proofs.Counting.Lower.Curves
import PlanarASD.Proofs.Crossings.Ratio.Norms

/-! # A crossing reaches a square

Proof of `ReachedSquare.Stmt`, proof of Proposition 3.2. With `z = z_Q`, the stream rescaled about
`z` by `1/3` has the law of the stream. It crosses from `∂B_r` to `∂B_1` with probability at least
`c r^α`, and then, with probability at least one half, the crossings can be continued to fixed
points. The shift of the noise given by `CurvesToPoints` leads from these points to `(±1, 0)`. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD

namespace CountLowerReach

/-- The bounds that the norm of `C^β(K)` gives. -/
private theorem bounds_of_holderNorm {β c : ℝ} (hc : 0 ≤ c) {K : Set Plane}
    {f : Plane → ℝ} (h : holderNorm β K f ≤ ENNReal.ofReal c) {x : Plane} (hx : x ∈ K) :
    |f x| ≤ c ∧ ∀ y ∈ K, |f x - f y| ≤ c * ‖x - y‖ ^ β := by
  unfold holderNorm at h
  constructor
  · have h1 : ‖f x‖ₑ ≤ ENNReal.ofReal c :=
      (le_iSup₂ (f := fun x (_ : x ∈ K) => ‖f x‖ₑ) x hx).trans (le_self_add.trans h)
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hc] at h1
  intro y hy
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, abs_zero]
    positivity
  have h1 : ‖f x - f y‖ₑ / edist x y ^ β ≤ ENNReal.ofReal c :=
    (le_iSup₂ (f := fun y (_ : y ∈ K) => ‖f x - f y‖ₑ / edist x y ^ β) y hy).trans
      ((le_iSup₂ (f := fun x (_ : x ∈ K) => ⨆ y ∈ K, ‖f x - f y‖ₑ / edist x y ^ β) x hx).trans
        (le_add_self.trans h))
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have e : edist x y ^ β = ENNReal.ofReal (‖x - y‖ ^ β) := by
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hd]
  rw [e, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hd _)).ne'
    ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hc, Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact h1

/-- A point near the centre of a mesh square lies in the square. -/
private theorem add_mem_meshSquare {r : ℝ} {k : Fin 2 → ℤ} {w : Plane} (hw : ‖w‖ ≤ r / 2) :
    meshCentre r k + w ∈ meshSquare r k := by
  intro i
  have h := (PiLp.norm_apply_le w i).trans hw
  rw [Real.norm_eq_abs] at h
  simpa using h

/-- The properties of the function of `CurvesToPoints` for the centre `z`. -/
private def IsLead (γ κ : ℝ) (ζ : ℤˣ → Plane) (z : Plane) (G : C(Plane, ℝ)) : Prop :=
  (∀ x, ‖x - z‖ ≤ 1 / 3 → G x = 0) ∧ ∀ f : C(Plane, ℝ),
    (∀ x ∈ annulus z (1 / 9) (4 / 3), |f x| ≤ κ⁻¹ ∧
      ∀ y ∈ annulus z (1 / 9) (4 / 3), |f x - f y| ≤ κ⁻¹ * ‖x - y‖ ^ (γ / 2)) →
    (∀ σ : ℤˣ, κ / 3 < ((σ : ℤ) : ℝ) * f (z + (1 / 3 : ℝ) • ζ σ)) →
    ∀ σ : ℤˣ, JoinedIn (closedSquare 0 2 ∩ {x | κ / 6 ≤ ((σ : ℤ) : ℝ) * (f x + G x)})
      (z + (1 / 3 : ℝ) • ζ σ) (EuclideanSpace.single 0 ((σ : ℤ) : ℝ))

/-- If the rescaled stream crosses to the points `ζ_±`, then after the shift the square is
accessible. -/
private theorem accessible_of_accessTo {γ κ r : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hκ : κ ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hr : r = ((3 : ℝ) ^ n)⁻¹) (hr27 : r ≤ 1 / 27)
    (k : Fin 2 → ℤ) (hz : ‖meshCentre r k‖ ≤ 1 / 9) {ζ : ℤˣ → Plane}
    {G f : C(Plane, ℝ)} (hG : IsLead γ κ ζ (meshCentre r k) G)
    (hf : rebase γ (meshCentre r k) (1 / 3) f ∈ accessTo γ κ n ζ) :
    IsAccessible (f + G) (closedSquare 0 2) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 (-1)) (κ / 6 * r ^ γ) (f (meshCentre r k)) (meshSquare r k) := by
  set z := meshCentre r k with hzdef
  set g := rebase γ z (1 / 3) f with hgdef
  have hκ0 := hκ.1
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  set q : ℝ := (1 / 3 : ℝ) ^ γ with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hγ.1.le
  have hq3 : 1 / 3 ≤ q := by
    have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) hγ.2.le
    rwa [Real.rpow_one] at this
  have hg : ∀ v, f (z + (1 / 3 : ℝ) • v) - f z = q * g v := by
    intro v
    change _ = q * ((1 / 3 : ℝ) ^ (-γ) * (f (z + (1 / 3 : ℝ) • v) - f z))
    rw [hq, ← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
  have hg0 : g 0 = 0 := by
    change (1 / 3 : ℝ) ^ (-γ) * (f (z + (1 / 3 : ℝ) • (0 : Plane)) - f z) = 0
    rw [smul_zero, add_zero, sub_self, mul_zero]
  obtain ⟨haccess, hholder⟩ := hf
  rw [← hr] at haccess
  have hGz : G z = 0 := hG.1 z (by
    rw [sub_self, norm_zero]
    norm_num)
  -- the bounds for `f - f z` on the annulus
  set f' : C(Plane, ℝ) := f - ContinuousMap.const _ (f z) with hf'
  have hf'x : ∀ x, f' x = f x - f z := fun _ => rfl
  have hX : ∀ x ∈ annulus z (1 / 9) (4 / 3), (3 : ℝ) • (x - z) ∈ annulus 0 (1 / 3) 4 ∧
      f' x = q * g ((3 : ℝ) • (x - z)) := by
    intro x hx
    have h3 : ‖(3 : ℝ) • (x - z)‖ = 3 * ‖x - z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine ⟨?_, ?_⟩
    · change 1 / 3 ≤ ‖(3 : ℝ) • (x - z) - 0‖ ∧ ‖(3 : ℝ) • (x - z) - 0‖ ≤ 4
      rw [sub_zero, h3]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [hf'x, ← hg, smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul,
        add_sub_cancel]
  have hbounds : ∀ x ∈ annulus z (1 / 9) (4 / 3), |f' x| ≤ κ⁻¹ ∧
      ∀ y ∈ annulus z (1 / 9) (4 / 3), |f' x - f' y| ≤ κ⁻¹ * ‖x - y‖ ^ (γ / 2) := by
    intro x hx
    obtain ⟨hxA, hxg⟩ := hX x hx
    have hb := bounds_of_holderNorm (inv_nonneg.2 hκ0.le) hholder hxA
    simp only [hg0, sub_zero] at hb
    refine ⟨?_, fun y hy => ?_⟩
    · rw [hxg, abs_mul, abs_of_pos hq0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hq1).trans hb.1
    obtain ⟨hyA, hyg⟩ := hX y hy
    have h1 := hb.2 _ hyA
    have h2 : ‖(3 : ℝ) • (x - z) - (3 : ℝ) • (y - z)‖ = 3 * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num), sub_sub_sub_cancel_right]
    have h3 : q * (3 : ℝ) ^ (γ / 2) ≤ 1 := by
      have e : q * (3 : ℝ) ^ (γ / 2) = (3 : ℝ) ^ (-(γ / 2)) := by
        rw [hq, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num)]
        ring_nf
      rw [e]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [hγ.1])
    rw [hxg, hyg, ← mul_sub, abs_mul, abs_of_pos hq0]
    refine (mul_le_mul_of_nonneg_left h1 hq0.le).trans ?_
    rw [h2, Real.mul_rpow (by norm_num) (norm_nonneg _),
      show q * (κ⁻¹ * ((3 : ℝ) ^ (γ / 2) * ‖x - y‖ ^ (γ / 2))) =
        q * (3 : ℝ) ^ (γ / 2) * (κ⁻¹ * ‖x - y‖ ^ (γ / 2)) by ring]
    exact mul_le_of_le_one_left (by positivity) h3
  have hstart : ∀ σ : ℤˣ, κ / 3 < ((σ : ℤ) : ℝ) * f' (z + (1 / 3 : ℝ) • ζ σ) := by
    intro σ
    have h1 : κ < ((σ : ℤ) : ℝ) * (g (ζ σ) - g 0) := (haccess σ).2
    rw [hg0, sub_zero] at h1
    rw [hf'x, hg, mul_left_comm]
    have h2 := mul_lt_mul_of_pos_left h1 hq0
    have h3 := mul_le_mul_of_nonneg_right hq3 hκ0.le
    linarith
  have hcurve := hG.2 f' hbounds hstart
  have hrγ : r ^ γ < 1 := Real.rpow_lt_one hr0.le (by linarith) hγ.1
  have hrγ0 : 0 < r ^ γ := Real.rpow_pos_of_pos hr0 _
  -- the paths
  have key : ∀ σ : ℤˣ, ∃ x ∈ meshSquare r k, JoinedIn (closedSquare 0 2 ∩
      {y | κ / 6 * r ^ γ < ((σ : ℤ) : ℝ) * (f y + G y - f z)}) x
      (EuclideanSpace.single 0 ((σ : ℤ) : ℝ)) := by
    intro σ
    obtain ⟨⟨x, hx, hj⟩, _⟩ := haccess σ
    have hxn : ‖(1 / 3 : ℝ) • x‖ = r / 3 := by
      rw [norm_smul, hx, Real.norm_of_nonneg (by norm_num)]
      ring
    refine ⟨z + (1 / 3 : ℝ) • x, add_mem_meshSquare (by
      rw [hxn]
      linarith), ?_⟩
    have hmap := hj.map (f := fun v : Plane => z + (1 / 3 : ℝ) • v) (by fun_prop)
    refine (hmap.mono ?_).trans ((hcurve σ).mono ?_)
    · rintro _ ⟨v, ⟨hv, hvs⟩, rfl⟩
      have hv1 : ‖v‖ ≤ 1 := by
        have := hv.2
        rwa [sub_zero] at this
      have hvn : ‖(1 / 3 : ℝ) • v‖ ≤ 1 / 3 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      have hGv : G (z + (1 / 3 : ℝ) • v) = 0 := hG.1 _ (by rwa [add_sub_cancel_left])
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := (norm_add_le z ((1 / 3 : ℝ) • v)).trans (add_le_add hz hvn)
        have h2 := (PiLp.norm_apply_le (z + (1 / 3 : ℝ) • v) i).trans h1
        rw [Real.norm_eq_abs] at h2
        rw [PiLp.zero_apply, sub_zero]
        linarith
      change κ / 6 * r ^ γ < ((σ : ℤ) : ℝ) * (f (z + (1 / 3 : ℝ) • v) + G _ - f z)
      have h3 : κ * r ^ γ < ((σ : ℤ) : ℝ) * (g v - g 0) := hvs
      rw [hg0, sub_zero] at h3
      rw [hGv, add_zero, hg, mul_left_comm]
      have h4 := mul_lt_mul_of_pos_left h3 hq0
      have h5 := mul_le_mul_of_nonneg_right hq3 (mul_nonneg hκ0.le hrγ0.le)
      have h6 := mul_pos hκ0 hrγ0
      linarith
    · rintro w ⟨hw, hwσ⟩
      refine ⟨hw, ?_⟩
      change κ / 6 ≤ ((σ : ℤ) : ℝ) * (f' w + G w) at hwσ
      rw [hf'x, sub_add_eq_add_sub] at hwσ
      refine lt_of_lt_of_le ?_ hwσ
      exact mul_lt_of_lt_one_right (by positivity) hrγ
  constructor
  · obtain ⟨x, hx, h⟩ := key 1
    simp only [Units.val_one, Int.cast_one, one_mul] at h
    refine ⟨x, hx, h.mono (inter_subset_inter_right _ fun y hy => ?_)⟩
    change f z + κ / 6 * r ^ γ < f y + G y
    change κ / 6 * r ^ γ < f y + G y - f z at hy
    linarith
  · obtain ⟨x, hx, h⟩ := key (-1)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    refine ⟨x, hx, h.mono (inter_subset_inter_right _ fun y hy => ?_)⟩
    change f y + G y < f z - κ / 6 * r ^ γ
    change κ / 6 * r ^ γ < -(f y + G y - f z) at hy
    linarith

/-- The pigeonhole over the finitely many pairs of end points (proof of Proposition 3.2). -/
private theorem exists_pair {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (S : Set Ω) (A : (ℤˣ → Plane) → Set Ω) (Z : Finset (ℤˣ → Plane)) (hS : 0 < P.real S)
    (hbad : P.real (S ∩ {ω | ∀ ζ ∈ Z, ω ∉ A ζ}) ≤ 1 / 2 * P.real S) :
    ∃ ζ ∈ Z, P.real S / (2 * (Z.card + 1)) ≤ P.real (S ∩ A ζ) := by
  have hsub : S ⊆ (S ∩ {ω | ∀ ζ ∈ Z, ω ∉ A ζ}) ∪ ⋃ ζ ∈ Z, S ∩ A ζ := by
    intro ω hω
    by_cases h : ∀ ζ ∈ Z, ω ∉ A ζ
    · exact Or.inl ⟨hω, h⟩
    push Not at h
    obtain ⟨ζ, hζ, hA⟩ := h
    exact Or.inr (mem_iUnion₂.2 ⟨ζ, hζ, hω, hA⟩)
  have h1 : P.real S ≤ 1 / 2 * P.real S + ∑ ζ ∈ Z, P.real (S ∩ A ζ) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add hbad (measureReal_biUnion_finset_le _ _)))
  by_contra hc
  push Not at hc
  have h2 : ∑ ζ ∈ Z, P.real (S ∩ A ζ) ≤ Z.card * (P.real S / (2 * (Z.card + 1))) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ζ hζ => (hc ζ hζ).le
  have h3 : (Z.card : ℝ) * (P.real S / (2 * (Z.card + 1))) < P.real S / 2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end CountLowerReach

open CountLowerReach

/-- A crossing reaches a square, proof of Proposition 3.2. -/
theorem ReachedSquare.proof_of (hA : AccessOuter.Stmt) (hP : CrossPower.Stmt) :
    ReachedSquare.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα
  obtain ⟨κ, hκ, Z, hZ, hacc⟩ := hA φ μ hφ hμ γ γ hγ.1 hγ.2 (1 / 2) (by norm_num)
  obtain ⟨hmeas, hbound⟩ := hacc γ ⟨le_rfl, le_rfl⟩
  obtain ⟨_, C₁, _, hC₁, hpow⟩ := hP φ μ hφ hμ γ hγ α hα
  obtain ⟨C, hshift⟩ := StreamShift.proof φ μ hφ hμ (min γ (1 - γ))
    (lt_min hγ.1 (by linarith [hγ.2]))
  -- one bound for the finitely many pairs of end points
  set 𝒵 : Finset (ℤˣ → Plane) := Fintype.piFinset fun _ => Z with h𝒵
  have hlead : ∀ ζ : ℤˣ → Plane, ∃ M : ℝ≥0, (∀ σ, ‖ζ σ‖ = 1) → ζ 1 ≠ ζ (-1) →
      ∀ z : Plane, ‖z‖ ≤ 1 / 9 → ∃ G : C(Plane, ℝ), ContDiff ℝ (⊤ : ℕ∞) G ∧
        HasCompactSupport G ∧ homSobolevSq (1 + γ) G ≤ M ∧ IsLead γ κ ζ z G := by
    intro ζ
    by_cases h : (∀ σ, ‖ζ σ‖ = 1) ∧ ζ 1 ≠ ζ (-1)
    · obtain ⟨M, hM⟩ := CurvesToPoints.proof γ hγ κ hκ ζ h.1 h.2
      exact ⟨M, fun _ _ => hM⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose M hM using hlead
  set N : ℝ := 2 * (𝒵.card + 1) with hN
  have hN0 : 0 < N := by positivity
  set E₀ : ℝ := Real.exp (|C| * (∑ ζ ∈ 𝒵, M ζ : ℝ≥0)) with hE₀
  have hE₀0 : 0 < E₀ := Real.exp_pos _
  refine ⟨(N ^ 2 * E₀ * C₁)⁻¹, κ / 12, by positivity, by linarith [hκ.1], ?_⟩
  intro Ω _ P _ ψ hψ r hr hr27 k hk
  -- the scale
  obtain ⟨n, hn1, hrn⟩ : ∃ n : ℕ, 1 ≤ n ∧ r = ((3 : ℝ) ^ n)⁻¹ := by
    obtain ⟨m, hm⟩ := hr
    have h1 : m ≤ -3 := by
      refine (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 (hm ▸ hr27.trans_eq ?_)
      norm_num
    refine ⟨(-m).toNat, by lia, ?_⟩
    rw [hm, ← zpow_natCast, Int.toNat_of_nonneg (by lia), zpow_neg, inv_inv]
  have hr0 : 0 < r := by
    rw [hrn]
    positivity
  have h3r : (3 : ℝ) ^ n * r = 1 := by
    rw [hrn, mul_inv_cancel₀ (by positivity)]
  have hrα : r ^ α = (3 : ℝ) ^ (-(α * n)) := by
    rw [hrn, Real.inv_rpow (by positivity), Real.rpow_neg (by norm_num), mul_comm,
      Real.rpow_natCast_mul (by norm_num)]
  have hr1 : r ≤ 1 := by linarith
  set z := meshCentre r k with hz
  have htri : IsTriadic r := ⟨-n, by rw [hrn, zpow_neg, zpow_natCast]⟩
  have hψm : Measurable ψ := by
    obtain ⟨W, _, hfield⟩ := hψ
    exact hfield.measurable
  -- the crossing
  set S : Set C(Plane, ℝ) := crossingAt 0 r 1 0 with hSdef
  obtain ⟨_, hSm, hSd, _⟩ := CrossingEvents.proof 0 r 1 0 hr0 hr1
  set p : ℝ := P.real {ω | ψ ω ∈ S} with hp
  have hpow' : C₁⁻¹ * r ^ α ≤ p := by
    have h := (hpow Ω P ψ hψ 0 r n htri hn1).2
    rwa [h3r, ← hrα] at h
  have hp0 : 0 < p :=
    lt_of_lt_of_le (mul_pos (inv_pos.2 hC₁) (Real.rpow_pos_of_pos hr0 _)) hpow'
  have hcross : crossProb P ψ n 0 = p := by
    have h := CrossScaling.proof φ μ hφ hμ γ hγ Ω P ψ hψ 0 r n 0 htri hn1
    rw [h3r, mul_zero] at h
    exact h.symm
  have hbad : P.real ({ω | ψ ω ∈ S} ∩ {ω | ∀ ζ ∈ 𝒵, ω ∉ {ω | ψ ω ∈ accessTo γ κ n ζ}}) ≤
      1 / 2 * P.real {ω | ψ ω ∈ S} := by
    have h := hbound Ω P ψ hψ n hn1
    rw [hcross, ← hrn] at h
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (measure_mono ?_) h)
    rintro ω ⟨h1, h2⟩
    exact ⟨h1, fun ζ hζ => h2 ζ (Fintype.mem_piFinset.2 hζ)⟩
  obtain ⟨ζ, hζ𝒵, hζP⟩ := exists_pair P _ (fun ζ => {ω | ψ ω ∈ accessTo γ κ n ζ}) 𝒵 hp0 hbad
  rw [← hp, ← hN] at hζP
  have hζ1 : ∀ σ, ‖ζ σ‖ = 1 := fun σ => hZ _ (Fintype.mem_piFinset.1 hζ𝒵 σ)
  have hζne : ζ 1 ≠ ζ (-1) := by
    intro he
    have hne : ({ω | ψ ω ∈ S} ∩ {ω | ψ ω ∈ accessTo γ κ n ζ}).Nonempty := by
      refine nonempty_of_measure_ne_zero (μ := P) fun h0 => ?_
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hζP
      exact absurd hζP (not_le.2 (div_pos hp0 hN0))
    obtain ⟨ω, _, hω⟩ := hne
    have h1 : κ < (((1 : ℤˣ) : ℤ) : ℝ) * (ψ ω (ζ 1) - ψ ω 0) := (hω.1 1).2
    have h2 : κ < (((-1 : ℤˣ) : ℤ) : ℝ) * (ψ ω (ζ (-1)) - ψ ω 0) := (hω.1 (-1)).2
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul,
      ← he] at h1 h2
    linarith [hκ.1]
  obtain ⟨G, hGs, hGc, hGM, hG⟩ := hM ζ hζ1 hζne z hk
  -- the stream rescaled about `z`
  have hlaw : ∀ A : Set C(Plane, ℝ), MeasurableSet A →
      P {ω | rebase γ z (1 / 3) (ψ ω) ∈ A} = P {ω | ψ ω ∈ A} := by
    intro A hAm
    have h := (StreamInvariance.proof φ μ hφ hμ γ hγ Ω P ψ hψ).1 z (-1)
    rw [zpow_neg_one, ← one_div] at h
    have hm : Measurable fun ω => rebase γ z (1 / 3) (ψ ω) :=
      (continuous_rebase _ _ _).measurable.comp hψm
    have h1 := congrArg (fun ν : Measure C(Plane, ℝ) => ν A) h
    simp only [Measure.map_apply hm hAm, Measure.map_apply hψm hAm] at h1
    exact h1
  set B : Set C(Plane, ℝ) := rebase γ z (1 / 3) ⁻¹' (S ∩ accessTo γ κ n ζ) with hB
  set E : Set C(Plane, ℝ) := rebase γ z (1 / 3) ⁻¹' S with hE
  set T : Set C(Plane, ℝ) := {f | IsAccessible f (closedSquare 0 2) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 (-1)) (2 * (κ / 12) * r ^ γ) (f z) (meshSquare r k)} with hT
  have hBm : MeasurableSet B :=
    (continuous_rebase _ _ _).measurable (hSm.inter (hmeas n ζ))
  have hEm : MeasurableSet E := (continuous_rebase _ _ _).measurable hSm
  have hG0 : G 0 = 0 := hG.1 0 (by
    rw [zero_sub, norm_neg]
    linarith)
  have hGz : G z = 0 := hG.1 z (by
    rw [sub_self, norm_zero]
    norm_num)
  have hF : G - ContinuousMap.const _ (G 0) = G := by
    ext x
    simp [hG0]
  have hinv : ∀ f, f + (G - ContinuousMap.const _ (G 0)) ∈ E ↔ f ∈ E := by
    intro f
    rw [hF]
    have h : (rebase γ z (1 / 3) (f + G) ∈ S) = (rebase γ z (1 / 3) f ∈ S) := by
      refine hSd _ _ fun x hx => ?_
      have hx1 : ‖x‖ ≤ 1 := by
        have := hx.2
        rwa [sub_zero] at this
      have hGx : G (z + (1 / 3 : ℝ) • x) = 0 := hG.1 _ (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith)
      change (1 / 3 : ℝ) ^ (-γ) * (f (z + (1 / 3 : ℝ) • x) + G (z + (1 / 3 : ℝ) • x) -
            (f z + G z)) - (1 / 3 : ℝ) ^ (-γ) * (f (z + (1 / 3 : ℝ) • (0 : Plane)) +
            G (z + (1 / 3 : ℝ) • (0 : Plane)) - (f z + G z)) =
          (1 / 3 : ℝ) ^ (-γ) * (f (z + (1 / 3 : ℝ) • x) - f z) -
            (1 / 3 : ℝ) ^ (-γ) * (f (z + (1 / 3 : ℝ) • (0 : Plane)) - f z)
      rw [smul_zero, add_zero, hGx, hGz]
      ring
    exact Iff.of_eq h
  have hBT : ∀ f ∈ B, f + (G - ContinuousMap.const _ (G 0)) ∈ T := by
    intro f hf
    rw [hF]
    have h := accessible_of_accessTo hγ hκ hrn hr27 k hk hG hf.2
    have e : (f + G) z = f z := by rw [ContinuousMap.add_apply, hGz, add_zero]
    change IsAccessible (f + G) _ _ _ (2 * (κ / 12) * r ^ γ) ((f + G) z) _
    rw [e, show 2 * (κ / 12) = κ / 6 by ring]
    exact h
  have hγb : γ ∈ Icc (min γ (1 - γ)) (1 - min γ (1 - γ)) :=
    ⟨min_le_left _ _, by linarith [min_le_right γ (1 - γ)]⟩
  have h := hshift γ hγb Ω P ψ hψ G (M ζ) hGs hGc hGM B E T hBm hEm hinv
    (preimage_mono inter_subset_left) hBT
  have hPB : P {ω | ψ ω ∈ B} = P {ω | ψ ω ∈ S ∩ accessTo γ κ n ζ} :=
    hlaw _ (hSm.inter (hmeas n ζ))
  have hPE : P {ω | ψ ω ∈ E} = P {ω | ψ ω ∈ S} := hlaw _ hSm
  rw [hPB, hPE] at h
  -- the bound
  have hreal : P.real {ω | ψ ω ∈ S ∩ accessTo γ κ n ζ} ^ 2 ≤
      Real.exp (C * M ζ) * p * P.real {ω | ψ ω ∈ T} := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) (measure_ne_top _ _)) h
    rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
  have hexp : Real.exp (C * M ζ) ≤ E₀ := by
    refine Real.exp_le_exp.2 (mul_le_mul (le_abs_self _) ?_ (M ζ).coe_nonneg (abs_nonneg _))
    exact_mod_cast Finset.single_le_sum (f := M) (fun _ _ => zero_le) hζ𝒵
  have hT0 : 0 ≤ P.real {ω | ψ ω ∈ T} := measureReal_nonneg
  have hmain : p ≤ N ^ 2 * E₀ * P.real {ω | ψ ω ∈ T} := by
    have h1 : (p / N) ^ 2 ≤ E₀ * p * P.real {ω | ψ ω ∈ T} :=
      (pow_le_pow_left₀ (div_nonneg hp0.le hN0.le) hζP 2).trans (hreal.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hp0.le) hT0))
    rw [div_pow, div_le_iff₀ (by positivity)] at h1
    refine le_of_mul_le_mul_left ?_ hp0
    linear_combination h1
  change _ ≤ P {ω | ψ ω ∈ T}
  refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 ?_
  change (N ^ 2 * E₀ * C₁)⁻¹ * r ^ α ≤ P.real {ω | ψ ω ∈ T}
  rw [inv_mul_le_iff₀ (by positivity)]
  have h1 := (inv_mul_le_iff₀ hC₁).1 hpow'
  refine h1.trans ((mul_le_mul_of_nonneg_left hmain hC₁.le).trans_eq ?_)
  ring

/-- A crossing reaches a square, proof of Proposition 3.2, without hypotheses. -/
theorem ReachedSquare.proof : ReachedSquare.Stmt :=
  ReachedSquare.proof_of AccessOuter.proof CrossPower.proof

end PlanarASD
