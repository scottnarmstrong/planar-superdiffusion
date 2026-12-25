module

public import PlanarASD.Statements.Field.Stream
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The functions `d_U^γ χ_U` of the proof of Lemma 7.4: sums of bumps around the centres of a
group, with a norm in `Ḣ^{1+γ}` that does not depend on the group, the positions or the scale. -/

public section

open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal

namespace PlanarASD.Several

/-- The function `η` of the proof of Lemma 7.4. -/
private noncomputable def eta : ContDiffBump (0 : Plane) :=
  ⟨1 / 10, 1 / 3, by norm_num, by norm_num⟩

private theorem eta_smooth : ContDiff ℝ (⊤ : ℕ∞) (eta : Plane → ℝ) := eta.contDiff

private theorem eta_zero {y : Plane} (h : 1 / 3 ≤ ‖y‖) : eta y = 0 :=
  eta.zero_of_le_dist (by rwa [dist_zero_right])

private theorem eta_one {y : Plane} (h : ‖y‖ ≤ 1 / 10) : eta y = 1 :=
  eta.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_zero_right])

private noncomputable def g (y : Plane) : ℝ := 1 - eta y

private theorem g_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.sub eta_smooth

/-- The derivatives of `1 - η` of order at most two are bounded. -/
private theorem g_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M := by
  have one : ∀ i ≤ 2, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h0
    · refine ⟨1, fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero, g, Real.norm_eq_abs, abs_le]
      have h1 : 0 ≤ eta x := eta.nonneg
      have h2 : eta x ≤ 1 := eta.le_one
      exact ⟨by linarith, by linarith⟩
    have c : Continuous (iteratedFDeriv ℝ i g) :=
      g_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top (a := (i : ℕ∞)))
    have cs : HasCompactSupport (iteratedFDeriv ℝ i g) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (1 / 3)) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have e : g =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        rw [g, eta_zero (le_of_lt hy), sub_zero]
      rw [(e.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne h0, Pi.zero_apply]
    exact cs.exists_bound_of_continuous c
  obtain ⟨C0, h0⟩ := one 0 (by norm_num)
  obtain ⟨C1, h1⟩ := one 1 (by norm_num)
  obtain ⟨C2, h2⟩ := one 2 le_rfl
  refine ⟨max 1 (max C0 (max C1 C2)), le_max_left _ _, fun i hi x => ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact (h0 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h1 x).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact (h2 x).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

variable {m : ℕ}

private noncomputable def prodG (u : Finset (Fin m)) (a : Fin m → Plane) (y : Plane) : ℝ :=
  ∏ i ∈ u, g (y - a i)

/-- One minus the product: `χ` in units of the scale. -/
private noncomputable def chi (u : Finset (Fin m)) (a : Fin m → Plane) (y : Plane) : ℝ :=
  1 - prodG u a y

private theorem prod_smooth (u : Finset (Fin m)) (a : Fin m → Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (prodG u a) :=
  contDiff_prod fun _ _ => g_smooth.comp (contDiff_id.sub contDiff_const)

private theorem chi_smooth (u : Finset (Fin m)) (a : Fin m → Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (chi u a) := contDiff_const.sub (prod_smooth u a)

private theorem chi_zero {u : Finset (Fin m)} {a : Fin m → Plane} {y : Plane}
    (h : ∀ i ∈ u, 1 / 3 ≤ ‖y - a i‖) : chi u a y = 0 := by
  have : prodG u a y = 1 := Finset.prod_eq_one fun i hi => by
    rw [g, eta_zero (h i hi), sub_zero]
  rw [chi, this, sub_self]

private theorem chi_one {u : Finset (Fin m)} {a : Fin m → Plane} {y : Plane}
    (h : ∃ i ∈ u, ‖y - a i‖ ≤ 1 / 10) : chi u a y = 1 := by
  obtain ⟨i, hi, h⟩ := h
  have : prodG u a y = 0 := Finset.prod_eq_zero hi (by rw [g, eta_one h, sub_self])
  rw [chi, this, sub_zero]

private theorem chi_abs (u : Finset (Fin m)) (a : Fin m → Plane) (y : Plane) :
    |chi u a y| ≤ 1 := by
  have h : ∀ i ∈ u, 0 ≤ g (y - a i) ∧ g (y - a i) ≤ 1 := fun i _ => by
    have h1 : 0 ≤ eta (y - a i) := eta.nonneg
    have h2 : eta (y - a i) ≤ 1 := eta.le_one
    exact ⟨by rw [g]; linarith, by rw [g]; linarith⟩
  have p0 : 0 ≤ prodG u a y := Finset.prod_nonneg fun i hi => (h i hi).1
  have p1 : prodG u a y ≤ 1 := Finset.prod_le_one₀ (fun i hi => (h i hi).1) fun i hi => (h i hi).2
  rw [chi, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- A bound for the second derivative that does not depend on the positions. -/
private theorem second (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Finset (Fin m)) (a : Fin m → Plane) y,
    ‖iteratedFDeriv ℝ 2 (chi u a) y‖ ≤ B := by
  obtain ⟨M, M1, hM⟩ := g_bound
  set T : Finset (Fin m) → ℝ := fun u => ∑ p ∈ u.sym 2,
    ((p : Multiset (Fin m)).countPerms : ℝ) * M ^ m with hT
  have T0 : ∀ u, 0 ≤ T u := fun u => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨∑ u, T u, Finset.sum_nonneg fun u _ => T0 u, fun u a y => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun v _ => T0 v) (Finset.mem_univ u))
  have two : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have e : iteratedFDeriv ℝ 2 (chi u a) y = -iteratedFDeriv ℝ 2 (prodG u a) y := by
    have c : ContDiffAt ℝ 2 (fun _ : Plane => (1 : ℝ)) y := contDiffAt_const
    have p : ContDiffAt ℝ 2 (prodG u a) y := ((prod_smooth u a).of_le two).contDiffAt
    have := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := 2) c p
    rw [show chi u a = (fun _ => (1 : ℝ)) - prodG u a from rfl, this,
      iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, zero_sub]
  rw [e, norm_neg]
  have h := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) (u := u) (f := fun i y => g (y - a i))
    (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) (x := y) (n := 2)
    (fun i _ => g_smooth.comp (contDiff_id.sub contDiff_const)) two
  refine h.trans (Finset.sum_le_sum fun p hp => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have each : ∀ j ∈ u, ‖iteratedFDeriv ℝ ((p : Multiset (Fin m)).count j)
      (fun y => g (y - a j)) y‖ ≤ M := by
    intro j _
    rw [iteratedFDeriv_comp_sub]
    refine hM _ ?_ _
    exact (Multiset.count_le_card j _).trans_eq p.2
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) each).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ M1 ((Finset.card_le_univ u).trans_eq (Fintype.card_fin m))

/-- `λ r^γ χ` for the centres `z i`, `i ∈ u`, at the scale `r`. -/
noncomputable def bumpSum (γ lam r : ℝ) (u : Finset (Fin m)) (z : Fin m → Plane) (x : Plane) : ℝ :=
  r ^ γ * (lam * chi u (fun i => r⁻¹ • z i) (r⁻¹ • x))

private theorem scaled {r : ℝ} (hr : 0 < r) (x y : Plane) :
    ‖r⁻¹ • x - r⁻¹ • y‖ = ‖x - y‖ / r := by
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]

theorem bumpSum_zero {γ lam r : ℝ} (hr : 0 < r) {u : Finset (Fin m)} {z : Fin m → Plane}
    {x : Plane} (h : ∀ i ∈ u, r / 3 ≤ ‖x - z i‖) : bumpSum γ lam r u z x = 0 := by
  rw [bumpSum, chi_zero fun i hi => ?_, mul_zero, mul_zero]
  rw [scaled hr, le_div_iff₀ hr]
  linarith [h i hi]

theorem bumpSum_one {γ lam r : ℝ} (hr : 0 < r) {u : Finset (Fin m)} {z : Fin m → Plane}
    {x : Plane} (h : ∃ i ∈ u, ‖x - z i‖ ≤ r / 10) : bumpSum γ lam r u z x = r ^ γ * lam := by
  obtain ⟨i, hi, h⟩ := h
  rw [bumpSum, chi_one ⟨i, hi, ?_⟩, mul_one]
  rw [scaled hr, div_le_iff₀ hr]
  linarith

theorem bumpSum_smooth (γ lam r : ℝ) (u : Finset (Fin m)) (z : Fin m → Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpSum γ lam r u z) :=
  contDiff_const.mul (contDiff_const.mul
    ((chi_smooth _ _).comp (contDiff_id.const_smul r⁻¹)))

theorem bumpSum_compact (γ lam : ℝ) {r : ℝ} (hr : 0 < r) (u : Finset (Fin m))
    (z : Fin m → Plane) : HasCompactSupport (bumpSum γ lam r u z) := by
  refine HasCompactSupport.intro (K := ⋃ i ∈ u, Metric.closedBall (z i) (r / 3))
    (u.isCompact_biUnion fun i _ => isCompact_closedBall _ _) fun x hx => ?_
  refine bumpSum_zero hr fun i hi => ?_
  by_contra h
  refine hx (mem_iUnion₂.2 ⟨i, hi, ?_⟩)
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (not_le.1 h).le

/-- The integral of `F² + |D²F|²` for `F = λχ`. -/
private theorem energy (m : ℕ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (lam : ℝ), 0 ≤ lam →
    ∀ (u : Finset (Fin m)) (a : Fin m → Plane),
    ∫⁻ x, (‖lam * chi u a x‖ₑ ^ 2 + ‖iteratedFDeriv ℝ 2 (fun y => lam * chi u a y) x‖ₑ ^ 2) ≤
      ENNReal.ofReal (lam ^ 2 * E) := by
  obtain ⟨B, B0, hB⟩ := second m
  set V := volume (Metric.closedBall (0 : Plane) (1 / 3)) with hV
  have Vt : V ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨(1 + B ^ 2) * (m * V.toReal), by positivity, fun lam hlam u a => ?_⟩
  set S : Set Plane := ⋃ i ∈ u, Metric.closedBall (a i) (1 / 3) with hS
  have Sm : MeasurableSet S :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall
  have Sc : IsClosed S := isClosed_biUnion_finset fun _ _ => Metric.isClosed_closedBall
  have out : ∀ x ∉ S, ∀ i ∈ u, 1 / 3 < ‖x - a i‖ := by
    intro x hx i hi
    by_contra h
    refine hx (mem_iUnion₂.2 ⟨i, hi, ?_⟩)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact not_lt.1 h
  have pt : ∀ x, ‖lam * chi u a x‖ₑ ^ 2 +
      ‖iteratedFDeriv ℝ 2 (fun y => lam * chi u a y) x‖ₑ ^ 2 ≤
      S.indicator (fun _ => ENNReal.ofReal (lam ^ 2 * (1 + B ^ 2))) x := by
    intro x
    have two : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
    have d2 : iteratedFDeriv ℝ 2 (fun y => lam * chi u a y) x =
        lam • iteratedFDeriv ℝ 2 (chi u a) x :=
      iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := 2) (a := lam) (f := chi u a)
        ((chi_smooth u a).of_le two).contDiffAt
    by_cases hx : x ∈ S
    swap
    · have e : (fun y => lam * chi u a y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Sc.isOpen_compl.mem_nhds hx] with y hy
        rw [chi_zero fun i hi => (out y hy i hi).le, mul_zero]
      rw [(e.iteratedFDeriv ℝ 2).eq_of_nhds, e.eq_of_nhds,
        iteratedFDeriv_const_of_ne two_ne_zero]
      simp
    rw [indicator_of_mem hx]
    have h1 : ‖lam * chi u a x‖ ≤ lam := by
      rw [norm_mul, Real.norm_of_nonneg hlam]
      exact mul_le_of_le_one_right hlam (by simpa only [Real.norm_eq_abs] using chi_abs u a x)
    have h2 : ‖iteratedFDeriv ℝ 2 (fun y => lam * chi u a y) x‖ ≤ lam * B := by
      rw [d2, norm_smul, Real.norm_of_nonneg hlam]
      exact mul_le_mul_of_nonneg_left (hB u a x) hlam
    have sq : ∀ {E : Type} [SeminormedAddCommGroup E] (v : E) (c : ℝ), ‖v‖ ≤ c →
        ‖v‖ₑ ^ 2 ≤ ENNReal.ofReal (c ^ 2) := fun v c h => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)
    refine (add_le_add (sq _ _ h1) (sq _ _ h2)).trans_eq ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    ring
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_indicator_const Sm]
  have vol : volume S ≤ (m : ℝ≥0∞) * V := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have e : ∀ i ∈ u, volume (Metric.closedBall (a i) (1 / 3)) = V := fun i _ => by
      rw [hV, Measure.addHaar_closedBall_center]
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    have : u.card ≤ m := (Finset.card_le_univ u).trans_eq (Fintype.card_fin m)
    gcongr
  refine (mul_le_mul_right vol _).trans_eq ?_
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ENNReal.ofReal_toReal Vt, ENNReal.ofReal_natCast]
  ring

/-- With a small factor the functions have a norm at most one in `Ḣ^{1+γ}`, proof of Lemma 7.4. -/
theorem exists_factor (hS : SobolevTools.Stmt) (m : ℕ) : ∃ lam : ℝ, 0 < lam ∧
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ (r : ℝ), 0 < r → ∀ (u : Finset (Fin m)) (z : Fin m → Plane),
      homSobolevSq (1 + γ) (bumpSum γ lam r u z) ≤ 1 := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨E, E0, hE⟩ := energy m
  set A : ℝ := √(C * E) with hA
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  set lam : ℝ := (A + 1)⁻¹ with hlam
  have l0 : 0 < lam := inv_pos.2 (by linarith)
  refine ⟨lam, l0, fun γ hγ r hr u z => ?_⟩
  set F : Plane → ℝ := fun y => lam * chi u (fun i => r⁻¹ • z i) y with hF
  have Fs : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_const.mul (chi_smooth _ _)
  have Fc : HasCompactSupport F := by
    refine HasCompactSupport.intro (K := ⋃ i ∈ u, Metric.closedBall (r⁻¹ • z i) (1 / 3))
      (u.isCompact_biUnion fun i _ => isCompact_closedBall _ _) fun x hx => ?_
    rw [hF]
    change lam * chi u (fun i => r⁻¹ • z i) x = 0
    rw [chi_zero fun i hi => ?_, mul_zero]
    by_contra h
    refine hx (mem_iUnion₂.2 ⟨i, hi, ?_⟩)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (not_le.1 h).le
  obtain ⟨h1, h2, -, h4⟩ := hC F Fs Fc
  have e : bumpSum γ lam r u z = fun x => r ^ γ * F (r⁻¹ • (x - 0)) := by
    funext x
    rw [sub_zero]
    rfl
  rw [e, h1 γ r 0 hr]
  have g0 := hγ.1
  have g1 := hγ.2
  have s1 := (h2 (1 + γ) 2 (by linarith) (by linarith))
  refine s1.1.trans (s1.2.trans ?_)
  have s2 := h4 2 (by simp)
  rw [Nat.cast_ofNat] at s2
  refine s2.trans ((mul_le_mul_right (hE lam l0.le u _) _).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_one]
  have h3 : A ^ 2 = C * E := Real.sq_sqrt (mul_nonneg C.coe_nonneg E0)
  have h5 : (C : ℝ) * (lam ^ 2 * E) = (A * lam) ^ 2 := by
    rw [mul_pow, h3]
    ring
  rw [h5]
  refine pow_le_one₀ (mul_nonneg A0 l0.le) ?_
  rw [hlam, ← div_eq_mul_inv, div_le_one (by linarith)]
  linarith

end PlanarASD.Several
