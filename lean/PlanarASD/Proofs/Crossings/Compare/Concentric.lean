module

public import PlanarASD.Statements.Crossings.Compare
import PlanarASD.Proofs.Closing.Close1
import PlanarASD.Proofs.Closing.Close3

/-! # The comparison for concentric regions

Proof of `ConcentricComparison.Stmt`, §6.4 and §6.7, proof of Proposition 6.1: Lemma 6.6
(`FieldComparison`) for three regions around one centre, with the correlations bounded by Lemma 4.6
(`DecayOfCorrelations`). -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD

namespace Compare

/-- The bound of the Hilbert–Schmidt norm is symmetric. -/
private theorem hsle_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G G' : Submodule ℝ H} {c : ℝ} (h : HSLe G G' c) : HSLe G' G c := by
  intro m n e e' he he' h1 h2
  refine le_trans (le_of_eq ?_) (h n m e' e he' he h2 h1)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]

private theorem hsle_bot_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : Submodule ℝ H) (c : ℝ) : HSLe ⊥ G c := by
  intro m n e e' he _ h1 _
  have : IsEmpty (Fin m) := ⟨fun i => by
    have h := he.norm_eq_one i
    rw [(Submodule.mem_bot ℝ).mp (h1 i), norm_zero] at h
    exact zero_ne_one h⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty]
  exact sq_nonneg c

private theorem incSpace_eq_bot {μ : Measure ℝ} {γ : ℝ} {φ : Plane → ℝ} {z : Plane}
    {S : Set Plane} (hS : S ⊆ {z}) : incSpace μ γ φ z S = ⊥ := by
  unfold incSpace
  have h : Submodule.span ℝ {g : NoiseSpace μ | ∃ x ∈ S, g =ᵐ[noiseMeasure μ]
      fun p => streamKernel γ φ x p - streamKernel γ φ z p} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro g ⟨x, hx, hg⟩
    refine (Lp.eq_zero_iff_ae_eq_zero).mpr (hg.trans (Filter.Eventually.of_forall fun p => ?_))
    rw [mem_singleton_iff.mp (hS hx)]
    exact sub_self _
  rw [h]
  exact IsClosed.submodule_topologicalClosure_eq (by simp)

/-- Two regions that are separated by `n ≥ 3` factors of `3` around `z` are nearly
uncorrelated. -/
private theorem hsle_separated {μ : Measure ℝ} {γ ξ Cd : ℝ} {φ : Plane → ℝ}
    (hξ : ξ ≤ min γ (1 - γ) / 2) (hCd : 0 ≤ Cd)
    (hdec : ∀ (z y : Plane) (r R : ℝ), 0 < r → 10 * r ≤ R → ‖z - y‖ ≤ R / 3 →
      HSLe (incSpace μ γ φ z (Metric.closedBall z r)) (incSpace μ γ φ y (Metric.ball y R)ᶜ)
        (Cd * (r / R) ^ (min γ (1 - γ) / 2)))
    (z : Plane) (S T : Set Plane) (n : ℕ) (hn : 3 ≤ n)
    (h : ∀ x ∈ S, ∀ y ∈ T, (3 : ℝ) ^ n * ‖x - z‖ ≤ ‖y - z‖) :
    HSLe (incSpace μ γ φ z S) (incSpace μ γ φ z T) (Cd * (3 : ℝ) ^ (-(ξ * n))) := by
  by_cases hS : S ⊆ {z}
  · rw [incSpace_eq_bot hS]
    exact hsle_bot_left _ _
  rcases T.eq_empty_or_nonempty with hT | ⟨y₀, hy₀⟩
  · rw [incSpace_eq_bot (S := T) (hT ▸ empty_subset _)]
    exact hsle_symm (hsle_bot_left _ _)
  obtain ⟨x₀, hx₀, hx₀z⟩ := not_subset.mp hS
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  set V : Set ℝ := (fun x => ‖x - z‖) '' S with hV
  have hbdd : ∀ y ∈ T, ∀ v ∈ V, v ≤ ‖y - z‖ / 3 ^ n := by
    rintro y hy _ ⟨x, hx, rfl⟩
    rw [le_div_iff₀ h3, mul_comm]
    exact h x hx y hy
  set r : ℝ := sSup V with hr
  have hr0 : 0 < r := by
    have h1 : 0 < ‖x₀ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using hx₀z))
    exact h1.trans_le (le_csSup ⟨_, hbdd y₀ hy₀⟩ ⟨x₀, hx₀, rfl⟩)
  set R : ℝ := 3 ^ n * r with hR
  have h27 : (27 : ℝ) ≤ 3 ^ n := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hn
    norm_num at this ⊢
    exact this
  have h10 : 10 * r ≤ R := by nlinarith
  have hd := hdec z z r R hr0 h10 (by simpa using div_nonneg (by positivity) zero_le_three)
  have hsubS : S ⊆ Metric.closedBall z r := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_csSup ⟨_, hbdd y₀ hy₀⟩ ⟨x, hx, rfl⟩
  have hsubT : T ⊆ (Metric.ball z R)ᶜ := fun y hy => by
    rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt, hR, mul_comm]
    exact (le_div_iff₀ h3).mp (csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ (hbdd y hy))
  refine hd.mono (incSpace_mono hsubS) (incSpace_mono hsubT) (by positivity) ?_
  refine mul_le_mul_of_nonneg_left ?_ hCd
  have hrR : r / R = (3 : ℝ) ^ (-(n : ℝ)) := by
    rw [hR, Real.rpow_neg zero_le_three, Real.rpow_natCast]
    field_simp
  rw [hrR, ← Real.rpow_mul zero_le_three]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have := mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- The product measure of a box in the variables `ψ (ω a)`. -/
private theorem pi_box {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ψ : Ω → C(Plane, ℝ)) (F : Fin 3 → Set C(Plane, ℝ)) :
    (Measure.pi fun _ : Fin 3 => P) {ω | ∀ a, ψ (ω a) ∈ F a} =
      P (ψ ⁻¹' F 0) * P (ψ ⁻¹' F 1) * P (ψ ⁻¹' F 2) := by
  have : {ω : Fin 3 → Ω | ∀ a, ψ (ω a) ∈ F a} = univ.pi fun a => ψ ⁻¹' F a := by
    ext ω
    simp [Set.mem_pi]
  rw [this, Measure.pi_pi, Fin.prod_univ_three]

end Compare

open Compare

/-- Steps `u.layers`, `u.choiceg`: Lemma 6.6 for concentric regions, §6.4. -/
theorem ConcentricComparison.proof : ConcentricComparison.Stmt := by
  intro φ μ _ hφ hμ a b ha hb
  set b₀ : ℝ := min a (1 - b) with hb₀
  have hb₀0 : 0 < b₀ := lt_min ha (sub_pos.mpr hb)
  obtain ⟨Cd, hCd, hdec⟩ := DecayOfCorrelations.proof φ μ hφ hμ b₀ hb₀0
  set ξ : ℝ := b₀ / 2 with hξ
  have hξ0 : 0 < ξ := by positivity
  obtain ⟨c, Cf, hc, hCf, hcomp⟩ := FieldComparison.proof 3 Cd ξ hξ0
  refine ⟨ξ, c, Cf + 1, hξ0, hc, by positivity, ?_⟩
  intro γ hγ Ω _ P _ ψ hψ A g hA hg hgc z K K' M hKK' hKM hMK' E E' B hE hE' hBm hBd
  have hγb : γ ∈ Icc b₀ (1 - b₀) :=
    ⟨(min_le_left _ _).trans hγ.1,
      hγ.2.trans (by linarith [min_le_right a (1 - b)])⟩
  have hξγ : ξ ≤ min γ (1 - γ) / 2 := by
    refine div_le_div_of_nonneg_right (le_min hγb.1 ?_) zero_le_two
    linarith [hγb.2]
  have hBnn : 0 ≤ √(P.real {ω | ψ ω ∈ B}) := Real.sqrt_nonneg _
  by_cases h0 : P.real {ω | ψ ω ∈ E} = 0 ∨ P.real {ω | ψ ω ∈ E'} = 0
  · have hEE : P.real {ω | ψ ω ∈ E ∩ E'} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      rcases h0 with h | h
      · exact (measureReal_mono fun ω hω => by exact hω.1).trans h.le
      · exact (measureReal_mono fun ω hω => by exact hω.2).trans h.le
    have hEEB : P.real {ω | ψ ω ∈ E ∩ E' ∩ B} = 0 :=
      le_antisymm ((measureReal_mono fun ω hω => by exact hω.1).trans hEE.le) measureReal_nonneg
    have hprod : P.real {ω | ψ ω ∈ E} * P.real {ω | ψ ω ∈ E'} = 0 := by
      rcases h0 with h | h <;> simp [h]
    rw [hEE, hEEB, mul_zero, mul_assoc (Cf + 1), hprod, mul_zero, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  rw [not_or] at h0
  set MM : ℕ → Set Plane := fun i => if i = 0 then M else ∅ with hMM
  set K3 : Fin 3 → ℕ → Set Plane := ![K, K', MM] with hK3
  set E3 : Fin 3 → Set C(Plane, ℝ) := ![E, E', univ] with hE3
  have hsep := hsle_separated (μ := μ) (γ := γ) (ξ := ξ) (Cd := Cd) (φ := φ) hξγ hCd.le
    (fun z y r R hr hrR hzy => (hdec γ hγb z y r R hr hrR).1 hzy) z
  have hbot : ∀ (i : ℕ), i ≠ 0 → incSpace μ γ φ z (MM i) = ⊥ := fun i hi =>
    incSpace_eq_bot (by simp [hMM, hi])
  -- the pairs of regions
  have h01 : ∀ i j : ℕ, HSLe (incSpace μ γ φ z (K i)) (incSpace μ γ φ z (K' j))
      (Cd * (3 : ℝ) ^ (-(ξ * ((g : ℝ) + i + j)))) := by
    intro i j
    have := hsep (K i) (K' j) (g + i + j) (by lia) (hKK' i j)
    simpa using this
  have h02 : ∀ i j : ℕ, HSLe (incSpace μ γ φ z (K i)) (incSpace μ γ φ z (MM j))
      (Cd * (3 : ℝ) ^ (-(ξ * ((g : ℝ) + i + j)))) := by
    intro i j
    rcases eq_or_ne j 0 with rfl | hj
    · have := hsep (K i) M (g + i) (by lia) (hKM i)
      simpa [hMM] using this
    · rw [hbot j hj]
      exact hsle_symm (hsle_bot_left _ _)
  have h21 : ∀ i j : ℕ, HSLe (incSpace μ γ φ z (MM i)) (incSpace μ γ φ z (K' j))
      (Cd * (3 : ℝ) ^ (-(ξ * ((g : ℝ) + i + j)))) := by
    intro i j
    rcases eq_or_ne i 0 with rfl | hi
    · have := hsep M (K' j) (g + j) (by lia) (hMK' j)
      simpa [hMM] using this
    · rw [hbot i hi]
      exact hsle_bot_left _ _
  have hswap : ∀ i j : ℕ, (g : ℝ) + i + j = g + j + i := fun i j => by ring
  have hHS : ∀ a a' : Fin 3, a ≠ a' → ∀ i j : ℕ, HSLe (incSpace μ γ φ z (K3 a i))
      (incSpace μ γ φ z (K3 a' j)) (Cd * (3 : ℝ) ^ (-(ξ * ((g : ℝ) + i + j)))) := by
    intro a a' haa i j
    fin_cases a <;> fin_cases a'
    · exact absurd rfl haa
    · exact h01 i j
    · exact h02 i j
    · rw [hswap]
      exact hsle_symm (h01 j i)
    · exact absurd rfl haa
    · rw [hswap]
      exact hsle_symm (h21 j i)
    · rw [hswap]
      exact hsle_symm (h02 j i)
    · exact h21 i j
    · exact absurd rfl haa
  have hanti : ∀ a, Antitone (K3 a) := by
    intro a
    fin_cases a
    · exact hE.antitone
    · exact hE'.antitone
    · intro i j hij x hx
      change x ∈ MM j at hx
      change x ∈ MM i
      rcases eq_or_ne j 0 with rfl | hj
      · rwa [Nat.le_zero.mp hij]
      · simp [hMM, hj] at hx
  have hempty : ∀ a, ∃ i, K3 a i = ∅ := by
    intro a
    fin_cases a
    · exact hE.eventually_empty
    · exact hE'.eventually_empty
    · exact ⟨1, rfl⟩
  have hEm : ∀ a, MeasurableSet (E3 a) := by
    intro a
    fin_cases a
    · exact hE.measurableSet
    · exact hE'.measurableSet
    · exact MeasurableSet.univ
  have hEd : ∀ a, DependsOnInc z (K3 a 0) (· ∈ E3 a) := by
    intro a
    fin_cases a
    · exact hE.depends
    · exact hE'.depends
    · exact fun f g' _ => rfl
  have hne : ∀ F : Set C(Plane, ℝ), P.real {ω | ψ ω ∈ F} ≠ 0 → P {ω | ψ ω ∈ F} ≠ 0 :=
    fun F h h' => h (by rw [measureReal_def, h', ENNReal.toReal_zero])
  have hP0 : ∀ a, P {ω | ψ ω ∈ E3 a} ≠ 0 := by
    intro a
    fin_cases a
    · exact hne E h0.1
    · exact hne E' h0.2
    · simp [hE3]
  have hrat : ∀ a (i : ℕ), (K3 a i).Nonempty → ∃ F : Set C(Plane, ℝ), MeasurableSet F ∧
      DependsOnInc z (K3 a (i + 1)) (· ∈ F) ∧ E3 a ⊆ F ∧
      P {ω | ψ ω ∈ F} ≤ ENNReal.ofReal (Real.exp (A * (1 + i))) * P {ω | ψ ω ∈ E3 a} := by
    intro a i hi
    fin_cases a
    · exact hE.ratio i hi
    · exact hE'.ratio i hi
    · refine ⟨univ, MeasurableSet.univ, fun f g' _ => rfl, subset_univ _, ?_⟩
      refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp ?_))
      positivity
  have key := hcomp φ μ γ Ω P ψ hψ (fun _ => z) K3 g A hanti hempty (Nat.cast_nonneg g) hA
    (by simpa using hgc) hHS E3 hEm hEd hP0 hrat
  have hD : ∏ a, P {ω | ψ ω ∈ E3 a} = P {ω | ψ ω ∈ E} * P {ω | ψ ω ∈ E'} := by
    rw [Fin.prod_univ_three]
    change P {ω | ψ ω ∈ E} * P {ω | ψ ω ∈ E'} * P univ = _
    rw [measure_univ, mul_one]
  have hE0 : P {ω | ψ ω ∈ E} * P {ω | ψ ω ∈ E'} ≠ 0 := mul_ne_zero (hne E h0.1) (hne E' h0.2)
  have hEt : P {ω | ψ ω ∈ E} * P {ω | ψ ω ∈ E'} ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hall : ∀ (ω : Ω), (∀ a, ψ ω ∈ E3 a) ↔ ψ ω ∈ E ∩ E' := by
    intro ω
    simp [Fin.forall_fin_succ, hE3]
  constructor
  · have h1 := (key univ MeasurableSet.univ fun _ _ _ => by simp).1
    simp only [mem_univ, and_true, hD] at h1
    have hp : P {ω | ∀ a, ψ ω ∈ E3 a} = P {ω | ψ ω ∈ E ∩ E'} :=
      congrArg P (Set.ext fun ω => hall ω)
    have hq : (Measure.pi fun _ : Fin 3 => P) {ω | ∀ a, ψ (ω a) ∈ E3 a} =
        P {ω | ψ ω ∈ E} * P {ω | ψ ω ∈ E'} := by
      rw [pi_box]
      change _ * _ * P (ψ ⁻¹' univ) = _
      rw [preimage_univ, measure_univ, mul_one]
      rfl
    rw [hp, hq, sq] at h1
    have h2 := (ENNReal.mul_le_mul_iff_left hE0 hEt).mp h1
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) h2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCf.le] at h3
    simp only [← measureReal_def] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)
  · have h1 := (key {f | f 2 ∈ B} (measurable_pi_apply 2 hBm) fun f f' hff => by
      have := hBd (f 2) (f' 2) (hff 2)
      exact Iff.of_eq this).2
    simp only [hD, mem_ofPred_eq] at h1
    have hp : P {ω | (∀ a, ψ ω ∈ E3 a) ∧ ψ ω ∈ B} = P {ω | ψ ω ∈ E ∩ E' ∩ B} :=
      congrArg P (Set.ext fun ω => and_congr_left' (hall ω))
    have hq : (Measure.pi fun _ : Fin 3 => P) {ω | (∀ a, ψ (ω a) ∈ E3 a) ∧ ψ (ω 2) ∈ B} =
        P {ω | ψ ω ∈ E} * P {ω | ψ ω ∈ E'} * P {ω | ψ ω ∈ B} := by
      have : {ω : Fin 3 → Ω | (∀ a, ψ (ω a) ∈ E3 a) ∧ ψ (ω 2) ∈ B} =
          {ω | ∀ a, ψ (ω a) ∈ (![E, E', B] : Fin 3 → Set C(Plane, ℝ)) a} := by
        ext ω
        simp [Fin.forall_fin_succ, hE3, and_assoc]
      rw [this, pi_box]
      rfl
    rw [hp, hq] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hEt (measure_ne_top _ _))) hEt) h1
    simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCf.le] at h2
    simp only [← measureReal_def] at h2
    set x := P.real {ω | ψ ω ∈ E} with hx
    set y := P.real {ω | ψ ω ∈ E'} with hy
    set w := P.real {ω | ψ ω ∈ B} with hw
    set p := P.real {ω | ψ ω ∈ E ∩ E' ∩ B} with hp'
    have hx0 : 0 ≤ x := measureReal_nonneg
    have hy0 : 0 ≤ y := measureReal_nonneg
    have hw0 : 0 ≤ w := measureReal_nonneg
    have h3 : p ^ 2 ≤ ((Cf + 1) * x * y * √w) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hw0]
      refine h2.trans (le_of_eq_of_le (show _ = Cf * (x * y) ^ 2 * w by ring) ?_)
      refine mul_le_mul_of_nonneg_right ?_ hw0
      rw [mul_assoc (Cf + 1), mul_pow (Cf + 1)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    exact le_of_sq_le_sq h3 (by positivity)

end PlanarASD
