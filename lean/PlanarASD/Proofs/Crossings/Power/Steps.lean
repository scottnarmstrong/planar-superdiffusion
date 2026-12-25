module

public import PlanarASD.Defs.Layers
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Topology.Thresholds

/-! # The change of the height in one annulus after the other

The deterministic part of (6.25) and (6.26), proof of Proposition 6.1. The event `𝒮_j^σ` is
`sideCross n σ u` for the function `u = f_j`, and it is an open condition on the stream; there is
no need of the threshold as a function. -/

public section

open MeasureTheory Set

namespace PlanarASD.Power

/-- For the sign `σ` a path in `{σ (f - f 0) + u > 0}` crosses `K(1,3^n)`. -/
@[expose] def sideCross (n : ℕ) (σ : ℤˣ) (u : C(Plane, ℝ)) : Set C(Plane, ℝ) :=
  {f | ∃ x ∈ {x : Plane | ‖x‖ = 1}, ∃ y ∈ {y : Plane | ‖y‖ = 3 ^ n},
    JoinedIn (annulus 0 1 (3 ^ n) ∩ {z | 0 < ((σ : ℤ) : ℝ) * (f z - f 0) + u z}) x y}

variable {n : ℕ} {σ : ℤˣ}

theorem measurableSet_sideCross (u : C(Plane, ℝ)) : MeasurableSet (sideCross n σ u) := by
  let T : C(Plane, ℝ) → C(Plane, ℝ) × ℝ := fun f =>
    (((σ : ℤ) : ℝ) • (f - .const _ (f 0)) + u, 0)
  have hT : Continuous T := by fun_prop
  exact ((PathEventsOpen.proof (annulus 0 1 (3 ^ n)) {x | ‖x‖ = 1} {y | ‖y‖ = 3 ^ n}).preimage
    hT).measurableSet

theorem sideCross_mono {u u' : C(Plane, ℝ)} {f f' : C(Plane, ℝ)}
    (h : ∀ z ∈ annulus 0 1 (3 ^ n),
      ((σ : ℤ) : ℝ) * (f z - f 0) + u z ≤ ((σ : ℤ) : ℝ) * (f' z - f' 0) + u' z)
    (hf : f ∈ sideCross n σ u) : f' ∈ sideCross n σ u' := by
  obtain ⟨x, hx, y, hy, hj⟩ := hf
  exact ⟨x, hx, y, hy, hj.mono fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 (h z hz.1)⟩⟩

theorem mem_crossingAt_iff_sideCross {f : C(Plane, ℝ)} {h : ℝ} :
    f ∈ crossingAt 0 1 (3 ^ n) h ↔ ∀ σ, f ∈ sideCross n σ (.const _ (-h)) := by
  rw [(CrossingEvents.proof 0 1 (3 ^ n) h one_pos (one_le_pow₀ (by norm_num))).1]
  refine forall_congr' fun σ => ?_
  have e : signAbove 0 σ f h =
      {z | 0 < ((σ : ℤ) : ℝ) * (f z - f 0) + (ContinuousMap.const Plane (-h)) z} := by
    ext z
    change h < _ ↔ 0 < _ + -h
    constructor <;> intro h <;> linarith
  rw [e]
  simp only [sub_zero]
  exact ⟨fun ⟨x, y, hx, hy, hj⟩ => ⟨x, hx, y, hy, hj⟩,
    fun ⟨x, hx, y, hy, hj⟩ => ⟨x, y, hx, hy, hj⟩⟩

/-- `χ_j = χ (3^{-j} ·)`. -/
@[expose] noncomputable def cut (χ : C(Plane, ℝ)) (j : ℕ) : C(Plane, ℝ) :=
  ⟨fun x => χ (((3 : ℝ) ^ j)⁻¹ • x), by fun_prop⟩

/-- `f_j = h - 2 h ∑_{i<j} χ_i`. -/
@[expose] noncomputable def heightFn (χ : C(Plane, ℝ)) (h : ℝ) (j : ℕ) : C(Plane, ℝ) :=
  .const _ h - (2 * h) • ∑ i ∈ Finset.range j, cut χ i

variable {χ : C(Plane, ℝ)} {h : ℝ}

theorem heightFn_succ (j : ℕ) (z : Plane) :
    heightFn χ h (j + 1) z = heightFn χ h j z - 2 * h * cut χ j z := by
  simp only [heightFn, ContinuousMap.sub_apply, ContinuousMap.smul_apply, Finset.sum_range_succ,
    ContinuousMap.add_apply, smul_eq_mul]
  ring

/-- `f_n ≤ -h` on `K(1,3^n)`. -/
theorem heightFn_le (hh : 0 ≤ h) (hn : 1 ≤ n) (h0 : ∀ x, 0 ≤ χ x)
    (h1 : ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ 3 → χ x = 1) {z : Plane} (hz : z ∈ annulus 0 1 (3 ^ n)) :
    heightFn χ h n z ≤ -h := by
  have hz1 : 1 ≤ ‖z‖ := by simpa using hz.1
  have hz2 : ‖z‖ ≤ 3 ^ n := by simpa using hz.2
  have key : ∃ i < n, 1 ≤ cut χ i z := by
    obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near hz1 (by norm_num : (1 : ℝ) < 3)
    have hnorm : ∀ k : ℕ, ‖((3 : ℝ) ^ k)⁻¹ • z‖ = ‖z‖ / 3 ^ k := fun k => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    rcases lt_or_ge i n with hin | hin
    · refine ⟨i, hin, le_of_eq (h1 _ ?_ ?_).symm⟩
      · rw [hnorm, one_le_div (by positivity)]
        exact hi1
      · rw [hnorm, div_le_iff₀ (by positivity)]
        rw [pow_succ] at hi2
        linarith
    · have hz3 : ‖z‖ = 3 ^ n :=
        le_antisymm hz2 ((pow_le_pow_right₀ (by norm_num) hin).trans hi1)
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
      refine ⟨k, by lia, le_of_eq (h1 _ ?_ ?_).symm⟩
      · rw [hnorm, one_le_div (by positivity), hz3]
        exact pow_le_pow_right₀ (by norm_num) (by lia)
      · rw [hnorm, div_le_iff₀ (by positivity), hz3, pow_succ]
        linarith
  obtain ⟨i, hi, hi1⟩ := key
  have h2 : cut χ i z ≤ ∑ i ∈ Finset.range n, cut χ i z :=
    Finset.single_le_sum (f := fun i => cut χ i z) (fun i _ => h0 _) (Finset.mem_range.2 hi)
  have h3 : heightFn χ h n z = h - 2 * h * ∑ i ∈ Finset.range n, cut χ i z := by
    simp [heightFn]
  rw [h3]
  nlinarith [mul_nonneg hh (sub_nonneg.2 (hi1.trans h2))]

/-- (6.25) for one realization: if the crossing at the height `-h` is lost at the height `h`, then
it is lost in one step. -/
theorem exists_step (hh : 0 ≤ h) (hn : 1 ≤ n) (h0 : ∀ x, 0 ≤ χ x)
    (h1 : ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ 3 → χ x = 1) {f : C(Plane, ℝ)}
    (hf : f ∈ crossingAt 0 1 (3 ^ n) (-h)) (hf' : f ∉ crossingAt 0 1 (3 ^ n) h) :
    ∃ σ, ∃ j < n, f ∈ sideCross n σ (heightFn χ h j) ∧
      f ∉ sideCross n σ (heightFn χ h (j + 1)) := by
  rw [mem_crossingAt_iff_sideCross] at hf hf'
  push Not at hf'
  obtain ⟨σ, hσ⟩ := hf'
  refine ⟨σ, ?_⟩
  by_contra! hno
  have hall : ∀ j ≤ n, f ∈ sideCross n σ (heightFn χ h j) := by
    intro j
    induction j with
    | zero =>
      refine fun _ => sideCross_mono (fun z _ => ?_) (hf σ)
      simp [heightFn]
    | succ j ih => exact fun hj => hno j hj (ih (by lia))
  exact hσ (sideCross_mono (fun z hz => add_le_add le_rfl (heightFn_le hh hn h0 h1 hz))
    (hall n le_rfl))

/-- `χ_j` vanishes at the origin and on the remaining annuli, proof of Proposition 6.1. -/
theorem cut_eq_zero (h2 : ∀ x, ‖x‖ ≤ 1 / 2 → χ x = 0) (h3 : ∀ x, 4 ≤ ‖x‖ → χ x = 0) {j : ℕ}
    {z : Plane} (hz : 2 * ‖z‖ ≤ 3 ^ j ∨ 4 * 3 ^ j ≤ ‖z‖) : cut χ j z = 0 := by
  have hnorm : ‖((3 : ℝ) ^ j)⁻¹ • z‖ = ‖z‖ / 3 ^ j := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  rcases hz with hz | hz
  · refine h2 _ ?_
    rw [hnorm, div_le_iff₀ (by positivity)]
    linarith
  · refine h3 _ ?_
    rw [hnorm, le_div_iff₀ (by positivity)]
    exact hz

/-- The event `ℬ_j` depends only on `ψ'`, proof of Proposition 6.1. -/
theorem remainingCross_add {g : ℕ} (hg : 1 ≤ g) (h2 : ∀ x, ‖x‖ ≤ 1 / 2 → χ x = 0)
    (h3 : ∀ x, 4 ≤ ‖x‖ → χ x = 0) (j : ℕ) (s : ℝ) (f : C(Plane, ℝ)) :
    f + s • cut χ j ∈ remainingCross g n j h ↔ f ∈ remainingCross g n j h := by
  have hp : ∀ i k : ℕ, i ≤ k → (3 : ℝ) ^ i ≤ 3 ^ k := fun i k h =>
    pow_le_pow_right₀ (by norm_num) h
  have h00 : cut χ j 0 = 0 := cut_eq_zero h2 h3 (Or.inl (by simp))
  have hsame : ∀ z, cut χ j z = 0 →
      (f + s • cut χ j) z - (f + s • cut χ j) 0 = f z - f 0 := fun z hz => by
    simp [hz, h00]
  refine and_congr (imp_congr_right fun hj => ?_) (imp_congr_right fun hj => ?_)
  · refine iff_of_eq ((CrossingEvents.proof 0 1 (3 ^ (j - g)) (-h) one_pos
      (one_le_pow₀ (by norm_num))).2.2.1 _ _ fun z hz => hsame z (cut_eq_zero h2 h3 (Or.inl ?_)))
    have h4 : ‖z‖ ≤ 3 ^ (j - g) := by simpa using hz.2
    have h5 : (3 : ℝ) ^ (j - g) * 3 ≤ 3 ^ j := by
      rw [← pow_succ]
      exact hp _ _ (by lia)
    have : (0 : ℝ) < 3 ^ (j - g) := by positivity
    linarith
  · refine iff_of_eq ((CrossingEvents.proof 0 (3 ^ (j + 1 + g)) (3 ^ n) (-h) (by positivity)
      (hp _ _ hj.le)).2.2.1 _ _ fun z hz => hsame z (cut_eq_zero h2 h3 (Or.inr ?_)))
    have h4 : 3 ^ (j + 1 + g) ≤ ‖z‖ := by simpa using hz.1
    have h5 : (3 : ℝ) ^ j * 3 ^ 2 ≤ 3 ^ (j + 1 + g) := by
      rw [← pow_add]
      exact hp _ _ (by lia)
    have : (0 : ℝ) < 3 ^ j := by positivity
    linarith

/-- `𝒜_0(1,3^n;-h) ⊆ ℬ_j`, proof of Proposition 6.1. -/
theorem crossingAt_subset_remainingCross {g : ℕ} (j : ℕ) (hj : j < n) :
    crossingAt 0 1 (3 ^ n) (-h) ⊆ remainingCross g n j h := by
  have hp : ∀ i k : ℕ, i ≤ k → (3 : ℝ) ^ i ≤ 3 ^ k := fun i k h =>
    pow_le_pow_right₀ (by norm_num) h
  have h1 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
  have hE := (CrossingEvents.proof 0 1 (3 ^ n) (-h) one_pos (h1 n)).2.2.2
  exact fun f hf => ⟨fun _ => hE _ _ _ le_rfl (h1 _) (hp _ _ (by lia)) le_rfl hf,
    fun hj => hE _ _ _ (h1 _) (hp _ _ hj.le) le_rfl le_rfl hf⟩

theorem measurableSet_remainingCross (g n j : ℕ) (h : ℝ) :
    MeasurableSet (remainingCross g n j h) := by
  have h1 := (isOpen_crossingAt 0 1 (3 ^ (j - g)) (-h)).measurableSet
  have h2 := (isOpen_crossingAt 0 (3 ^ (j + 1 + g)) (3 ^ n) (-h)).measurableSet
  exact (MeasurableSet.const _).imp h1 |>.inter ((MeasurableSet.const _).imp h2)

/-- Two values of the coordinate for which the crossing is lost in the step `j` differ by at most
`2 h`, proof of Proposition 6.1. -/
theorem step_interval (h0 : ∀ x, 0 ≤ χ x) (h2 : ∀ x, ‖x‖ ≤ 1 / 2 → χ x = 0) (j : ℕ)
    (f : C(Plane, ℝ)) {s s' : ℝ}
    (hs : f + s • cut χ j ∉ sideCross n σ (heightFn χ h (j + 1)))
    (hs' : f + s' • cut χ j ∈ sideCross n σ (heightFn χ h j)) :
    ((σ : ℤ) : ℝ) * s - ((σ : ℤ) : ℝ) * s' ≤ 2 * h := by
  by_contra! hlt
  refine hs (sideCross_mono (fun z _ => ?_) hs')
  have h00 : cut χ j 0 = 0 := h2 _ (by simp)
  have hz : 0 ≤ cut χ j z := h0 _
  rw [heightFn_succ]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, h00]
  nlinarith [mul_nonneg hz (sub_nonneg.2 hlt.le)]

end PlanarASD.Power
