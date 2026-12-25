module

public import PlanarASD.Statements.Crossings.Ratio
public import PlanarASD.Statements.Field.Stream
import Mathlib.Tactic.Linarith
import PlanarASD.Proofs.Closing.Close3
import PlanarASD.Proofs.Crossings.Ratio.Norms

/-! # Common steps of the two lower bounds

The steps that the first lower bound (proof of Proposition 6.8) and the extension of a crossing have
in common: the choice of integers `a_j ≥ X_j` of positive probability, the size of the stream on
the annuli, the shift, and the curves as paths. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarASD.Ratio

/-- A part of a curve is a path. -/
theorem joinedIn_curve {X : Type*} [TopologicalSpace X] {Γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    {F : Set X} (hΓ : ContinuousOn Γ (Icc a b)) (hF : ∀ s ∈ Icc a b, Γ s ∈ F) :
    JoinedIn F (Γ a) (Γ b) := by
  have h1 : IsPathConnected (Icc a b) := (convex_Icc a b).isPathConnected (nonempty_Icc.2 hab)
  have h2 := h1.image' hΓ
  exact (h2.joinedIn _ (mem_image_of_mem Γ (left_mem_Icc.2 hab)) _
    (mem_image_of_mem Γ (right_mem_Icc.2 hab))).mono (image_subset_iff.2 hF)

theorem exists_index {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 3 ^ m) :
    ∃ j ∈ Icc 1 m, 3 ^ (j - 1) ≤ s ∧ s ≤ 3 ^ j := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨1, ⟨le_rfl, le_rfl⟩, by simpa using h1, h2⟩
  | succ m hm ih =>
    rcases le_total s (3 ^ m) with h | h
    · obtain ⟨j, hj, h3⟩ := ih h
      exact ⟨j, ⟨hj.1, hj.2.trans (Nat.le_succ m)⟩, h3⟩
    · exact ⟨m + 1, ⟨by lia, le_rfl⟩, by simpa using h, h2⟩

/-- The indices `1, …, n`. -/
@[expose] def indices (n : ℕ) : Finset ℤ :=
  Finset.univ.map ⟨fun i : Fin n => (i : ℤ) + 1, fun i j h => by
    have h' : (i : ℤ) + 1 = j + 1 := h
    exact Fin.ext (by lia)⟩

theorem card_indices (n : ℕ) : (indices n).card = n := by simp [indices]

theorem mem_indices {n : ℕ} {j : ℤ} (h : j ∈ indices n) : 1 ≤ j := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h
  change (1 : ℤ) ≤ (i : ℤ) + 1
  lia

/-- Integers `a_j ≥ X_j` whose squares have a bounded sum, proof of Proposition 6.8. -/
theorem exists_family {γ V : ℝ} (hV : 0 ≤ V) {n : ℕ} {f : C(Plane, ℝ)}
    (h : ∑ j ∈ indices n, (1 + annulusNorm γ j f) ^ 2 ≤ ENNReal.ofReal V) :
    ∃ w : Fin n → ℕ, ((∀ i, 1 ≤ w i) ∧ ∑ i, (w i : ℝ) ^ 2 ≤ V) ∧
      ∀ i : Fin n, annulusNorm γ ((i : ℤ) + 1) f ≤ w i := by
  rw [indices, Finset.sum_map] at h
  change ∑ i : Fin n, (1 + annulusNorm γ ((i : ℤ) + 1) f) ^ 2 ≤ _ at h
  set X : Fin n → ℝ≥0∞ := fun i => annulusNorm γ ((i : ℤ) + 1) f with hX
  have hfin : ∀ i, (1 + X i) ^ 2 ≠ ∞ := fun i =>
    ((Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ i)).trans h |>.trans_lt
      ENNReal.ofReal_lt_top).ne
  have hXf : ∀ i, X i ≠ ∞ := fun i hi => hfin i (by rw [hi]; simp)
  refine ⟨fun i => ⌊(X i).toReal⌋₊ + 1, ⟨fun i => Nat.le_add_left _ _, ?_⟩, fun i => ?_⟩
  · have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_sum fun i _ => hfin i, ENNReal.toReal_ofReal hV] at h1
    refine (Finset.sum_le_sum fun i _ => ?_).trans h1
    rw [ENNReal.toReal_pow, ENNReal.toReal_add (by simp) (hXf i), ENNReal.toReal_one]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith [Nat.floor_le (ENNReal.toReal_nonneg (a := X i))]
  · change X i ≤ _
    rw [← ENNReal.ofReal_toReal (hXf i), ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    exact (Nat.lt_floor_add_one _).le

/-- The set of the families, as a finite set. -/
theorem exists_families (n : ℕ) {V : ℝ} (hV : 0 ≤ V) : ∃ W : Finset (Fin n → ℕ),
    (∀ w, w ∈ W ↔ (∀ i, 1 ≤ w i) ∧ ∑ i, (w i : ℝ) ^ 2 ≤ V) ∧ (W.card : ℝ) ≤ Real.exp V := by
  have h := NormCount.proof (Fin n) V hV
  set S : Set (Fin n → ℕ) := {w | (∀ i, 1 ≤ w i) ∧ ∑ i, (w i : ℝ) ^ 2 ≤ V}
  have hfin : S.Finite := by
    rw [← encard_ne_top_iff]
    intro h1
    rw [h1] at h
    simp at h
  refine ⟨hfin.toFinset, fun w => hfin.mem_toFinset, ?_⟩
  rwa [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos V).le] at h

/-- One of finitely many events has a large probability. -/
theorem exists_large {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Finset α) {B : α → Set Ω} {E : Set Ω} (hE : E ⊆ ⋃ a ∈ W, B a) {p L : ℝ} (hp : 0 < p)
    (hpE : p ≤ P.real E) (hL : 0 < L) (hW : (W.card : ℝ) ≤ L) : ∃ a ∈ W, p / L ≤ P.real (B a) := by
  by_contra! h
  have h1 : P.real E ≤ ∑ a ∈ W, P.real (B a) :=
    (measureReal_mono hE (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty] at h1
    linarith
  have h2 : ∑ a ∈ W, P.real (B a) < ∑ _a ∈ W, p / L := Finset.sum_lt_sum_of_nonempty hne h
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (W.card : ℝ) * (p / L) ≤ L * (p / L) :=
    mul_le_mul_of_nonneg_right hW (by positivity)
  rw [mul_div_cancel₀ _ hL.ne'] at h3
  linarith

/-- (6.12): the size of the stream on the annulus `j`. -/
theorem abs_sub_le {γ w : ℝ} (hγ : 0 < γ) (hw : 0 ≤ w) {j : ℕ} (hj : 1 ≤ j) {f : C(Plane, ℝ)}
    (h : annulusNorm γ j f ≤ ENNReal.ofReal w) {x : Plane} (h1 : 3 ^ (j - 1) ≤ ‖x‖)
    (h2 : ‖x‖ ≤ 3 ^ j) : |f x - f 0| ≤ ((3 : ℝ) ^ j) ^ γ * w ∧
      ∀ y : Plane, 3 ^ (j - 1) ≤ ‖y‖ → ‖y‖ ≤ 3 ^ j →
        |f x - f y| ≤ ((3 : ℝ) ^ j) ^ γ * w * (((3 : ℝ) ^ j)⁻¹ * ‖x - y‖) ^ (γ / 2) := by
  have hz : (3 : ℝ) ^ ((j : ℤ) - 1) = 3 ^ (j - 1) := by
    rw [← zpow_natCast, Nat.cast_sub hj, Nat.cast_one]
  have h3 := (AnnulusNormFacts.proof γ j hγ).2.2 f w hw h
  simp only [hz, zpow_natCast, annulus, mem_ofPred_eq, sub_zero] at h3
  exact ⟨(h3 x ⟨h1, h2⟩).1, fun y h4 h5 => (h3 x ⟨h1, h2⟩).2 y ⟨h4, h5⟩⟩

/-- The shift that adds `H`, with real numbers. -/
theorem shift_real {φ : Plane → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hφ : IsKernel φ)
    (hμ : IsScaleMeasure μ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ γ ∈ Icc a b, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ → ∀ (H : C(Plane, ℝ)) (M : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) H → HasCompactSupport H → H 0 = 0 → 0 ≤ M →
      homSobolevSq (1 + γ) H ≤ ENNReal.ofReal M → ∀ B E T : Set C(Plane, ℝ), MeasurableSet B →
      MeasurableSet E → (∀ f, f + H ∈ E ↔ f ∈ E) → B ⊆ E → (∀ f ∈ B, f + H ∈ T) →
      P.real {ω | ψ ω ∈ B} ^ 2 ≤
        Real.exp (C * M) * P.real {ω | ψ ω ∈ E} * P.real {ω | ψ ω ∈ T} := by
  obtain ⟨C, hC⟩ := StreamShift.proof φ μ hφ hμ (min a (1 - b)) (lt_min ha (by linarith))
  refine ⟨|C|, abs_nonneg C, ?_⟩
  intro γ hγ Ω _ P _ ψ hψ H M hH hHc hH0 hM hn B E T hB hE hEi hBE hT
  have he : H - .const _ (H 0) = H := by
    ext x
    simp [hH0]
  have h := hC γ ⟨(min_le_left _ _).trans hγ.1, by linarith [min_le_right a (1 - b), hγ.2]⟩ Ω P ψ
    hψ H M.toNNReal hH hHc hn B E T hB hE (by rwa [he]) hBE (by rwa [he])
  rw [Real.coe_toNNReal M hM] at h
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) (measure_ne_top _ _)) h
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  refine h2.trans ?_
  have h3 : Real.exp (C * M) ≤ Real.exp (|C| * M) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) hM)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 measureReal_nonneg)
    measureReal_nonneg

/-- The points `(R, 0)` and `(-R, 0)`. -/
@[expose] noncomputable def opp (R : ℝ) (σ : ℤˣ) : Plane :=
  (((σ : ℤ) : ℝ) * R) • EuclideanSpace.single 0 1

theorem norm_opp {R : ℝ} (hR : 0 ≤ R) (σ : ℤˣ) : ‖opp R σ‖ = R := by
  rw [opp, norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul,
    Real.norm_of_nonneg hR]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

theorem norm_opp_sub {R : ℝ} (hR : 0 ≤ R) : ‖opp R 1 - opp R (-1)‖ = 2 * R := by
  rw [opp, opp, ← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  rw [show 1 * R - -1 * R = 2 * R by ring, Real.norm_of_nonneg (by linarith)]

/-- A family that is continued by ones. -/
@[expose] def pad {n : ℕ} (w : Fin n → ℕ) (i : ℕ) : ℝ := if h : i < n then w ⟨i, h⟩ else 1

theorem one_le_pad {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (i : ℕ) : 1 ≤ pad w i := by
  unfold pad
  split_ifs with h
  · exact_mod_cast hw _
  · exact le_rfl

theorem sum_pad {n : ℕ} (w : Fin n → ℕ) :
    ∑ i ∈ Finset.range n, pad w i ^ 2 = ∑ i, (w i : ℝ) ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => pad w i ^ 2)]
  exact Finset.sum_congr rfl fun i _ => by simp [pad]

theorem one_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Set Ω} {q : ℝ} (h : P.real Aᶜ ≤ q) : 1 - q ≤ P.real A := by
  have h1 := measureReal_union_le (μ := P) A Aᶜ
  rw [union_compl_self, probReal_univ] at h1
  linarith

/-- Where the shift is twice the bound of the stream, the sum has the sign `σ`, §6.5. -/
theorem sign_pos {σ : ℤˣ} {g h W : ℝ} (hg : |g| ≤ W) (hW : 0 < W)
    (hh : 2 * W ≤ ((σ : ℤ) : ℝ) * h) : 0 < ((σ : ℤ) : ℝ) * (g + h) := by
  have := abs_le.1 hg
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hh ⊢ <;> linarith

end PlanarASD.Ratio
