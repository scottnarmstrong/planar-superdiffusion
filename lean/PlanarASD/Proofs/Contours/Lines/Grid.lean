module

public import PlanarASD.Proofs.Contours.Lines.Boundary
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Elementary facts for (9.8), proof of Proposition 9.2: the choice of the position of the grid,
the covering of a set of levels from finitely many of them, and the segments on the four sides of a
square. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD.CurveLines

/-- The point of the line `{x: x (other axis) = c}` with the coordinate `t`. -/
@[expose] noncomputable def linePt (a : Fin 2) (c t : ℝ) : Plane :=
  (⟨a, c, 0, 0⟩ : AxisSegment).point t

lemma point_eq_linePt (I : AxisSegment) (t : ℝ) : I.point t = linePt I.axis I.level t := rfl

lemma linePt_eq_add (a : Fin 2) (c t : ℝ) :
    linePt a c t = linePt a c 0 + t • EuclideanSpace.single a (1 : ℝ) := by
  ext i
  fin_cases a <;> fin_cases i <;> simp [linePt, AxisSegment.point]

lemma continuous_linePt (a : Fin 2) : Continuous fun q : ℝ × ℝ => linePt a q.2 q.1 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : i = a
  · simp only [ite_eq_left h]
    exact continuous_fst
  · simp only [ite_eq_right h]
    exact continuous_snd

lemma norm_linePt_sub (a : Fin 2) (c t t' : ℝ) : ‖linePt a c t - linePt a c t'‖ = |t - t'| := by
  have e : linePt a c t - linePt a c t' = (t - t') • EuclideanSpace.single a (1 : ℝ) := by
    rw [linePt_eq_add a c t, linePt_eq_add a c t', sub_smul]
    abel
  rw [e, norm_smul, PiLp.norm_single]
  simp

/-- A segment with two different ends in the boundary of a square lies on one of its sides. -/
lemma segment_side {I : AxisSegment} {z : Plane} {l : ℝ} (hlt : I.lo < I.hi)
    (h : I.carrier ⊆ frontier (closedSquare z l)) :
    (I.level = z I.axis.rev + l / 2 ∨ I.level = z I.axis.rev - l / 2) ∧
      z I.axis - l / 2 ≤ I.lo ∧ I.hi ≤ z I.axis + l / 2 := by
  have on : ∀ t ∈ Icc I.lo I.hi, |t - z I.axis| ≤ l / 2 ∧ |I.level - z I.axis.rev| ≤ l / 2 ∧
      (|t - z I.axis| = l / 2 ∨ |I.level - z I.axis.rev| = l / 2) := by
    intro t ht
    have hm := h ⟨t, ht, rfl⟩
    rw [point_eq_linePt, mem_frontier_closedSquare_iff] at hm
    have key : ∀ a : Fin 2, supDist z (linePt a I.level t) =
        max |t - z a| |I.level - z a.rev| := by
      intro a
      fin_cases a
      · rfl
      · exact max_comm _ _
    rw [key] at hm
    have h1 := le_max_left |t - z I.axis| |I.level - z I.axis.rev|
    have h2 := le_max_right |t - z I.axis| |I.level - z I.axis.rev|
    refine ⟨h1.trans hm.le, h2.trans hm.le, ?_⟩
    rcases max_choice |t - z I.axis| |I.level - z I.axis.rev| with e | e
    · exact Or.inl (e ▸ hm)
    · exact Or.inr (e ▸ hm)
  have o1 := on I.lo (left_mem_Icc.2 hlt.le)
  have o2 := on I.hi (right_mem_Icc.2 hlt.le)
  have om := on ((I.lo + I.hi) / 2) ⟨by linarith, by linarith⟩
  have b1 := abs_le.1 o1.1
  have b2 := abs_le.1 o2.1
  have hmid : |(I.lo + I.hi) / 2 - z I.axis| < l / 2 := by
    rw [abs_lt]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have hlev := om.2.2.resolve_left hmid.ne
  have hl2 : 0 ≤ l / 2 := (abs_nonneg _).trans om.2.1
  refine ⟨?_, by linarith [b1.1], by linarith [b2.2]⟩
  rcases (abs_eq hl2).1 hlev with e | e
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The level of the side `e` of the square, for the direction `a`. -/
@[expose] noncomputable def sideLevel (z : Plane) (l : ℝ) (σ : Fin 2 × Bool) : ℝ :=
  z σ.1.rev + if σ.2 then l / 2 else -(l / 2)

/-- The sum over segments with disjoint interiors on the boundary of a square is at most the sum
over the four sides, for a superadditive quantity. -/
lemma sum_segments_le {z : Plane} {l : ℝ} {n : ℕ} (I : Fin n → AxisSegment)
    (hsub : ∀ m, (I m).carrier ⊆ frontier (closedSquare z l))
    (hdisj : Pairwise fun m m' => Disjoint (I m).inner (I m').inner)
    (F : Fin 2 → ℝ → Set ℝ → ℝ≥0∞) (hF0 : ∀ a c J, volume J = 0 → F a c J = 0)
    (hF : ∀ (a : Fin 2) (c : ℝ) (S : Set ℝ) (t : Finset (Fin n)) (J : Fin n → Set ℝ),
      (∀ m ∈ t, MeasurableSet (J m)) → (t : Set (Fin n)).PairwiseDisjoint J →
      (∀ m ∈ t, J m ⊆ S) → ∑ m ∈ t, F a c (J m) ≤ F a c S) :
    ∑ m, F (I m).axis (I m).level (Ioo (I m).lo (I m).hi) ≤
      ∑ σ : Fin 2 × Bool, F σ.1 (sideLevel z l σ) (Icc (z σ.1 - l / 2) (z σ.1 + l / 2)) := by
  classical
  set side : Fin n → Fin 2 × Bool := fun m =>
    ((I m).axis, decide ((I m).level = z (I m).axis.rev + l / 2)) with hside
  rw [← Finset.sum_fiberwise Finset.univ side]
  refine Finset.sum_le_sum fun σ _ => ?_
  set t := (Finset.univ.filter fun m => side m = σ).filter fun m => (I m).lo < (I m).hi with ht
  have facts : ∀ m ∈ t, (I m).axis = σ.1 ∧ (I m).level = sideLevel z l σ ∧
      Ioo (I m).lo (I m).hi ⊆ Icc (z σ.1 - l / 2) (z σ.1 + l / 2) := by
    intro m hm
    rw [ht, Finset.mem_filter, Finset.mem_filter] at hm
    obtain ⟨⟨-, hs⟩, hlt⟩ := hm
    obtain ⟨hlev, h1, h2⟩ := segment_side hlt (hsub m)
    have ha : (I m).axis = σ.1 := congrArg Prod.fst hs
    have hb : decide ((I m).level = z (I m).axis.rev + l / 2) = σ.2 := congrArg Prod.snd hs
    refine ⟨ha, ?_, ha ▸ Ioo_subset_Icc_self.trans (Icc_subset_Icc h1 h2)⟩
    unfold sideLevel
    rw [← ha, ← hb]
    rcases hlev with e | e
    · rw [decide_eq_true e]
      exact e
    · by_cases e' : (I m).level = z (I m).axis.rev + l / 2
      · rw [decide_eq_true e']
        exact e'
      · rw [decide_eq_false e']
        exact e.trans (sub_eq_add_neg _ _)
  have zero : ∑ m ∈ Finset.univ.filter (fun m => side m = σ),
      F (I m).axis (I m).level (Ioo (I m).lo (I m).hi) =
      ∑ m ∈ t, F (I m).axis (I m).level (Ioo (I m).lo (I m).hi) := by
    refine (Finset.sum_filter_of_ne fun m _ hm => ?_).symm
    by_contra h
    exact hm (hF0 _ _ _ (by rw [Real.volume_Ioo, ENNReal.ofReal_of_nonpos (by linarith)]))
  rw [zero, Finset.sum_congr rfl fun m hm => by rw [(facts m hm).1, (facts m hm).2.1]]
  refine hF _ _ _ t _ (fun _ _ => measurableSet_Ioo) ?_ fun m hm => (facts m hm).2.2
  intro m hm m' hm' hne
  have d := hdisj hne
  refine disjoint_left.2 fun x hx hx' => ?_
  have e1 := facts m hm
  have e2 := facts m' hm'
  refine disjoint_left.1 d ⟨x, hx, rfl⟩ ⟨x, hx', ?_⟩
  rw [point_eq_linePt, point_eq_linePt, e1.1, e1.2.1, e2.1, e2.2.1]

/-- There is a position of the grid at which two functions are both at most three times their
averages. -/
lemma exists_offset {ρ A B : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (If : ∫⁻ x in Ico 0 ρ, f x ≤ ENNReal.ofReal A)
    (Ig : ∫⁻ x in Ico 0 ρ, g x ≤ ENNReal.ofReal B) :
    ∃ x ∈ Ico 0 ρ, f x ≤ ENNReal.ofReal (3 * A / ρ) ∧ g x ≤ ENNReal.ofReal (3 * B / ρ) := by
  have bad : ∀ (f : ℝ → ℝ≥0∞) (A : ℝ), Measurable f → 0 ≤ A →
      ∫⁻ x in Ico 0 ρ, f x ≤ ENNReal.ofReal A →
      volume.restrict (Ico 0 ρ) {x | ENNReal.ofReal (3 * A / ρ) < f x} ≤
        ENNReal.ofReal (ρ / 3) := by
    intro f A hf hA If
    rcases hA.eq_or_lt with h | h
    · have h0 : ∫⁻ x in Ico 0 ρ, f x = 0 := by
        rw [← h, ENNReal.ofReal_zero] at If
        exact le_antisymm If zero_le
      have : ∀ᵐ x ∂volume.restrict (Ico 0 ρ), ¬ ENNReal.ofReal (3 * A / ρ) < f x := by
        filter_upwards [(lintegral_eq_zero_iff hf).1 h0] with x hx
        rw [hx]
        exact not_lt_zero
      rw [ae_iff] at this
      simp only [not_not] at this
      rw [this]
      exact zero_le
    have c0 : 0 < 3 * A / ρ := by positivity
    refine (measure_mono fun x hx => le_of_lt (mem_ofPred_eq ▸ hx)).trans
      ((meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.2 c0).ne'
        ENNReal.ofReal_ne_top).trans ?_)
    refine ENNReal.div_le_of_le_mul (If.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  by_contra hcon
  push Not at hcon
  have cover : Ico (0 : ℝ) ρ ⊆ {x | ENNReal.ofReal (3 * A / ρ) < f x} ∪
      {x | ENNReal.ofReal (3 * B / ρ) < g x} := by
    intro x hx
    rcases le_or_gt (f x) (ENNReal.ofReal (3 * A / ρ)) with h | h
    · exact Or.inr (hcon x hx h)
    · exact Or.inl h
  have h1 : volume.restrict (Ico 0 ρ) (Ico 0 ρ) ≤ ENNReal.ofReal (ρ / 3) +
      ENNReal.ofReal (ρ / 3) :=
    (measure_mono cover).trans ((measure_union_le _ _).trans
      (add_le_add (bad f A hf hA If) (bad g B hg hB Ig)))
  rw [Measure.restrict_apply_self, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

/-- The integrals over the translates of `[0, ρ)` add up. -/
lemma sum_lintegral_translates_le {b ρ Λ : ℝ} (hρ : 0 ≤ ρ) {m : ℕ} (hm : (m : ℝ) * ρ ≤ Λ)
    (G : ℝ → ℝ≥0∞) :
    ∑ k ∈ Finset.range m, ∫⁻ x in Ico 0 ρ, G (b + x + k * ρ) ≤ ∫⁻ c in Icc b (b + Λ), G c := by
  have e : ∀ k : ℕ, ∫⁻ x in Ico 0 ρ, G (b + x + k * ρ) =
      ∫⁻ c in Ico (b + k * ρ) (b + k * ρ + ρ), G c := by
    intro k
    have h := (measurePreserving_add_left volume (b + k * ρ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft (b + k * ρ)).measurableEmbedding G
      (Ico (b + k * ρ) (b + k * ρ + ρ))
    rw [preimage_const_add_Ico, sub_self, add_sub_cancel_left] at h
    rw [← h]
    refine setLIntegral_congr_fun measurableSet_Ico fun x _ => ?_
    rw [add_right_comm]
  simp only [e]
  have hd : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k : ℕ => Ico (b + k * ρ) (b + k * ρ + ρ) := by
    intro i _ j _ hij
    have key : ∀ i j : ℕ, i < j →
        Disjoint (Ico (b + i * ρ) (b + i * ρ + ρ)) (Ico (b + j * ρ) (b + j * ρ + ρ)) := by
      intro i j hij
      refine disjoint_left.2 fun x hx hx' => ?_
      have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      have h2 := mul_le_mul_of_nonneg_right h1 hρ
      linarith [hx.2, hx'.1]
    rcases lt_or_gt_of_ne hij with h | h
    · exact key _ _ h
    · exact (key _ _ h).symm
  rw [← lintegral_biUnion_finset hd fun _ _ => measurableSet_Ico]
  refine lintegral_mono_set (iUnion₂_subset fun k hk x hx => ?_)
  have h1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hk
  have h2 := mul_le_mul_of_nonneg_right h1 hρ
  have h3 : 0 ≤ (k : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- A bounded set of reals, each finite part of which is covered by at most `n₀` groups with small
total diameter, has small measure. -/
lemma volume_le_of_groups {E : Set ℝ} (hE : Bornology.IsBounded E) {B n₀ : ℝ} (hn₀ : 0 ≤ n₀)
    (h : ∀ F : Finset ℝ, ↑F ⊆ E → ∃ (n : ℕ) (g : F → Fin n) (D : Fin n → ℝ), (n : ℝ) ≤ n₀ ∧
      (∀ m, 0 ≤ D m) ∧ (∀ i j : F, g i = g j → |(i : ℝ) - j| ≤ D (g i)) ∧ ∑ m, D m ≤ B) :
    volume E ≤ ENNReal.ofReal (2 * B) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have δ0 : (0 : ℝ) < δ := hδ
  set ε : ℝ := δ / (2 * n₀ + 1) with hε
  have ε0 : 0 < ε := div_pos δ0 (by linarith)
  have tb : TotallyBounded E :=
    hE.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨t, htE, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded tb ε ε0
  obtain ⟨F, hF⟩ : ∃ F : Finset ℝ, ∀ y, y ∈ F ↔ y ∈ t :=
    ⟨htf.toFinset, fun y => htf.mem_toFinset⟩
  obtain ⟨n, g, D, hn, hD, hg, hsum⟩ := h F fun y hy => htE ((hF y).1 hy)
  set M := Finset.univ.image g with hM
  have rep : ∀ m, ∃ x : ℝ, m ∈ M → ∃ i : F, g i = m ∧ (i : ℝ) = x := fun m => by
    by_cases hm : m ∈ M
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
      exact ⟨i, fun _ => ⟨i, hi, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose r hr using rep
  have cover : E ⊆ ⋃ m ∈ M, Icc (r m - D m - ε) (r m + D m + ε) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    have hyF : y ∈ F := (hF y).2 hy
    set i : F := ⟨y, hyF⟩ with hi
    have hgM : g i ∈ M := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine mem_iUnion₂.2 ⟨g i, hgM, ?_⟩
    obtain ⟨j, hj, hjr⟩ := hr _ hgM
    have h1 := hg i j hj.symm
    rw [abs_le, hjr] at h1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hxy
    have e : (i : ℝ) = y := rfl
    exact ⟨by linarith [h1.1, h1.2, hxy.1], by linarith [h1.1, h1.2, hxy.2]⟩
  have vol : volume E ≤ ENNReal.ofReal (∑ m, (2 * D m + 2 * ε)) := by
    refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ => by have := hD m; positivity]
    refine (Finset.sum_le_sum fun m _ => le_of_eq ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ M))
    rw [Real.volume_Icc]
    congr 1
    ring
  have last : ∑ m, (2 * D m + 2 * ε) ≤ 2 * B + δ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h1 : (n : ℝ) * (2 * ε) ≤ n₀ * (2 * ε) := mul_le_mul_of_nonneg_right hn (by positivity)
    have h2 : n₀ * (2 * ε) ≤ δ := by
      have : ε * (2 * n₀ + 1) = δ := by
        rw [hε, div_mul_cancel₀]
        positivity
      nlinarith
    linarith
  refine vol.trans ((ENNReal.ofReal_le_ofReal last).trans (ENNReal.ofReal_add_le.trans ?_))
  rw [ENNReal.ofReal_coe_nnreal]

end PlanarASD.CurveLines

end
