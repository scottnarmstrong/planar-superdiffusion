module

public import PlanarASD.Proofs.Borderline.AssemblyEquality
public import PlanarASD.Proofs.Borderline.Shape
public import PlanarASD.Statements.Borderline.Depth
import Mathlib.Analysis.SpecificLimits.Basic

/-! Proposition 11.1 from the loss at one depth and Lemma 11.6: "the sum over the depths",
proof of Proposition 11.1. The normalized energy is a probability measure, and `T_n[f]` is a closed
set. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PlanarASD

/-! ## The energy measure and the sets `T_n` -/

/-- `𝔪[f]` is a probability measure with a density, §11.1. -/
theorem exists_ringMeasure (hR : RingSolution.Stmt) {ν : ℝ} (hν : 0 < ν) (f : C(Plane, ℝ)) :
    ∃ m : Measure Plane, m univ = 1 ∧ m ≪ volume ∧
      ∀ E, MeasurableSet E → ringMass ν f E = m E := by
  obtain ⟨⟨u, p, hu⟩, -, -, hκ0, hκ1, -⟩ := hR ν hν f
  let m := ((ringEnergy ν f univ)⁻¹ * ENNReal.ofReal ν) •
    (volume.restrict ringDomain).withDensity fun x => ‖p x‖ₑ ^ 2
  have h : ∀ E, MeasurableSet E → ringMass ν f E = m E := fun E hE => by
    rw [ringMass, ringEnergy_eq hR hν hu E, energyOn, ENNReal.div_eq_inv_mul, Measure.smul_apply,
      withDensity_apply _ hE, Measure.restrict_restrict hE, smul_eq_mul, mul_assoc]
  refine ⟨m, ?_, ?_, h⟩
  · rw [← h _ .univ, ringMass, ENNReal.div_self hκ0.ne' hκ1.ne]
  · exact (((withDensity_absolutelyContinuous _ _).trans
      Measure.absolutelyContinuous_restrict).smul_left _)

theorem isClosed_not_separated (f : C(Plane, ℝ)) (j : ℕ) :
    IsClosed {x | ¬ IsSeparatedAt f j x} := by
  let S := Metric.sphere (0 : Plane) 1
  have hl := depthLen_pos j
  let F : Set ((S × S) × Plane) := {q | f (q.2 + (2 * depthLen j) • (q.1.1 : Plane)) =
    f (q.2 + (4 * depthLen j) • (q.1.2 : Plane))}
  have hF : IsClosed F := isClosed_eq (by fun_prop) (by fun_prop)
  have hs : ∀ (x y : Plane) (a : ℝ), 0 < a → y ∈ Metric.sphere x a →
      ∃ s : S, x + a • (s : Plane) = y := fun x y a ha hy => by
    refine ⟨⟨a⁻¹ • (y - x), ?_⟩, ?_⟩
    · rw [mem_sphere_iff_norm] at hy
      rw [mem_sphere_zero_iff_norm, norm_smul, hy, norm_inv, Real.norm_of_nonneg ha.le,
        inv_mul_cancel₀ ha.ne']
    · simp [smul_smul, ha.ne']
  have hs' : ∀ (x : Plane) (a : ℝ) (s : S), 0 < a → x + a • (s : Plane) ∈ Metric.sphere x a :=
    fun x a s ha => by
      have := mem_sphere_zero_iff_norm.1 s.2
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, this, mul_one,
        Real.norm_of_nonneg ha.le]
  convert (isClosedMap_snd_of_compactSpace (X := S × S)) F hF using 1
  ext x
  simp only [mem_ofPred_eq, IsSeparatedAt, Set.not_disjoint_iff, mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, z, hz, h⟩
    obtain ⟨s, rfl⟩ := hs x y _ (by positivity) hy
    obtain ⟨t, rfl⟩ := hs x z _ (by positivity) hz
    exact ⟨((s, t), x), h.symm, rfl⟩
  · rintro ⟨⟨⟨s, t⟩, x'⟩, h, rfl⟩
    exact ⟨_, ⟨_, hs' _ _ s (by positivity), rfl⟩, _, hs' _ _ t (by positivity), h.symm⟩

theorem measurableSet_unseparated (f : C(Plane, ℝ)) (n : ℕ) : MeasurableSet (unseparated f n) := by
  have h : unseparated f n = ringCore ∩ ⋂ j, ⋂ (_ : 5 ≤ j), ⋂ (_ : j < n),
      {x | ¬ IsSeparatedAt f j x} := by
    ext x; simp [unseparated]
  rw [h]
  refine IsClosed.measurableSet (IsClosed.inter ?_ ?_)
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_not_separated f j

theorem unseparated_anti (f : Plane → ℝ) {m n : ℕ} (h : m ≤ n) :
    unseparated f n ⊆ unseparated f m :=
  fun _ hx => ⟨hx.1, fun j h5 hj => hx.2 j h5 (hj.trans_le h)⟩

theorem measurableSet_ringCell (j : ℕ) (k : Fin 2 → ℤ) : MeasurableSet (ringCell j k) :=
  (InverseAsm.isCompact_closedSquare _ _).isClosed.measurableSet

/-- The energies which become separated at different depths add up to at most one. -/
theorem sum_ringMass_le_one (hR : RingSolution.Stmt) {ν : ℝ} (hν : 0 < ν) (f : C(Plane, ℝ))
    (s : Finset ℕ) :
    ∑ j ∈ s, ringMass ν f (unseparated f j \ unseparated f (j + 1)) ≤ 1 := by
  obtain ⟨m, h1, -, hm⟩ := exists_ringMeasure hR hν f
  have hT := fun j => (measurableSet_unseparated f j).diff (measurableSet_unseparated f (j + 1))
  have hd : ∀ i j, i < j → Disjoint (unseparated f i \ unseparated f (i + 1))
      (unseparated f j \ unseparated f (j + 1)) := fun i j hij =>
    Set.disjoint_left.2 fun x hx hx' => hx.2 (unseparated_anti f hij hx'.1)
  rw [Finset.sum_congr rfl fun j _ => hm _ (hT j), ← h1,
    ← measure_biUnion_finset (fun i _ j _ hij => ?_) fun j _ => hT j]
  · exact measure_mono (subset_univ _)
  · rcases lt_or_gt_of_ne hij with h | h
    · exact hd i j h
    · exact (hd j i h).symm

/-! ## The sum over the depths -/

/-- If every point of `W` lies in good cells of at least `a` depths, then `a 𝔪(T_n)` is at most the
sum of the energies in the good cells, for one stream; proof of Proposition 11.1. -/
theorem half_mul_ringMass_le (hR : RingSolution.Stmt) {ν : ℝ} (hν : 0 < ν) (f : C(Plane, ℝ))
    {G : ℕ → (Fin 2 → ℤ) → Prop} {n : ℕ} {a : ℝ} (h : ∀ x ∈ ringCore,
      a ≤ {j : ℕ | 5 ≤ j ∧ j < n ∧ ∃ k, x ∈ ringCell j k ∧ G j k}.ncard) :
    ENNReal.ofReal a * ringMass ν f (unseparated f n) ≤ ∑ j ∈ Finset.Ico 5 n, ∑' k,
      {k | G j k}.indicator (fun k => ringMass ν f (ringCell j k ∩ unseparated f j)) k := by
  classical
  obtain ⟨m, -, -, hm⟩ := exists_ringMeasure hR hν f
  have hT := measurableSet_unseparated f
  have hQ := fun j k => (measurableSet_ringCell j k).inter (hT j)
  have e1 : ∀ j k, {k | G j k}.indicator
      (fun k => ringMass ν f (ringCell j k ∩ unseparated f j)) k =
      ∫⁻ x, {k | G j k}.indicator
        (fun k => (ringCell j k ∩ unseparated f j).indicator 1 x) k ∂m := by
    intro j k
    by_cases hk : G j k
    · simp only [indicator_of_mem (show k ∈ {k | G j k} from hk)]
      rw [lintegral_indicator_one (hQ j k), hm _ (hQ j k)]
    · simp only [indicator_of_notMem (show k ∉ {k | G j k} from hk), lintegral_zero]
  have hme : ∀ j k, Measurable fun x => {k | G j k}.indicator
      (fun k => (ringCell j k ∩ unseparated f j).indicator (1 : Plane → ℝ≥0∞) x) k := by
    intro j k
    by_cases hk : G j k
    · simp only [indicator_of_mem (show k ∈ {k | G j k} from hk)]
      exact measurable_one.indicator (hQ j k)
    · simp only [indicator_of_notMem (show k ∉ {k | G j k} from hk), measurable_const]
  simp only [e1]
  rw [hm _ (hT n), Finset.sum_congr rfl fun j _ => (lintegral_tsum fun k =>
      (hme j k).aemeasurable).symm, ← lintegral_finsetSum _ fun j _ => Measurable.tsum (hme j),
    ← setLIntegral_const]
  refine (setLIntegral_mono' (hT n) fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
  have hset : {j : ℕ | 5 ≤ j ∧ j < n ∧ ∃ k, x ∈ ringCell j k ∧ G j k} =
      ((Finset.Ico 5 n).filter fun j => ∃ k, x ∈ ringCell j k ∧ G j k : Finset ℕ) := by
    ext j; simp [and_assoc]
  have h1 := h x hx.1
  rw [hset, ncard_coe_finset, Finset.card_filter] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_natCast, Nat.cast_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  split_ifs with hk
  · obtain ⟨k, hxk, hk⟩ := hk
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [indicator_of_mem (show k ∈ {k | G j k} from hk), indicator_of_mem]
    · simp
    · exact ⟨hxk, unseparated_anti f (Finset.mem_Ico.1 hj).2.le hx⟩
  · simp

/-- **Proposition 11.1**. -/
theorem LittleEnergy.proof_of (hD : DepthLoss.Stmt) (hG : GoodCells.Stmt)
    (hGm : GoodCellEvent.Stmt) (hR : RingSolution.Stmt) (hm : RingMassMeasurable.Stmt) :
    LittleEnergy.Stmt := by
  obtain ⟨C₀, hC₀, hD⟩ := hD
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ hbd
  obtain ⟨χ, N, b, hχ⟩ := exists_ringShape
  obtain ⟨C₁, hC₁, hD⟩ := hD φ μ hφ hμ γ hγ χ N b hχ
  obtain ⟨M₀, hM₀⟩ := hbd
  obtain ⟨K, M, C, hK, hM, hC, hG⟩ := hG φ μ hφ hμ γ hγ χ N b hχ C₁ M₀ hC₁
  have hG := hG Ω P ψ hψ hM₀
  have hψm : Measurable ψ := hψ.choose_spec.2.measurable
  have key : ∀ τ ∈ Ioc (0 : ℝ) 1, ∃ C' : ℝ, 0 < C' ∧ ∀ ν : ℝ, 0 < ν → ∀ n : ℕ, 6 ≤ n →
      ∫⁻ ω, ringMass ν (ψ ω) (unseparated (ψ ω) n) ∂P ≤
        ENNReal.ofReal (2 * C₀ * τ + 2 * C' / (n - 5) + C * (2 : ℝ)⁻¹ ^ n) := by
    intro τ hτ
    obtain ⟨C', hC', hD⟩ := hD K M hK hM τ hτ
    refine ⟨C', hC', fun ν hν n hn => ?_⟩
    have hD := hD Ω P ψ hψ ν hν
    have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
    set a : ℝ := ((n : ℝ) - 5) / 2 with ha
    have ha0 : 0 < a := by rw [ha]; linarith
    set bad : Set Ω := {ω | ¬ ∀ x ∈ ringCore, a ≤ {j : ℕ | 5 ≤ j ∧ j < n ∧
      ∃ k, x ∈ ringCell j k ∧ IsGoodCell γ χ b C₁ K M ν j k (ψ ω)}.ncard} with hbad
    have hle1 : ∀ ω E, MeasurableSet E → ringMass ν (ψ ω) E ≤ 1 := fun ω E hE => by
      obtain ⟨m, h1, -, hm⟩ := exists_ringMeasure hR hν (ψ ω)
      rw [hm E hE, ← h1]; exact measure_mono (subset_univ _)
    have hQm : ∀ j k, Measurable fun ω => ringMass ν (ψ ω) (ringCell j k ∩ unseparated (ψ ω) j) :=
      fun j k => (((hm ν hν _ (measurableSet_ringCell j k)).2 j).comp hψm).div
        ((hm ν hν univ .univ).1.comp hψm)
    have hgood : ∀ j k, MeasurableSet {ω | IsGoodCell γ χ b C₁ K M ν j k (ψ ω)} := fun j k =>
      hψm (hGm γ χ N b hχ C₁ K M ν hν j k).1
    have hpt : ∀ ω, ENNReal.ofReal a * ringMass ν (ψ ω) (unseparated (ψ ω) n) ≤
        (∑ j ∈ Finset.Ico 5 n, ∑' k, {ω | IsGoodCell γ χ b C₁ K M ν j k (ψ ω)}.indicator
          (fun ω => ringMass ν (ψ ω) (ringCell j k ∩ unseparated (ψ ω) j)) ω) +
        (toMeasurable P bad).indicator (fun _ => ENNReal.ofReal a) ω := by
      intro ω
      by_cases hω : ω ∈ bad
      · rw [indicator_of_mem (subset_toMeasurable P bad hω)]
        refine le_add_left ?_
        simpa using mul_le_mul_right (hle1 ω _ (measurableSet_unseparated _ n)) (ENNReal.ofReal a)
      · refine le_add_right ?_
        simp only [hbad, mem_ofPred_eq, not_not] at hω
        exact half_mul_ringMass_le hR hν (ψ ω) hω
    have hsum : ENNReal.ofReal a * ∫⁻ ω, ringMass ν (ψ ω) (unseparated (ψ ω) n) ∂P ≤
        ENNReal.ofReal ((n - 5) * (C₀ * τ) + C' + a * (C * (2 : ℝ)⁻¹ ^ n)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_right _ (measurable_const.indicator (measurableSet_toMeasurable _ _)),
        lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable,
        lintegral_finsetSum _ fun j _ => Measurable.tsum fun k => (hQm j k).indicator (hgood j k)]
      have h1 : ∀ j ∈ Finset.Ico 5 n, ∫⁻ ω, ∑' k,
          {ω | IsGoodCell γ χ b C₁ K M ν j k (ψ ω)}.indicator
            (fun ω => ringMass ν (ψ ω) (ringCell j k ∩ unseparated (ψ ω) j)) ω ∂P ≤
          ENNReal.ofReal (C₀ * τ) + ENNReal.ofReal C' * ∫⁻ ω, ringMass ν (ψ ω)
            (unseparated (ψ ω) j \ unseparated (ψ ω) (j + 1)) ∂P := fun j hj => by
        rw [lintegral_tsum fun k => ((hQm j k).indicator (hgood j k)).aemeasurable]
        simp only [lintegral_indicator (hgood _ _)]
        exact hD j (Finset.mem_Ico.1 hj).1
      have h2 : ∀ j, Measurable fun ω => ringMass ν (ψ ω)
          (unseparated (ψ ω) j \ unseparated (ψ ω) (j + 1)) := fun j => by
        have h3 : ∀ i, Measurable fun ω => ringMass ν (ψ ω) (unseparated (ψ ω) i) := fun i => by
          have h4 := (hm ν hν univ .univ).2 i
          simp only [univ_inter] at h4
          exact (h4.comp hψm).div ((hm ν hν univ .univ).1.comp hψm)
        convert (h3 j).sub (h3 (j + 1)) using 2 with ω
        obtain ⟨m, h1, -, hm⟩ := exists_ringMeasure hR hν (ψ ω)
        have hT := measurableSet_unseparated (ψ ω)
        have hfin : m (unseparated (ψ ω) (j + 1)) ≠ ∞ :=
          ((measure_mono (subset_univ _)).trans_lt (h1 ▸ ENNReal.one_lt_top)).ne
        simp only [Pi.sub_apply]
        rw [hm _ ((hT j).diff (hT _)), hm _ (hT j), hm _ (hT _),
          measure_sdiff (unseparated_anti _ (Nat.le_succ j)) (hT _).nullMeasurableSet hfin]
      have h3 : ∑ j ∈ Finset.Ico 5 n, ∫⁻ ω, ringMass ν (ψ ω)
          (unseparated (ψ ω) j \ unseparated (ψ ω) (j + 1)) ∂P ≤ 1 := by
        rw [← lintegral_finsetSum _ fun j _ => h2 j]
        refine (lintegral_mono fun ω => sum_ringMass_le_one hR hν (ψ ω) _).trans ?_
        simp
      have h4 : (0 : ℝ) ≤ n - 5 := by linarith
      rw [ENNReal.ofReal_add (by have := hτ.1; positivity) (by positivity),
        ENNReal.ofReal_add (by have := hτ.1; positivity) hC'.le, ENNReal.ofReal_mul ha0.le]
      refine add_le_add ((Finset.sum_le_sum h1).trans ?_) (by gcongr; exact hG ν hν n hn)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      refine add_le_add (le_of_eq ?_) ?_
      · rw [ENNReal.ofReal_mul h4, ← ENNReal.ofReal_natCast, Nat.cast_sub (by omega)]
        norm_num
      · calc _ ≤ ENNReal.ofReal C' * 1 := by gcongr
          _ = _ := mul_one _
    have ha1 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha0).ne'
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl ha1) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_div_of_pos ha0] at hsum
    refine hsum.trans (le_of_eq ?_)
    congr 1
    have h5 : (n : ℝ) - 5 ≠ 0 := by linarith
    rw [ha]
    field_simp
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set e : ℝ := (min ε 1).toReal with he
  have hmin : min ε 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have he0 : 0 < e := ENNReal.toReal_pos (lt_min hε one_pos).ne' hmin
  have heε : ENNReal.ofReal e ≤ ε := by rw [he, ENNReal.ofReal_toReal hmin]; exact min_le_left _ _
  set τ : ℝ := min 1 (e / (4 * C₀)) with hτdef
  have hτ : τ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  obtain ⟨C', hC', key⟩ := key τ hτ
  have hτe : 2 * C₀ * τ < e := by
    calc 2 * C₀ * τ ≤ 2 * C₀ * (e / (4 * C₀)) := by gcongr; exact min_le_right _ _
      _ = e / 2 := by field_simp; norm_num
      _ < e := by linarith
  have hlim : Tendsto (fun n : ℕ => 2 * C₀ * τ + 2 * C' / ((n : ℝ) - 5) + C * (2 : ℝ)⁻¹ ^ n) atTop
      (𝓝 (2 * C₀ * τ + 0 + C * 0)) := by
    refine (tendsto_const_nhds.add (Tendsto.div_atTop tendsto_const_nhds ?_)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [mul_zero, add_zero, add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hτe, eventually_ge_atTop 6] with n h1 h2
  exact iSup₂_le fun ν hν => (key ν hν n h2).trans ((ENNReal.ofReal_le_ofReal h1.le).trans heε)

end PlanarASD
