module

public import PlanarASD.Statements.Counting.OneSquare
public import PlanarASD.Statements.Counting.Several
public import PlanarASD.Statements.Crossings.Quasi
public import PlanarASD.Statements.Section3.Counts
public import PlanarASD.Proofs.Main.ContourDimension
import PlanarASD.Proofs.Section3.Measurable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Assembly of Proposition 3.2 (i), (ii), (iii) from Lemmas 7.2, 7.3 and the bound for the larger
counts: §7.1, proof of Proposition 3.2. -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PlanarASD

theorem HasArms.mono {f : Plane → ℝ} {r ρ a b a' b' : ℝ} {k : Fin 2 → ℤ} (h : HasArms f r ρ k a b)
    (ha : a' ≤ a) (hb : b ≤ b') : HasArms f r ρ k a' b' := by
  obtain ⟨⟨c, h1, h2, h3⟩, c', h1', h2', h3'⟩ := h
  exact ⟨⟨c, h1, h2, fun t => lt_of_le_of_lt ha (h3 t)⟩,
    c', h1', h2', fun t => lt_of_lt_of_le (h3' t) hb⟩

theorem armCount_mono (f : Plane → ℝ) (r ρ : ℝ) (S : Set Plane) {a b a' b' : ℝ} (ha : a' ≤ a)
    (hb : b ≤ b') : (armCount f r ρ S a b : ℝ≥0∞) ≤ armCount f r ρ S a' b' :=
  ENat.toENNReal_mono (encard_le_encard fun _ hk => ⟨hk.1, hk.2.mono ha hb⟩)

/-- **Assembly of Proposition 3.2 (i)**. -/
theorem CountOne.proof_of (h : OneSquare.Stmt) : CountOne.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα ρ hρ m
  obtain ⟨C, hC, h⟩ := h φ μ hφ hμ γ hγ α hα ρ hρ m
  refine ⟨C, hC, fun Ω _ P _ ψ hψ r hr hrρ k => le_trans ?_ (h Ω P ψ hψ r hr hrρ k)⟩
  have hr0 : 0 < r := by obtain ⟨n, rfl⟩ := hr; positivity
  have h3 : 0 < r ^ γ := by positivity
  refine lintegral_mono fun ω => lintegral_mono fun x =>
    indicator_le_indicator_of_subset (fun x hx => ?_) (fun _ => zero_le) x
  exact HasArms.mono hx (by linarith) (by linarith)

/-- **Assembly of Proposition 3.2 (ii)**. -/
theorem CountMoments.proof_of (h : CountStar.Stmt) : CountMoments.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα ρ hρ m hm
  obtain ⟨C, hC, h⟩ := h φ μ hφ hμ γ hγ α hα ρ hρ m hm
  refine ⟨C, hC, fun Ω _ P _ ψ hψ r hr hrρ z l h1 h2 =>
    le_trans ?_ (h Ω P ψ hψ r hr hrρ z l h1 h2)⟩
  have hr0 : 0 < r := by obtain ⟨n, rfl⟩ := hr; positivity
  have h3 : 0 < r ^ γ := by positivity
  refine lintegral_mono fun ω => lintegral_mono fun x => ?_
  exact pow_le_pow_left' (armCount_mono _ _ _ _ (by linarith) (by linarith)) m

/-- The number `M_r` of the proof of Proposition 3.2: the largest `n` such that `g ≥ n` on a set of
heights of measure at least `2 t`. -/
noncomputable def crowd (t : ℝ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ n : ℕ, if ENNReal.ofReal (2 * t) ≤ volume {h | (n : ℝ≥0∞) ≤ g h} then (n : ℝ≥0∞) else 0

theorem crowd_pow_le (t : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal (2 * t) * crowd t g ^ m ≤ ∫⁻ h, g h ^ m := by
  have hm0 : m ≠ 0 := by lia
  have h1 : crowd t g ^ m = ⨆ n : ℕ,
      (if ENNReal.ofReal (2 * t) ≤ volume {h | (n : ℝ≥0∞) ≤ g h} then (n : ℝ≥0∞) else 0) ^ m :=
    Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ m)
      (ENNReal.continuous_pow m).continuousAt (fun _ _ h => pow_le_pow_left' h m) (by simp [hm0])
  rw [h1, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  split_ifs with h
  · calc _ ≤ volume {h | (n : ℝ≥0∞) ≤ g h} * (n : ℝ≥0∞) ^ m := by gcongr
      _ ≤ (n : ℝ≥0∞) ^ m * volume {h | (n : ℝ≥0∞) ^ m ≤ g h ^ m} := by
          rw [mul_comm]
          exact mul_le_mul' le_rfl (measure_mono fun x (hx : (n : ℝ≥0∞) ≤ g x) =>
            pow_le_pow_left' hx m)
      _ ≤ _ := mul_meas_ge_le_lintegral (hg.pow_const m) _
  · simp [hm0]

theorem measurable_crowd {X : Type*} [MeasurableSpace X] (t : ℝ) {G : X × ℝ → ℝ≥0∞}
    (hG : Measurable G) : Measurable fun x => crowd t fun h => G (x, h) := by
  refine Measurable.iSup fun n => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const
    (measurable_measure_prodMk_left (measurableSet_le measurable_const hG))

theorem le_crowd {t h : ℝ} {g : ℝ → ℝ≥0∞} (N : ℕ∞)
    (hN : ∀ h', |h' - h| ≤ t → (N : ℝ≥0∞) ≤ g h') : (N : ℝ≥0∞) ≤ crowd t g := by
  have key : ∀ n : ℕ, (n : ℕ∞) ≤ N → (n : ℝ≥0∞) ≤ crowd t g := by
    intro n hn
    refine le_iSup_of_le n ?_
    rw [ite_eq_left]
    have h1 : Icc (h - t) (h + t) ⊆ {h' | (n : ℝ≥0∞) ≤ g h'} := fun h' hh' =>
      le_trans (by exact_mod_cast ENat.toENNReal_mono hn)
        (hN h' (abs_le.2 ⟨by linarith [hh'.1], by linarith [hh'.2]⟩))
    refine le_trans (le_of_eq ?_) (measure_mono h1)
    rw [Real.volume_Icc]
    congr 1
    ring
  induction N using ENat.recTopCoe with
  | top =>
    have : crowd t g = ⊤ := top_unique (ENNReal.iSup_natCast ▸ iSup_le fun n => key n le_top)
    rw [this]
    exact le_top
  | coe n => simpa using key n le_rfl

/-- The triangle inequality in `L^m` for a series. -/
theorem lintegral_tsum_pow_le {X ι : Type*} [MeasurableSpace X] [Countable ι] {ν : Measure X}
    {m : ℕ} (hm : 1 ≤ m) {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) {c : ι → ℝ≥0∞}
    (h : ∀ i, ∫⁻ x, f i x ^ m ∂ν ≤ c i ^ m) : ∫⁻ x, (∑' i, f i x) ^ m ∂ν ≤ (∑' i, c i) ^ m := by
  classical
  have hm0 : m ≠ 0 := by lia
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hroot : ∀ x : ℝ≥0∞, (x ^ m) ^ (1 / (m : ℝ)) = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (by positivity),
      ENNReal.rpow_one]
  have hfin : ∀ s : Finset ι, (∫⁻ x, (∑ i ∈ s, f i x) ^ m ∂ν) ^ (1 / (m : ℝ)) ≤ ∑ i ∈ s, c i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hm0, Nat.pos_of_ne_zero hm0]
    | insert i s hi ih =>
      have h1 := ENNReal.lintegral_Lp_add_le (μ := ν) (hf i).aemeasurable
        (Finset.measurable_fun_sum s fun i _ => hf i).aemeasurable hmR
      simp only [Pi.add_apply, ENNReal.rpow_natCast] at h1
      simp only [Finset.sum_insert hi]
      refine h1.trans (add_le_add ?_ ih)
      exact (ENNReal.rpow_le_rpow (h i) (by positivity)).trans (hroot _).le
  have hsup : ∀ x, (∑' i, f i x) ^ m = ⨆ s : Finset ι, (∑ i ∈ s, f i x) ^ m := fun x => by
    rw [ENNReal.tsum_eq_iSup_sum]
    exact Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ m)
      (ENNReal.continuous_pow m).continuousAt (fun _ _ h => pow_le_pow_left' h m) (by simp [hm0])
  simp only [hsup]
  have hmono : Monotone fun (s : Finset ι) x => (∑ i ∈ s, f i x) ^ m := fun s t hst x =>
    pow_le_pow_left' (Finset.sum_le_sum_of_subset hst) m
  rw [lintegral_iSup_directed (fun s =>
    ((Finset.measurable_fun_sum s fun i _ => hf i).pow_const m).aemeasurable) hmono.directed_le]
  refine iSup_le fun s => ?_
  have h1 := pow_le_pow_left' ((hfin s).trans (ENNReal.sum_le_tsum s)) m
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel (by positivity),
    ENNReal.rpow_one] at h1

/-- The indices of the mesh squares of side at least `|R| / L` that can meet `[-R,R]²`. -/
def boxIndices (L : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ) - 1) L

theorem mem_boxIndices {r R : ℝ} (hr : 0 < r) {L : ℕ} (hL : |R| ≤ r * L) {k : Fin 2 → ℤ}
    {x : Plane} (hx : x ∈ meshSquare r k) (hx' : x ∈ closedSquare 0 (2 * R)) :
    k ∈ boxIndices L := by
  rw [boxIndices, Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := mem_meshSquare.1 hx i
  have h3 := hx' i
  simp only [PiLp.zero_apply, sub_zero] at h3
  have h3 := abs_le.1 (h3.trans ((by linarith : 2 * R / 2 ≤ R).trans (le_abs_self R)))
  rw [Finset.mem_Icc]
  constructor
  · have h4 : r * (-(L : ℝ)) ≤ r * (k i + 1) := by linarith
    have h5 : (-(L : ℤ)) ≤ k i + 1 := by exact_mod_cast le_of_mul_le_mul_left h4 hr
    linarith
  · have h4 : r * (k i : ℝ) ≤ r * L := by linarith
    exact_mod_cast le_of_mul_le_mul_left h4 hr

/-- The larger count `N*_r(S,h)` is measurable, §7.1. -/
theorem measurable_armCount_margin (r ρ c : ℝ) (S : Set Plane) :
    Measurable fun a : C(Plane, ℝ) × ℝ => (armCount a.1 r ρ S (a.2 - c) (a.2 + c) : ℝ≥0∞) := by
  refine measurable_encard (A := fun k => {a : C(Plane, ℝ) × ℝ | meshSquare r k ⊆ S ∧
    HasArms a.1 r ρ k (a.2 - c) (a.2 + c)}) fun k => ?_
  exact (MeasurableSet.const _).inter ((isOpen_hasArms r ρ k).preimage
    (show Continuous fun a : C(Plane, ℝ) × ℝ => (a.1, a.2 - c, a.2 + c) by fun_prop)).measurableSet

/-- One term of the series for `A`, proof of Proposition 3.2, for one unit square and `a = D + ε`.
-/
noncomputable def crowdTerm (γ ρ a : ℝ) (n : ℕ) (K : Fin 2 → ℤ) (f : C(Plane, ℝ)) : ℝ≥0∞ :=
  if triSide n ≤ ρ / 9 then ENNReal.ofReal (triSide n ^ a) * crowd (triSide n ^ γ) fun h =>
    armCount f (triSide n) ρ (closedSquare (meshCentre (triSide 0) K) (triSide 0))
      (h - 3 * triSide n ^ γ) (h + 3 * triSide n ^ γ) else 0

theorem measurable_crowdTerm (γ ρ a : ℝ) (n : ℕ) (K : Fin 2 → ℤ) :
    Measurable fun f => crowdTerm γ ρ a n K f := by
  by_cases h : triSide n ≤ ρ / 9
  · simp only [crowdTerm, h, ite_true]
    exact (measurable_crowd _ (measurable_armCount_margin (triSide n) ρ (3 * triSide n ^ γ)
      (closedSquare (meshCentre (triSide 0) K) (triSide 0)))).const_mul _
  · simp only [crowdTerm, h, ite_false]
    exact measurable_const

/-- The moments of one term, proof of Proposition 3.2. -/
theorem lintegral_crowdTerm_pow_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : Ω → C(Plane, ℝ)} (hψ : Measurable ψ) {γ ρ D ε C : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hC : 0 < C)
    (K : Fin 2 → ℤ)
    (h : triSide n ≤ ρ / 9 → ∫⁻ ω, ∫⁻ h : ℝ, (armCount (ψ ω) (triSide n) ρ
      (closedSquare (meshCentre (triSide 0) K) (triSide 0)) (h - 3 * triSide n ^ γ)
        (h + 3 * triSide n ^ γ) : ℝ≥0∞) ^ m ∂volume ∂P ≤
      ENNReal.ofReal (C * triSide n ^ (-(m * D)))) :
    ∫⁻ ω, crowdTerm γ ρ (D + ε) n K (ψ ω) ^ m ∂P ≤
      ENNReal.ofReal ((C + 1) * ((3 : ℝ) ^ (-(ε - γ / m))) ^ n) ^ m := by
  have hr := triSide_pos n
  by_cases hs : triSide n ≤ ρ / 9
  swap
  · have : m ≠ 0 := by lia
    simp [crowdTerm, hs, this]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < triSide n ^ γ := by positivity
  have hG := measurable_armCount_margin (triSide n) ρ (3 * triSide n ^ γ)
    (closedSquare (meshCentre (triSide 0) K) (triSide 0))
  have hc := ((measurable_crowd (triSide n ^ γ) hG).comp hψ).pow_const m
  simp only [Function.comp_def] at hc
  simp only [crowdTerm, hs, ite_true, mul_pow]
  rw [lintegral_const_mul _ hc]
  have h1 := (lintegral_mono fun ω => crowd_pow_le (triSide n ^ γ)
    (hG.comp (measurable_prodMk_left (x := ψ ω))) hm).trans (h hs)
  simp only [Function.comp_def] at h1
  rw [lintegral_const_mul _ hc, mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by simp [ht]))
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos (by positivity)] at h1
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ((3 : ℝ) ^ (-(ε - γ / m))) ^ n = triSide n ^ (ε - γ / m) := by
    rw [triSide, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have e2 : (triSide n ^ (D + ε)) ^ m * (C * triSide n ^ (-(m * D)) / (2 * triSide n ^ γ)) =
      C / 2 * (triSide n ^ (ε - γ / m)) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      ← Real.rpow_mul hr.le,
      show (ε - γ / m) * m = (D + ε) * m + -(m * D) - γ by field_simp; ring,
      Real.rpow_sub hr, Real.rpow_add hr]
    field_simp
  rw [e1, e2, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : C + 1 ≤ (C + 1) ^ m := le_self_pow₀ (by linarith) (by lia)
  linarith

/-- A variable whose high integer moments are finite is finite and in all `L^q`. -/
theorem memLp_of_lintegral_pow {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → ℝ≥0∞} (hB : Measurable B) {a : ℝ}
    (h : ∀ m : ℕ, 1 ≤ m → a < m → ∫⁻ ω, B ω ^ m ∂P < ⊤) :
    (∀ᵐ ω ∂P, B ω ≠ ⊤) ∧ ∀ c q : ℝ,
      MemLp (fun ω => c + (B ω).toReal) (ENNReal.ofReal q) P := by
  constructor
  · obtain ⟨m, hm⟩ := exists_nat_gt (max 1 a)
    have hm1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
    have hm1' : 1 < m := by exact_mod_cast hm1
    filter_upwards [ae_lt_top (hB.pow_const m)
      (h m hm1'.le ((le_max_right _ _).trans_lt hm)).ne] with ω hω htop
    rw [htop, ENNReal.top_pow (by lia)] at hω
    exact lt_irrefl _ hω
  · intro c q
    obtain ⟨m, hm⟩ := exists_nat_gt (max (max 1 q) a)
    have hm1 : (1 : ℝ) < m := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hm
    have hm1' : 1 < m := by exact_mod_cast hm1
    have hmq : q ≤ m := (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hm).le
    have h3 : eLpNorm (fun ω => (B ω).toReal) (m : ℝ≥0∞) P < ⊤ := by
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_cast; lia)
        (ENNReal.natCast_ne_top m) hB.ennreal_toReal.aestronglyMeasurable]
      refine (lintegral_mono fun ω => ?_).trans_lt
        (h m hm1'.le ((le_max_right _ _).trans_lt hm))
      rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
      refine pow_le_pow_left' ?_ m
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    have h4 : MemLp (fun ω => (B ω).toReal) (m : ℝ≥0∞) P := h3
    have h2 : MemLp (fun ω => c + (B ω).toReal) (m : ℝ≥0∞) P := (memLp_const c).add h4
    refine h2.mono_exponent ?_
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hmq

theorem meshCentre_mem_self {r : ℝ} (hr : 0 ≤ r) (k : Fin 2 → ℤ) :
    meshCentre r k ∈ meshSquare r k := fun i => by
  rw [sub_self, abs_zero]
  positivity

/-- Proof of Proposition 3.2 (iii): the bound for the number of small squares that meet a long
level. Deterministic. -/
theorem encard_long_le (hL : LongContour.Stmt) (f : C(Plane, ℝ)) {γ ρ δ R a h : ℝ} (hρ : 4 * ρ ≤ δ)
    {n : ℕ} (hn : triSide n ≤ ρ / 9)
    (hfin : ∑' i : ℕ × boxIndices ⌈|R|⌉₊, crowdTerm γ ρ a i.1 i.2 f ≠ ⊤) :
    ({k : Fin 2 → ℤ | meshSquare (triSide n) k ⊆ closedSquare 0 (2 * R) ∧
      MeetsLongLevel f h (triSide n ^ γ) δ (meshSquare (triSide n) k)}.encard : ℝ≥0∞) ≤
    ENNReal.ofReal ((∑' i : ℕ × boxIndices ⌈|R|⌉₊, crowdTerm γ ρ a i.1 i.2 f).toReal *
      triSide n ^ (-a)) := by
  have hr0 := triSide_pos n
  have ht : 0 < triSide n ^ γ := by positivity
  set I := boxIndices ⌈|R|⌉₊ with hI
  let N : (Fin 2 → ℤ) → Set (Fin 2 → ℤ) := fun K => {k | meshSquare (triSide n) k ⊆
    closedSquare (meshCentre (triSide 0) K) (triSide 0) ∧
      MeetsLongLevel f h (triSide n ^ γ) δ (meshSquare (triSide n) k)}
  let c : (Fin 2 → ℤ) → ℝ≥0∞ := fun K => crowd (triSide n ^ γ) fun h =>
    armCount f (triSide n) ρ (closedSquare (meshCentre (triSide 0) K) (triSide 0))
      (h - 3 * triSide n ^ γ) (h + 3 * triSide n ^ γ)
  have hcov : {k : Fin 2 → ℤ | meshSquare (triSide n) k ⊆ closedSquare 0 (2 * R) ∧
      MeetsLongLevel f h (triSide n ^ γ) δ (meshSquare (triSide n) k)} ⊆ ⋃ K ∈ I, N K := by
    rintro k ⟨hk, hk'⟩
    have h1 := meshSquare_subset (Nat.zero_le n) k
    have hc := meshCentre_mem_self hr0.le k
    refine mem_iUnion₂.2 ⟨_, ?_, h1, hk'⟩
    refine mem_boxIndices (r := triSide 0) (triSide_pos 0) ?_ (h1 hc) (hk hc)
    have h0 : triSide 0 = 1 := by simp [triSide]
    rw [h0, one_mul]
    exact Nat.le_ceil _
  have hN : ∀ K, ((N K).encard : ℝ≥0∞) ≤ c K := by
    refine fun K => le_crowd (h := h) _ fun h' hh' => ENat.toENNReal_mono (encard_le_encard ?_)
    rintro k ⟨hk, E, hE, hkE, hdiam, hEh⟩
    exact ⟨hk, hL f _ ρ _ h k E hr0 hn ht hE
      ((ENNReal.ofReal_le_ofReal hρ).trans hdiam) hEh hkE h' hh'⟩
  have hp : 0 < triSide n ^ a := by positivity
  have hsum : ENNReal.ofReal (triSide n ^ a) * ∑ K ∈ I, c K ≤
      ∑' i : ℕ × I, crowdTerm γ ρ a i.1 i.2 f := by
    rw [Finset.mul_sum, ENNReal.tsum_prod', ← Finset.sum_coe_sort I]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun K _ => by simp only [crowdTerm, hn, ite_true, c]
  calc _ ≤ ∑ K ∈ I, ((N K).encard : ℝ≥0∞) := by
        refine (ENat.toENNReal_mono ((encard_le_encard hcov).trans
          (I.set_encard_biUnion_le N))).trans (le_of_eq ?_)
        exact map_sum ENat.toENNRealRingHom _ _
    _ ≤ ∑ K ∈ I, c K := Finset.sum_le_sum fun K _ => hN K
    _ ≤ _ := by
        rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv,
          ENNReal.ofReal_div_of_pos hp, ENNReal.le_div_iff_mul_le
          (Or.inl (by simp [hp])) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
          ENNReal.ofReal_toReal hfin]
        exact hsum

/-- Proof of Proposition 3.2 (iii): the bound for the number of squares at the finitely many large
scales. -/
theorem encard_box_le {n : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hn : ρ / 9 < triSide n)
    (p : (Fin 2 → ℤ) → Prop) :
    ({k : Fin 2 → ℤ | meshSquare (triSide n) k ⊆ closedSquare 0 (2 * R) ∧ p k}.encard : ℝ≥0∞) ≤
      ENNReal.ofReal (boxIndices ⌈9 * |R| / ρ⌉₊).card := by
  have hr0 := triSide_pos n
  have hcov : {k : Fin 2 → ℤ | meshSquare (triSide n) k ⊆ closedSquare 0 (2 * R) ∧ p k} ⊆
      (boxIndices ⌈9 * |R| / ρ⌉₊ : Set (Fin 2 → ℤ)) := by
    rintro k ⟨hk, -⟩
    have hc := meshCentre_mem_self hr0.le k
    refine mem_boxIndices hr0 ?_ hc (hk hc)
    have h1 := Nat.le_ceil (9 * |R| / ρ)
    rw [div_le_iff₀ hρ] at h1
    have h2 := mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg (α := ℝ) ⌈9 * |R| / ρ⌉₊)
    linarith
  refine (ENat.toENNReal_mono (encard_le_encard hcov)).trans (le_of_eq ?_)
  rw [encard_coe_eq_coe_finsetCard, ENNReal.ofReal_natCast]
  rfl

/-- **Assembly of Proposition 3.2 (iii)**. The unit squares are treated one by one, so
that the powers of their sum are not needed. -/
theorem CountUniform.proof_of (hS : CountStar.Stmt) (hL : LongContour.Stmt)
    (hD : DimensionGtOne.Stmt) : CountUniform.Stmt := by
  intro φ μ _ hφ hμ γ hγ α hα ε δ R hε hδ Ω _ P _ ψ hψ
  have hDpos : 1 < 2 - γ - α := by linarith [hD φ μ hφ hμ γ hγ α hα]
  have hm : Measurable ψ := by obtain ⟨W, -, h⟩ := hψ; exact h.measurable
  set ρ := min δ 4 / 4 with hρdef
  have hρ0 : 0 < ρ := div_pos (lt_min hδ (by norm_num)) (by norm_num)
  have hρ1 : ρ ≤ 1 := by linarith [min_le_right δ 4]
  have hρδ : 4 * ρ ≤ δ := by linarith [min_le_left δ 4]
  let B : Ω → ℝ≥0∞ := fun ω => ∑' i : ℕ × boxIndices ⌈|R|⌉₊,
    crowdTerm γ ρ (2 - γ - α + ε) i.1 i.2 (ψ ω)
  have hF : ∀ i : ℕ × boxIndices ⌈|R|⌉₊,
      Measurable fun ω => crowdTerm γ ρ (2 - γ - α + ε) i.1 i.2 (ψ ω) :=
    fun i => (measurable_crowdTerm _ _ _ _ _).comp hm
  have hB : Measurable B := Measurable.tsum hF
  have hmom : ∀ m : ℕ, 1 ≤ m → γ / ε < m → ∫⁻ ω, B ω ^ m ∂P < ⊤ := by
    intro m hm1 hmε
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    obtain ⟨C, hC, hS⟩ := hS φ μ hφ hμ γ hγ α hα ρ ⟨hρ0, hρ1⟩ m hm1
    have hθ1 : (3 : ℝ) ^ (-(ε - γ / m)) < 1 := by
      refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
      have : γ / m < ε := by
        rw [div_lt_iff₀ (by linarith)]
        rw [div_lt_iff₀ hε] at hmε
        linarith
      linarith
    have h0 : triSide 0 = 1 := by simp [triSide]
    have hbound : ∀ i : ℕ × boxIndices ⌈|R|⌉₊,
        ∫⁻ ω, crowdTerm γ ρ (2 - γ - α + ε) i.1 i.2 (ψ ω) ^ m ∂P ≤
          ENNReal.ofReal ((C + 1) * ((3 : ℝ) ^ (-(ε - γ / m))) ^ i.1) ^ m := by
      rintro ⟨n, K⟩
      refine lintegral_crowdTerm_pow_le hm hm1 hC K fun h => ?_
      have := hS Ω P ψ hψ (triSide n) (isTriadic_neg n) h
        (meshCentre (triSide 0) K) (triSide 0) (by rw [h0]; linarith) h0.le
      rwa [h0, Real.one_rpow, mul_one, ← h0] at this
    refine (lintegral_tsum_pow_le hm1 hF hbound).trans_lt (ENNReal.pow_lt_top ?_)
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_const]
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (by simp) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hθ1).mul_left _)]
    exact ENNReal.ofReal_lt_top
  obtain ⟨hfin, hLp⟩ := memLp_of_lintegral_pow hB hmom
  refine ⟨fun ω => (boxIndices ⌈9 * |R| / ρ⌉₊).card + (B ω).toReal,
    measurable_const.add hB.ennreal_toReal, fun q _ => hLp _ q, ?_⟩
  filter_upwards [hfin] with ω hω r hr hr1 h
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = triSide n := by
    obtain ⟨z, rfl⟩ := hr
    have hz : z ≤ 0 := by
      by_contra! hz
      exact absurd hr1 (not_le.2 (one_lt_zpow₀ (by norm_num) hz))
    exact ⟨z.natAbs, by rw [triSide]; congr 1; lia⟩
  have hr0 := triSide_pos n
  rw [show -(2 - γ - α) - ε = -(2 - γ - α + ε) by ring]
  have h1 : 1 ≤ triSide n ^ (-(2 - γ - α + ε)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
  have hB0 : 0 ≤ (B ω).toReal := ENNReal.toReal_nonneg
  by_cases hs : triSide n ≤ ρ / 9
  · refine (encard_long_le hL (ψ ω) hρδ hs hω).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  · refine (encard_box_le hρ0 (not_le.1 hs) _).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (le_add_of_nonneg_right hB0).trans (le_mul_of_one_le_right (by positivity) h1)

end PlanarASD
