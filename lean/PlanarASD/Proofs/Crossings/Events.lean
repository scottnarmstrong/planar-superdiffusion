module

public import PlanarASD.Statements.Crossings.Access
public import PlanarASD.Statements.Crossings.Compare
public import PlanarASD.Statements.Background.Topology.Separation
public import PlanarASD.Statements.Background.Gauss.Field
public import PlanarASD.Proofs.Section3.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The crossing events, §6.1 and §6.4: they are open, monotone and depend on the
increments in the annulus; the scaling of their probabilities; and the hypothesis of the comparison
in the layers. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarASD

theorem dependsOnInc_mem {z : Plane} {K : Set Plane} {E : Set C(Plane, ℝ)}
    (h : ∀ f g : C(Plane, ℝ), (∀ x ∈ K, f x - f z = g x - g z) → f ∈ E → g ∈ E) :
    DependsOnInc z K (· ∈ E) := fun f g hfg =>
  propext ⟨h f g hfg, h g f fun x hx => (hfg x hx).symm⟩

private theorem crosses_iff {f : Plane → ℝ} {z : Plane} {r R h : ℝ} {σ : ℤˣ} {U : Set Plane}
    (hU : ∀ x, x ∈ U ↔ h < ((σ : ℤ) : ℝ) * (f (z + x) - f z)) :
    CrossesAnnulus U r R ↔ ∃ x y, ‖x - z‖ = r ∧ ‖y - z‖ = R ∧
      JoinedIn (annulus z r R ∩ signAbove z σ f h) x y := by
  constructor
  · rintro ⟨c, h0, h1, hc⟩
    refine ⟨z + c 0, z + c 1, by simpa using h0, by simpa using h1,
      ⟨⟨⟨fun t => z + c t, by fun_prop⟩, rfl, rfl⟩, fun t => ?_⟩⟩
    obtain ⟨h2, h3, h4⟩ := hc t
    exact ⟨⟨by simpa using h2, by simpa using h3⟩, (hU _).1 h4⟩
  · rintro ⟨x, y, hx, hy, p, hp⟩
    refine ⟨⟨fun t => p t - z, by fun_prop⟩, by simpa using hx, by simpa using hy, fun t => ?_⟩
    obtain ⟨⟨h2, h3⟩, h4⟩ := hp t
    exact ⟨h2, h3, (hU _).2 (by simpa [signAbove] using h4)⟩

/-- The crossing event, sign by sign. -/
theorem mem_crossingAt_iff {f : C(Plane, ℝ)} {z : Plane} {r R h : ℝ} :
    f ∈ crossingAt z r R h ↔ ∀ σ : ℤˣ, ∃ x y, ‖x - z‖ = r ∧ ‖y - z‖ = R ∧
      JoinedIn (annulus z r R ∩ signAbove z σ f h) x y := by
  have h1 := crosses_iff (f := f) (z := z) (r := r) (R := R) (h := h) (σ := 1)
    (U := {x | h < f (z + x) - f z}) fun x => by simp
  have h2 := crosses_iff (f := f) (z := z) (r := r) (R := R) (h := h) (σ := -1)
    (U := {x | f (z + x) - f z < -h}) fun x => by
      simp only [mem_ofPred_eq, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨h3, h4⟩ σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact h1.1 h3
    · exact h2.1 h4
  · exact fun h3 => ⟨h1.2 (h3 1), h2.2 (h3 (-1))⟩

/-- **Step `u.crossmono`**, §6.1. -/
theorem CrossingEvents.proof_of (hC : CrossingPart.Stmt) : CrossingEvents.Stmt := by
  intro z r R h hr hrR
  refine ⟨fun f => mem_crossingAt_iff, (isOpen_crossingAt z r R h).measurableSet,
    dependsOnInc_mem fun f g hfg hf => ?_, fun r' R' h' h1 h2 h3 h4 f hf => ?_⟩
  · rw [mem_crossingAt_iff] at hf ⊢
    refine fun σ => ?_
    obtain ⟨x, y, hx, hy, hxy⟩ := hf σ
    refine ⟨x, y, hx, hy, hxy.mono fun w hw => ⟨hw.1, ?_⟩⟩
    have := hw.2
    simp only [signAbove, mem_ofPred_eq] at this ⊢
    rwa [← hfg w hw.1]
  · rw [mem_crossingAt_iff] at hf ⊢
    refine fun σ => ?_
    obtain ⟨x, y, hx, hy, hxy⟩ := hf σ
    obtain ⟨x', y', hx', hy', -, hxy', -⟩ := hC _ z x y r' R' h2
      (by rw [dist_eq_norm, hx]; exact h1) (by rw [dist_eq_norm, hy]; exact h3) hxy
    refine ⟨x', y', by rwa [← dist_eq_norm], by rwa [← dist_eq_norm], hxy'.mono fun w hw =>
      ⟨by simpa [annulus, dist_eq_norm] using hw.2, h4.trans_lt hw.1.2⟩⟩

private theorem stream_measurable {φ : Plane → ℝ} {μ : Measure ℝ} {γ : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {ψ : Ω → C(Plane, ℝ)} (h : IsStream φ μ γ P ψ) :
    Measurable ψ := by
  obtain ⟨W, -, h⟩ := h
  exact h.measurable

private theorem crosses_smul {U V : Set Plane} {r R : ℝ} (hr : 0 < r)
    (h : ∀ x, x ∈ U ↔ r • x ∈ V) : CrossesAnnulus U 1 R ↔ CrossesAnnulus V r (R * r) := by
  have hn : ∀ x : Plane, ‖r • x‖ = r * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  constructor
  · rintro ⟨c, h0, h1, hc⟩
    refine ⟨⟨fun t => r • c t, by fun_prop⟩, ?_, ?_, fun t => ?_⟩
    · simp [hn, h0]
    · simp [hn, h1, mul_comm]
    · obtain ⟨h2, h3, h4⟩ := hc t
      simp only [ContinuousMap.coe_mk, hn]
      exact ⟨by nlinarith, by nlinarith, (h _).1 h4⟩
  · rintro ⟨c, h0, h1, hc⟩
    have hn' : ∀ x : Plane, ‖r⁻¹ • x‖ = ‖x‖ / r := fun x => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div]
    refine ⟨⟨fun t => r⁻¹ • c t, by fun_prop⟩, ?_, ?_, fun t => ?_⟩
    · simp [hn', h0, hr.ne']
    · simp [hn', h1, hr.ne']
    · obtain ⟨h2, h3, h4⟩ := hc t
      simp only [ContinuousMap.coe_mk, hn']
      exact ⟨(one_le_div hr).2 h2, (div_le_iff₀ hr).2 h3, (h _).2 (by rwa [smul_inv_smul₀ hr.ne'])⟩

theorem rebase_mem_crossingAt {γ r R h : ℝ} (hr : 0 < r) (z : Plane) (f : C(Plane, ℝ)) :
    rebase γ z r f ∈ crossingAt 0 1 R h ↔ f ∈ crossingAt z r (R * r) (r ^ γ * h) := by
  have hrγ : 0 < r ^ γ := Real.rpow_pos_of_pos hr γ
  have key : ∀ x, rebase γ z r f (0 + x) - rebase γ z r f 0 = (f (z + r • x) - f z) / r ^ γ := by
    intro x
    simp [rebase, Real.rpow_neg hr.le, inv_mul_eq_div]
  refine and_congr (crosses_smul hr fun x => ?_) (crosses_smul hr fun x => ?_)
  · simp only [mem_ofPred_eq, key, lt_div_iff₀ hrγ, mul_comm h]
  · simp only [mem_ofPred_eq, key, div_lt_iff₀ hrγ, neg_mul, mul_comm h]

/-- **Step `u.crossmono`**, (6.1), §6.1. -/
theorem CrossScaling.proof_of (hI : StreamInvariance.Stmt) : CrossScaling.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ z r n h hr hn
  obtain ⟨m, rfl⟩ := hr
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  have h1 := (hI φ μ hφ hμ γ hγ Ω P ψ hψ).1 z m
  have hm : Measurable fun ω => rebase γ z ((3 : ℝ) ^ m) (ψ ω) := by
    have : Continuous fun f : C(Plane, ℝ) => rebase γ z ((3 : ℝ) ^ m) f := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun q : C(Plane, ℝ) × Plane =>
        ((3 : ℝ) ^ m) ^ (-γ) * (q.1 (z + (3 : ℝ) ^ m • q.2) - q.1 z)
      fun_prop
    exact this.measurable.comp (stream_measurable hψ)
  have hS := (isOpen_crossingAt 0 1 (3 ^ n) h).measurableSet
  have h2 := congrArg (fun ν => ν (crossingAt 0 1 (3 ^ n) h)) h1
  simp only [Measure.map_apply hm hS, Measure.map_apply (stream_measurable hψ) hS] at h2
  rw [crossProb, ite_eq_right (by lia), measureReal_def, measureReal_def]
  congr 1
  refine Eq.trans (congrArg P ?_) h2
  ext ω
  exact (rebase_mem_crossingAt h3 z (ψ ω)).symm

/-- **Step `u.densityratio`**, §6.4, for crossing events. -/
theorem CrossLayered.proof_of (hE : CrossingEvents.Stmt) (hS : CrossScaling.Stmt) :
    CrossLayered.Stmt := by
  intro φ μ _ hφ hμ γ hγ Ω _ P _ ψ hψ z r n p q h A hr hn hpq hrat
  have hr0 : 0 < r := by obtain ⟨m, rfl⟩ := hr; positivity
  have h3 : ∀ i : ℕ, (1 : ℝ) ≤ 3 ^ i := fun i => one_le_pow₀ (by norm_num)
  have hrn : r ≤ 3 ^ n * r := le_mul_of_one_le_left hr0.le (h3 n)
  obtain ⟨-, hEm, hEd, hEs⟩ := hE z r (3 ^ n * r) (r ^ γ * h) hr0 hrn
  have hK0 : annulus z r (3 ^ n * r) ⊆ annulusLayers z r n p q 0 := fun x hx => by
    exact ⟨by simpa using hx.1, by simpa using hx.2,
      by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
  refine ⟨fun i j hij x hx => ?_, ⟨n, ?_⟩, hEm, hEd.mono hK0, fun i hi => ?_⟩
  · refine ⟨le_trans ?_ hx.1, le_trans ?_ hx.2.1, lt_of_le_of_lt ?_ hx.2.2⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by gcongr)) hr0.le
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by gcongr))
        (norm_nonneg _)
    · gcongr
  · refine eq_empty_of_forall_notMem fun x hx => absurd hx.2.2 (not_lt.2 ?_)
    exact Nat.le_mul_of_pos_left n (by lia)
  have hin : (p + q) * i < n := by
    obtain ⟨x, hx⟩ := hi
    exact hx.2.2
  have hbound := hrat i hin
  rw [← hS φ μ hφ hμ γ hγ Ω P ψ hψ z r n h hr hn] at hbound
  have hreal : ∀ E' : Set C(Plane, ℝ), P.real {ω | ψ ω ∈ E'} ≤ Real.exp (A * (1 + i)) *
      P.real {ω | ψ ω ∈ crossingAt z r (3 ^ n * r) (r ^ γ * h)} →
      P {ω | ψ ω ∈ E'} ≤ ENNReal.ofReal (Real.exp (A * (1 + i))) *
        P {ω | ψ ω ∈ crossingAt z r (3 ^ n * r) (r ^ γ * h)} := by
    intro E' hE'
    rw [← ofReal_measureReal (s := {ω | ψ ω ∈ E'}), ← ofReal_measureReal
      (s := {ω | ψ ω ∈ crossingAt z r (3 ^ n * r) (r ^ γ * h)}),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hE'
  rcases Nat.eq_zero_or_pos (n - (p + q) * (i + 1)) with h0 | hpos
  · rw [h0, crossProb, ite_eq_left rfl] at hbound
    exact ⟨univ, .univ, fun f g _ => rfl, subset_univ _,
      hreal _ (measureReal_le_one.trans hbound)⟩
  set n' := n - (p + q) * (i + 1) with hn'
  have hnn : p * (i + 1) + n' + q * (i + 1) = n := by
    have : (p + q) * (i + 1) = p * (i + 1) + q * (i + 1) := add_mul _ _ _
    lia
  set r' := (3 : ℝ) ^ (p * (i + 1)) * r with hr'
  have hr'0 : 0 < r' := by positivity
  have hr't : IsTriadic r' := by
    obtain ⟨m, rfl⟩ := hr
    exact ⟨(p * (i + 1) : ℕ) + m, by rw [hr', zpow_add₀ (by norm_num), zpow_natCast]⟩
  have hheight : r' ^ γ * ((3 : ℝ) ^ (-(γ * (p * (i + 1)))) * h) = r ^ γ * h := by
    rw [hr', Real.mul_rpow (by positivity) hr0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    rw [show (3 : ℝ) ^ (((p * (i + 1) : ℕ) : ℝ) * γ) * r ^ γ *
      ((3 : ℝ) ^ (-(γ * (p * (i + 1)))) * h) = ((3 : ℝ) ^ (((p * (i + 1) : ℕ) : ℝ) * γ) *
        (3 : ℝ) ^ (-(γ * (p * (i + 1))))) * (r ^ γ * h) by ring, ← Real.rpow_add (by norm_num)]
    push_cast
    rw [show (p : ℝ) * (i + 1) * γ + -(γ * (p * (i + 1))) = 0 by ring, Real.rpow_zero, one_mul]
  rw [← hS φ μ hφ hμ γ hγ Ω P ψ hψ z r' n' _ hr't hpos, hheight] at hbound
  have hr1 : r' ≤ 3 ^ n' * r' := le_mul_of_one_le_left hr'0.le (h3 n')
  have hout : 3 ^ (q * (i + 1)) * (3 ^ n' * r') = 3 ^ n * r := by
    rw [hr', ← hnn, pow_add, pow_add]
    ring
  obtain ⟨-, hEm', hEd', -⟩ := hE z r' (3 ^ n' * r') (r ^ γ * h) hr'0 hr1
  refine ⟨_, hEm', hEd'.mono fun x hx => ⟨hx.1, ?_, by lia⟩, hEs _ _ _ ?_ hr1 ?_ le_rfl,
    hreal _ hbound⟩
  · rw [← hout]
    exact mul_le_mul_of_nonneg_left hx.2 (by positivity)
  · exact le_mul_of_one_le_left hr0.le (h3 _)
  · rw [← hout]
    exact le_mul_of_one_le_left (by positivity) (h3 _)

end PlanarASD
