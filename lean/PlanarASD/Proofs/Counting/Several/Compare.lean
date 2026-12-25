module

public import PlanarASD.Statements.Field.Products
public import PlanarASD.Defs.Counting
public import PlanarASD.Defs.Layers

/-! `FieldComparison` in the form in which it is used in the proof of (7.10), proof of Lemma 7.4:
one region for each element of a finite type, and one further condition which depends on the
increments of one region only. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarASD.Several

/-- The roughness is a Borel function of the stream. -/
theorem measurable_roughness (γ r : ℝ) (k : Fin 2 → ℤ) :
    Measurable fun f : C(Plane, ℝ) => roughness γ f r k := by
  set B := Metric.closedBall (meshCentre r k) (2 * r)
  have e : (fun f : C(Plane, ℝ) => Metric.ediam (f '' B)) =
      fun f => ⨆ x ∈ B, ⨆ y ∈ B, edist (f x) (f y) := by
    funext f
    simp only [Metric.ediam, iSup_image]
  have lsc : LowerSemicontinuous fun f : C(Plane, ℝ) => Metric.ediam (f '' B) := by
    rw [e]
    refine lowerSemicontinuous_biSup fun x _ => lowerSemicontinuous_biSup fun y _ => ?_
    exact ((continuous_eval_const x).edist (continuous_eval_const y)).lowerSemicontinuous
  exact (lsc.measurable.ennreal_toReal.const_mul _).const_add _

/-- The roughness depends on the increments in the disk. -/
theorem dependsOnInc_roughness (γ r : ℝ) (k : Fin 2 → ℤ) :
    DependsOnInc (meshCentre r k) (Metric.closedBall (meshCentre r k) (2 * r))
      fun f : C(Plane, ℝ) => roughness γ f r k := by
  intro f g h
  set z := meshCentre r k
  set B := Metric.closedBall z (2 * r)
  have e : g '' B = (fun y => y + (g z - f z)) '' (f '' B) := by
    rw [image_image]
    refine image_congr fun x hx => ?_
    have := h x hx
    linarith
  have : osc g B = osc f B := by
    unfold osc
    rw [e]
    exact (isometry_add_right _).diam_image _
  change 1 + r ^ (-γ) * osc f B = 1 + r ^ (-γ) * osc g B
  rw [this]

/-- The product measure of a box in which one coordinate carries a further condition. -/
private theorem pi_box {N : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ψ : Ω → C(Plane, ℝ)) (E : Fin N → Set C(Plane, ℝ)) (s : Fin N)
    (hs : E s = univ) (T : Set C(Plane, ℝ)) :
    (Measure.pi fun _ : Fin N => P) {ω | (∀ i, ψ (ω i) ∈ E i) ∧ ψ (ω s) ∈ T} =
      (∏ i, P (ψ ⁻¹' E i)) * P (ψ ⁻¹' T) := by
  classical
  have e : {ω : Fin N → Ω | (∀ i, ψ (ω i) ∈ E i) ∧ ψ (ω s) ∈ T} =
      univ.pi (Function.update (fun i => ψ ⁻¹' E i) s (ψ ⁻¹' T)) := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ_pi]
    constructor
    · rintro ⟨h1, h2⟩ i
      rcases eq_or_ne i s with rfl | hi
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hi]
        exact h1 i
    · intro h
      refine ⟨fun i => ?_, by simpa using h s⟩
      rcases eq_or_ne i s with rfl | hi
      · rw [hs]
        trivial
      · simpa [Function.update_of_ne hi] using h i
  have hs1 : P (ψ ⁻¹' E s) = 1 := by rw [hs, preimage_univ, measure_univ]
  have f : (fun i => P (Function.update (fun i => ψ ⁻¹' E i) s (ψ ⁻¹' T) i)) =
      Function.update (fun i => P (ψ ⁻¹' E i)) s (P (ψ ⁻¹' T)) := by
    funext i
    exact Function.apply_update (fun _ => P) (fun i => ψ ⁻¹' E i) s (ψ ⁻¹' T) i
  rw [e, Measure.pi_pi, f, Finset.prod_update_of_mem (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ (fun i => P (ψ ⁻¹' E i)) (Finset.mem_univ s), hs1,
    one_mul, mul_comm, Finset.sdiff_singleton_eq_erase]

/-- The conclusion of `FieldComparison` for `n` regions with the constants `c`, `C`. -/
@[expose] def Comparable (n : ℕ) (C₀ ξ c C : ℝ) : Prop :=
  ∀ (φ : Plane → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] (γ : ℝ) (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ψ : Ω → C(Plane, ℝ)), IsStream φ μ γ P ψ →
    ∀ (z : Fin n → Plane) (K : Fin n → ℕ → Set Plane) (g A : ℝ), (∀ a, Antitone (K a)) →
    (∀ a, ∃ i, K a i = ∅) → 0 ≤ g → 1 ≤ A → A * (3 : ℝ) ^ (-(ξ * g)) ≤ c →
    (∀ a a', a ≠ a' → ∀ i j : ℕ, HSLe (incSpace μ γ φ (z a) (K a i))
      (incSpace μ γ φ (z a') (K a' j)) (C₀ * (3 : ℝ) ^ (-(ξ * (g + i + j))))) →
    ∀ E : Fin n → Set C(Plane, ℝ), (∀ a, MeasurableSet (E a)) →
    (∀ a, DependsOnInc (z a) (K a 0) (· ∈ E a)) → (∀ a, P {ω | ψ ω ∈ E a} ≠ 0) →
    (∀ a (i : ℕ), (K a i).Nonempty → ∃ E' : Set C(Plane, ℝ), MeasurableSet E' ∧
      DependsOnInc (z a) (K a (i + 1)) (· ∈ E') ∧ E a ⊆ E' ∧
      P {ω | ψ ω ∈ E'} ≤ ENNReal.ofReal (Real.exp (A * (1 + i))) * P {ω | ψ ω ∈ E a}) →
    ∀ T : Set (Fin n → C(Plane, ℝ)), MeasurableSet T →
    (∀ f f' : Fin n → C(Plane, ℝ),
      (∀ a, ∀ x ∈ K a 0, f a x - f a (z a) = f' a x - f' a (z a)) → (f ∈ T ↔ f' ∈ T)) →
    let D := ∏ a, P {ω | ψ ω ∈ E a}
    let p := P {ω | (∀ a, ψ ω ∈ E a) ∧ (fun _ => ψ ω) ∈ T}
    let q := (Measure.pi fun _ : Fin n => P)
      {ω | (∀ a, ψ (ω a) ∈ E a) ∧ (fun a => ψ (ω a)) ∈ T}
    q ^ 2 ≤ ENNReal.ofReal C * p * D ∧ p ^ 2 ≤ ENNReal.ofReal C * q * D

variable {ι : Type} [Fintype ι] {C₀ ξ c Cf γ A g : ℝ} {φ : Plane → ℝ} {μ : Measure ℝ}
  [IsFiniteMeasure μ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ψ : Ω → C(Plane, ℝ)}

/-- The bound that one of the regions, `i₀`, gives for a further condition `T` which depends on
its increments only, when its event is certain. -/
theorem compare_bound (hcomp : Comparable (Fintype.card ι) C₀ ξ c Cf) (hCf : 0 ≤ Cf)
    (hψ : IsStream φ μ γ P ψ) (hg : 0 ≤ g) (hA : 1 ≤ A) (hgc : A * (3 : ℝ) ^ (-(ξ * g)) ≤ c)
    (z : ι → Plane) (K : ι → ℕ → Set Plane) (E : ι → Set C(Plane, ℝ))
    (lay : ∀ i, IsLayered P ψ (z i) (K i) A (E i))
    (pairs : ∀ x y : ι, x ≠ y → ∀ i j : ℕ, HSLe (incSpace μ γ φ (z x) (K x i))
      (incSpace μ γ φ (z y) (K y j)) (C₀ * (3 : ℝ) ^ (-(ξ * (g + i + j)))))
    (ne : ∀ i, P {ω | ψ ω ∈ E i} ≠ 0) (i₀ : ι) (h0 : E i₀ = univ) (T : Set C(Plane, ℝ))
    (Tm : MeasurableSet T) (Td : DependsOnInc (z i₀) (K i₀ 0) (· ∈ T)) :
    (P {ω | (∀ i, ψ ω ∈ E i) ∧ ψ ω ∈ T}).toReal ≤
      √Cf * √(P (ψ ⁻¹' T)).toReal * (∏ i, P {ω | ψ ω ∈ E i}).toReal := by
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with he
  set s : Fin (Fintype.card ι) := e.symm i₀ with hs
  have es : e s = i₀ := e.apply_symm_apply i₀
  have comp := (hcomp φ μ γ Ω P ψ hψ (fun i => z (e i)) (fun i => K (e i)) g A
    (fun i => (lay (e i)).antitone) (fun i => (lay (e i)).eventually_empty) hg hA hgc
    (fun i i' hii => pairs _ _ (e.injective.ne hii)) (fun i => E (e i))
    (fun i => (lay (e i)).measurableSet) (fun i => (lay (e i)).depends) (fun i => ne (e i))
    (fun i => (lay (e i)).ratio) {f | f s ∈ T} (measurable_pi_apply s Tm)
    (fun f f' hff => by
      have h1 := hff s
      rw [es] at h1
      exact iff_of_eq (Td (f s) (f' s) h1))).2
  simp only [mem_ofPred_eq] at comp
  have pset : {ω | (∀ i, ψ ω ∈ E (e i)) ∧ ψ ω ∈ T} = {ω | (∀ i, ψ ω ∈ E i) ∧ ψ ω ∈ T} := by
    ext ω
    exact and_congr_left' (e.forall_congr_right (q := fun i => ψ ω ∈ E i))
  have Es : E (e s) = univ := by rw [es, h0]
  have pr : ∏ i, P {ω | ψ ω ∈ E (e i)} = ∏ i, P {ω | ψ ω ∈ E i} :=
    e.prod_comp fun i => P {ω | ψ ω ∈ E i}
  rw [pset, pi_box P ψ (fun i => E (e i)) s Es T] at comp
  have pr' : ∏ i, P (ψ ⁻¹' E (e i)) = ∏ i, P {ω | ψ ω ∈ E i} := pr
  rw [pr', pr] at comp
  set p := P {ω | (∀ i, ψ ω ∈ E i) ∧ ψ ω ∈ T} with hp
  set Q := P (ψ ⁻¹' T) with hQ
  set D := ∏ i, P {ω | ψ ω ∈ E i} with hD
  have Dt : D ≠ ∞ := ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _
  have Qt : Q ≠ ∞ := measure_ne_top _ _
  have comp' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.mul_ne_top Dt Qt)) Dt) comp
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCf] at comp'
  have h1 : p.toReal ^ 2 ≤ (√Cf * √Q.toReal * D.toReal) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hCf, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact comp'.trans_eq (by ring)
  exact le_of_sq_le_sq h1 (by positivity)

end PlanarASD.Several
