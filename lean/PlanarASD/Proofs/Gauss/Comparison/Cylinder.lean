module

public import PlanarASD.Defs.Noise
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import PlanarASD.Proofs.Gauss.Comparison.Finite
import PlanarASD.Proofs.Gauss.Comparison.Layers
import PlanarASD.Proofs.Gauss.Isonormal.Basic

/-! # Lemma 6.6 for events of finitely many values of the noise

Tool for `Comparison`: the finite case of `Finite.lean`, for the spaces of the
lemma and events that depend on finitely many values `W h`, `h ∈ G a 0`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace PlanarASD.Comparison

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {P : Measure Ω} {W : H → Ω → ℝ}

/-- An isonormal family is almost surely linear, for each finite linear combination. -/
theorem linear_ae (hW : IsIsonormal W P) {ι : Type*} [Fintype ι] (c : ι → ℝ) (e : ι → H) :
    W (∑ i, c i • e i) =ᵐ[P] fun ω => ∑ i, c i * W (e i) ω := by
  set h : H := ∑ i, c i • e i with hh
  have hi : ∀ g g', Integrable (fun ω => W g ω * W g' ω) P :=
    fun g g' => (hW.memLp g).integrable_mul (hW.memLp g')
  have e2 : ∀ ω, (W h ω - ∑ i, c i * W (e i) ω) ^ 2 = W h ω * W h ω -
      ∑ i, 2 * c i * (W h ω * W (e i) ω) +
        ∑ i, ∑ j, c i * c j * (W (e i) ω * W (e j) ω) := fun ω => by
    have a1 : ∑ i, 2 * c i * (W h ω * W (e i) ω) = 2 * W h ω * ∑ i, c i * W (e i) ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have a2 : ∑ i, ∑ j, c i * c j * (W (e i) ω * W (e j) ω) =
        (∑ i, c i * W (e i) ω) * ∑ i, c i * W (e i) ω := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [a1, a2]; ring
  have i1 : Integrable (fun ω => ∑ i, 2 * c i * (W h ω * W (e i) ω)) P :=
    integrable_finsetSum _ fun i _ => (hi _ _).const_mul _
  have i2 : ∀ i, Integrable (fun ω => ∑ j, c i * c j * (W (e i) ω * W (e j) ω)) P :=
    fun i => integrable_finsetSum _ fun j _ => (hi _ _).const_mul _
  have i3 : Integrable (fun ω => ∑ i, ∑ j, c i * c j * (W (e i) ω * W (e j) ω)) P :=
    integrable_finsetSum _ fun i _ => i2 i
  have i4 : Integrable (fun ω => W h ω * W h ω - ∑ i, 2 * c i * (W h ω * W (e i) ω)) P :=
    (hi h h).sub i1
  have hint : Integrable (fun ω => (W h ω - ∑ i, c i * W (e i) ω) ^ 2) P := by
    simp_rw [e2]; exact i4.add i3
  have hz : ∫ ω, (W h ω - ∑ i, c i * W (e i) ω) ^ 2 ∂P = 0 := by
    simp_rw [e2]
    rw [integral_add i4 i3, integral_sub (hi h h) i1,
      integral_finsetSum _ fun i _ => (hi _ _).const_mul _, integral_finsetSum _ fun i _ => i2 i]
    simp_rw [integral_finsetSum _ fun j _ => (hi _ _).const_mul _, integral_const_mul,
      hW.integral_mul]
    have b1 : ∑ i, 2 * c i * ⟪h, e i⟫_ℝ = 2 * ⟪h, h⟫_ℝ := by
      conv_rhs => rw [hh, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]; ring
    have b2 : ∑ i, ∑ j, c i * c j * ⟪e i, e j⟫_ℝ = ⟪h, h⟫_ℝ := by
      rw [hh, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [b1, b2]; ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 hz] with ω hω
  have : W h ω - ∑ i, c i * W (e i) ω = 0 := by simpa using hω
  linarith

/-- A set of paths given by values in `G` is an event of `G`. -/
theorem measurableSet_pathSigma {G : Submodule ℝ H} {ι : Type*} {e : ι → H} (he : ∀ i, e i ∈ G)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    MeasurableSet[pathSigma G] {w : H → ℝ | (fun i => w (e i)) ∈ S} := by
  have h : Measurable[pathSigma G] fun (w : H → ℝ) i => w (e i) := by
    refine @measurable_pi_iff _ _ _ (pathSigma G) _ _ |>.2 fun i => ?_
    refine measurable_iff_comap_le.2 ?_
    exact le_iSup₂ (f := fun g (_ : g ∈ G) =>
      MeasurableSpace.comap (fun w : H → ℝ => w g) inferInstance) (e i) (he i)
  exact h hS

/-- Lemma 6.6 for events of finitely many values, before the passage to all events. -/
theorem exists_cylinder_comparison (k : ℕ) (C₀ ξ : ℝ) (hξ : 0 < ξ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (W : H → Ω → ℝ), IsIsonormal W P →
      ∀ (G : Fin k → ℕ → Submodule ℝ H) (g A : ℝ), (∀ a i, IsClosed (G a i : Set H)) →
      (∀ a, Antitone (G a)) → (∀ a, ∃ i, G a i = ⊥) → 1 ≤ A →
      A * (3 : ℝ) ^ (-(ξ * g)) ≤ c →
      (∀ a a', a ≠ a' → ∀ i j : ℕ, HSLe (G a i ⊓ (G a (i + 1))ᗮ) (G a' j ⊓ (G a' (j + 1))ᗮ)
        (C₀ * (3 : ℝ) ^ (-(ξ * (g + i + j))))) →
      ∀ E : Fin k → Set Ω, (∀ a, MeasurableSet (E a)) → (∀ a, P (E a) ≠ 0) →
      (∀ a (i : ℕ) (S : Set (H → ℝ)), MeasurableSet[pathSigma (G a i ⊓ (G a (i + 1))ᗮ)] S →
        P ({ω | (fun h => W h ω) ∈ S} ∩ E a) ≤ ENNReal.ofReal (Real.exp (A * (1 + i))) *
          P {ω | (fun h => W h ω) ∈ S} * P (E a)) →
      ∀ U ∈ measurableCylinders fun _ : Σ a, G a 0 => ℝ,
        let D := ∏ a, P (E a)
        let p := P {ω | (fun d : Σ a, G a 0 => W d.2 ω) ∈ U}
        let V := {ω : Fin k → Ω | (fun d : Σ a, G a 0 => W d.2 (ω d.1)) ∈ U}
        let π := Measure.pi fun _ : Fin k => P
        π (V ∩ Set.univ.pi E) ^ 2 ≤ ENNReal.ofReal C * D * p ∧
          p ≤ (ENNReal.ofReal C * D * π (V ∩ Set.univ.pi E)) ^ (1 / 2 : ℝ) +
            (ENNReal.ofReal C * π (V ∩ (Set.univ.pi E)ᶜ)) ^ (1 / 2 : ℝ) := by
  set θ : ℝ := (3 : ℝ) ^ (-ξ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨c, C, hc, hC, main⟩ :=
    exists_finite_comparison k (K₀ := |C₀| + 1) (by positivity) hθ0 hθ1
  refine ⟨c, C, hc, hC, ?_⟩
  intro H _ _ _ Ω _ P _ W hW G g A hcl hG hbot hA hAc hHS E hE hE0 hdens U hU D p V π
  classical
  -- a common number of layers
  obtain ⟨N, hN⟩ : ∃ N, ∀ a, G a N = ⊥ := by
    choose i hi using hbot
    refine ⟨Finset.univ.sup i, fun a => le_bot_iff.1 ?_⟩
    rw [← hi a]
    exact hG a (Finset.le_sup (Finset.mem_univ a))
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders U).1 hU
  obtain ⟨n, e, he, hon, hrep⟩ := exists_layer_families hcl hG hN J
  choose! c' hc0 hc' using hrep
  -- the linear map from the finite families to the values in the cylinder
  let L : ((Σ s, Fin (n s)) → ℝ) → J → ℝ := fun y j => ∑ i, c' j i * y i
  have hL : Measurable L := by fun_prop
  have h1 : ∀ᵐ ω ∂P, J.restrict (fun d : Σ a, G a 0 => W d.2 ω) = L fun i => W (e i) ω := by
    have : ∀ᵐ ω ∂P, ∀ j : J, W (j : Σ a, G a 0).2 ω = ∑ i, c' j i * W (e i) ω :=
      ae_all_iff.2 fun j => by
        have := linear_ae hW (c' j) e
        rwa [← hc' j j.2] at this
    filter_upwards [this] with ω hω
    exact funext hω
  have h2 : ∀ᵐ ω ∂π, J.restrict (fun d : Σ a, G a 0 => W d.2 (ω d.1)) =
      L fun i => W (e i) (ω i.1.1) := by
    have : ∀ᵐ ω ∂π, ∀ j : J, W (j : Σ a, G a 0).2 (ω (j : Σ a, G a 0).1) =
        ∑ i, c' j i * W (e i) (ω i.1.1) := ae_all_iff.2 fun j => by
      have h := linear_ae hW (c' j) e
      rw [← hc' j j.2] at h
      have h' := (measurePreserving_eval (fun _ : Fin k => P)
        (j : Σ a, G a 0).1).quasiMeasurePreserving.ae h
      filter_upwards [h'] with ω hω
      refine Eq.trans hω (Finset.sum_congr rfl fun i _ => ?_)
      by_cases hi : i.1.1 = (j : Σ a, G a 0).1
      · rw [hi]
      · rw [hc0 j j.2 i hi, zero_mul, zero_mul]
    filter_upwards [this] with ω hω
    exact funext hω
  have hrpow : ∀ i j : ℕ, (3 : ℝ) ^ (-(ξ * (g + i + j))) =
      (3 : ℝ) ^ (-(ξ * g)) * θ ^ i * θ ^ j := fun i j => by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have key := main H Ω P W hW N (fun s => Fin (n s)) e A ((3 : ℝ) ^ (-(ξ * g))) hA
    (Real.rpow_pos_of_pos (by norm_num) _) hAc
    (by
      rintro ⟨⟨a, i⟩, m⟩ ⟨⟨a', i'⟩, m'⟩ h
      obtain rfl : a = a' := h
      by_cases hi : i = i'
      · subst hi
        have := orthonormal_iff_ite.1 (hon (a, i)) m m'
        rw [this]
        simp
      · rw [layers_orthogonal (hG a) (fun h => hi (Fin.ext h)) (he ⟨(a, i), m⟩)
          (he ⟨(a, i'), m'⟩), ite_eq_right]
        intro h
        exact hi (by simpa using congrArg (fun x : Σ s, Fin (n s) => x.1.2) h))
    (by
      intro s s' h
      refine (hHS s.1 s'.1 h s.2 s'.2 _ _ _ _ (hon s) (hon s') (fun m => he ⟨s, m⟩)
        fun m => he ⟨s', m⟩).trans ?_
      rw [← hrpow, mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs C₀]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2)
    E hE hE0
    (fun s S' hS' => hdens s.1 s.2 _ (measurableSet_pathSigma (fun m => he ⟨s, m⟩) hS'))
    (L ⁻¹' S) (hL hS)
  have hp : p = P {ω | (fun i => W (e i) ω) ∈ L ⁻¹' S} := by
    refine measure_congr ?_
    filter_upwards [h1] with ω hω
    change (J.restrict (fun d : Σ a, G a 0 => W d.2 ω) ∈ S) = (L (fun i => W (e i) ω) ∈ S)
    rw [hω]
  have hq : ∀ B : Set (Fin k → Ω), π (V ∩ B) =
      π ({ω | (fun i : Σ s, Fin (n s) => W (e i) (ω i.1.1)) ∈ L ⁻¹' S} ∩ B) := fun B => by
    refine measure_congr ?_
    refine Filter.EventuallyEqSet.inter ?_ (Filter.EventuallyEq.refl _ _)
    filter_upwards [h2] with ω hω
    change (J.restrict (fun d : Σ a, G a 0 => W d.2 (ω d.1)) ∈ S) =
      (L (fun i => W (e i) (ω i.1.1)) ∈ S)
    rw [hω]
  rw [hp, hq, hq]
  exact key

end PlanarASD.Comparison
