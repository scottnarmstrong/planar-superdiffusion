module

public import PlanarASD.Statements.Field.Stream
import PlanarASD.Proofs.Field.AssemblyBasic
import PlanarASD.Proofs.Gauss.Isonormal.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Events of the increments and events of the noise

Proof of `IncrementEvents.Stmt` (§4.3), and its form for several regions, which the comparison
lemma needs. A Borel function on `C(ℝ², ℝ)` that depends only on the increments in `K` is a Borel
function of the increments at a countable dense subset of `K`, by the theorem of Lusin and Souslin.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PlanarASD

/-- A Borel function of the increments of finitely many functions in regions `K a` is a Borel
function of coordinates of noise paths, if these coordinates are equal to the increments. -/
theorem exists_pathFunction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Countable ι] {β : Type*} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {z : ι → Plane} {K : ι → Set Plane} {F : (ι → C(Plane, ℝ)) → β} (hF : Measurable F)
    (hdep : ∀ f f' : ι → C(Plane, ℝ),
      (∀ a, ∀ x ∈ K a, f a x - f a (z a) = f' a x - f' a (z a)) → F f = F f')
    {D : ι → Set Plane} (hDc : ∀ a, (D a).Countable) (hD : ∀ a, K a ⊆ closure (D a))
    (G : ι → Submodule ℝ H) (g : ∀ a, D a → H) (hg : ∀ a x, g a x ∈ G a) :
    ∃ F' : (ι → H → ℝ) → β,
      Measurable[⨆ a, (pathSigma (G a)).comap fun w : ι → H → ℝ => w a] F' ∧
      ∀ (w : ι → H → ℝ) (f : ι → C(Plane, ℝ)),
        (∀ a (x : D a), w a (g a x) = f a x - f a (z a)) → F' w = F f := by
  have := fun a => (hDc a).to_subtype
  let T : (ι → C(Plane, ℝ)) → ((p : (a : ι) × D a) → ℝ) :=
    fun f p => f p.1 p.2 - f p.1 (z p.1)
  have hT : Measurable T := by
    refine measurable_pi_iff.2 fun p => ?_
    have h1 := fun x : Plane => (ContinuousMap.measurable_iff_eval.1
      (measurable_pi_apply (X := fun _ : ι => C(Plane, ℝ)) p.1)) x
    exact (h1 _).sub (h1 _)
  have hdet : ∀ f f', T f = T f' → F f = F f' := by
    intro f f' h
    refine hdep f f' fun a x hx => ?_
    refine closure_minimal (t := {x | f a x - f a (z a) = f' a x - f' a (z a)}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) (hD a hx)
    exact fun y hy => congrFun h ⟨a, y, hy⟩
  obtain ⟨Q, hQ, hFQ⟩ := exists_measurable_comp_of_determined hT hF hdet
  refine ⟨fun w => Q fun p => w p.1 (g p.1 p.2), ?_, ?_⟩
  · let _ : MeasurableSpace (ι → H → ℝ) :=
      ⨆ a, (pathSigma (G a)).comap fun w : ι → H → ℝ => w a
    refine hQ.comp (measurable_pi_iff.2 fun p => ?_)
    refine measurable_iff_comap_le.2 (le_trans ?_ (le_iSup _ p.1))
    rw [show (fun w : ι → H → ℝ => w p.1 (g p.1 p.2)) =
      (fun w : H → ℝ => w (g p.1 p.2)) ∘ fun w : ι → H → ℝ => w p.1 from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (le_iSup₂ (f := fun g _ => MeasurableSpace.comap (fun w : H → ℝ => w g) inferInstance)
        (g p.1 p.2) (hg p.1 p.2))
  · intro w f h
    rw [hFQ]
    exact congrArg Q (funext fun p => h p.1 p.2)

/-- Coordinates in `𝒢_z(K)` that are almost surely the increments of the stream. -/
theorem exists_increment_coordinates {μ : Measure ℝ} {γ : ℝ} {φ : Plane → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : NoiseSpace μ → Ω → ℝ} {ψ : Ω → C(Plane, ℝ)}
    (hW : IsIsonormal W P) (hψ : IsFieldOf (streamKernel γ φ) W P ψ) (z : Plane) {K D : Set Plane}
    (hD : D.Countable) (hDK : D ⊆ K) :
    ∃ g : D → NoiseSpace μ, (∀ x, g x ∈ incSpace μ γ φ z K) ∧
      ∀ᵐ ω ∂P, ∀ x : D, W (g x) ω = ψ ω x - ψ ω z := by
  have := hD.to_subtype
  choose g hg hgW using fun x => (hψ.sub_value hW z).eval x
  refine ⟨fun x => g x, fun x => Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨x, hDK x.2, hg x⟩), ae_all_iff.2 fun x => ?_⟩
  filter_upwards [hgW x] with ω hω
  simpa using hω.symm

/-- `IncrementEvents` for the stream, for functions with values in a standard Borel space. -/
theorem exists_incrementFunction {μ : Measure ℝ} {γ : ℝ} {φ : Plane → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : NoiseSpace μ → Ω → ℝ} {ψ : Ω → C(Plane, ℝ)}
    (hW : IsIsonormal W P) (hψ : IsFieldOf (streamKernel γ φ) W P ψ) {β : Type*}
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {z : Plane} {K : Set Plane}
    {F : C(Plane, ℝ) → β} (hF : Measurable F) (hdep : DependsOnInc z K F) :
    ∃ F' : (NoiseSpace μ → ℝ) → β, Measurable[pathSigma (incSpace μ γ φ z K)] F' ∧
      ∀ᵐ ω ∂P, F' (fun g => W g ω) = F (ψ ω) := by
  obtain ⟨D, hDc, hDK, hD⟩ := TopologicalSpace.exists_countable_dense_subset K
  obtain ⟨g, hg, hgW⟩ := exists_increment_coordinates hW hψ z hDc hDK
  obtain ⟨F', hF', h⟩ := exists_pathFunction (ι := Unit) (z := fun _ => z) (K := fun _ => K)
    (F := fun f => F (f ())) (hF.comp (measurable_pi_apply ()))
    (fun f f' hff => hdep _ _ (hff ())) (fun _ => hDc) (fun _ => hD)
    (fun _ => incSpace μ γ φ z K) (fun _ => g) (fun _ => hg)
  refine ⟨fun w => F' fun _ => w, ?_, ?_⟩
  · refine @Measurable.comp _ _ _ (pathSigma (incSpace μ γ φ z K)) (_) _ F' _ hF' ?_
    refine measurable_iff_comap_le.2 ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun _ => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_of_eq MeasurableSpace.comap_id
  · filter_upwards [hgW] with ω hω
    exact h _ (fun _ => ψ ω) fun _ x => hω x

/-- Constants do not matter for a function of the increments. -/
theorem DependsOnInc.sub_const {β : Sort*} {z : Plane} {K : Set Plane} {F : C(Plane, ℝ) → β}
    (h : DependsOnInc z K F) (f : C(Plane, ℝ)) (a : ℝ) : F (f - .const _ a) = F f :=
  h _ _ fun x _ => by simp

/-- Events and functions of the increments are events and functions of the noise, §4.3. No
background statement is needed. -/
theorem IncrementEvents.proof : IncrementEvents.Stmt := by
  intro φ μ _ γ Ω _ P _ W ψ hW hψ z K
  have key : ∀ (β : Type) [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
      (F : C(Plane, ℝ) → β), Measurable F → DependsOnInc z K F →
      ∃ F' : (NoiseSpace μ → ℝ) → β, Measurable[pathSigma (incSpace μ γ φ z K)] F' ∧
        ∀ᵐ ω ∂P, F' (fun g => W g ω) = F (ψ ω) := by
    intro β _ _ _ F hF hdep
    rcases hψ with hψ | hψ
    · exact exists_incrementFunction hW hψ hF hdep
    · obtain ⟨F', h1, h2⟩ := exists_incrementFunction hW (hψ.stream_of_tilde hW) hF hdep
      exact ⟨F', h1, h2.mono fun ω hω => hω.trans (hdep.sub_const _ _)⟩
  refine ⟨fun E hE hdep => ?_, fun F => key ℝ≥0∞ F⟩
  obtain ⟨F', h1, h2⟩ := key Prop (· ∈ E) hE.mem hdep
  exact ⟨{w | F' w}, @measurableSet_setOfPred _ (pathSigma (incSpace μ γ φ z K)) _ |>.2 h1,
    h2.mono fun ω hω => iff_of_eq hω⟩

end PlanarASD
