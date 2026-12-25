module

public import PlanarASD.Statements.Borderline.Depth
import PlanarASD.Proofs.Borderline.AssemblyLoss
import PlanarASD.Proofs.Closing.Close2
import PlanarASD.Proofs.Inverse.AssemblyBasic
import PlanarASD.Proofs.Inverse.AssemblyLaw
import PlanarASD.Proofs.Section3.Measurable

/-! # The event that a cell is good

Proof of `GoodCellEvent` (§11.4): the event is measurable, and it depends only on the increments of
the stream in the ring `{l ≤ |x - z_Q| ≤ 5l}`. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace PlanarASD

namespace BCells

variable {γ : ℝ} {χ : C(Plane, ℝ)} {N : ℕ} {b : Fin N → Plane} {j : ℕ} {k : Fin 2 → ℤ}

theorem isCompact_goodRing (j : ℕ) (k : Fin 2 → ℤ) : IsCompact (goodRing j k) := by
  refine (isCompact_closedBall (ringCentre j k) (5 * depthLen j)).of_isClosed_subset ?_
    fun x hx => ?_
  · have h : Continuous fun x => ‖x - ringCentre j k‖ := by fun_prop
    exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)
  · rw [mem_closedBall_iff_norm]; exact hx.2

/-- The squares `B_{Q,i}` lie in the ring of (11.19). -/
theorem coverSquare_subset_goodRing (hχ : IsRingShape χ b) (i : Fin N) :
    closedSquare (coverCentre b j k i) (depthLen j / 3) ⊆ goodRing j k := by
  have hl := depthLen_pos j
  intro x hx
  have h1 : (depthLen j)⁻¹ • (x - ringCentre j k) ∈ closedSquare (b i) (1 / 3) := fun a => by
    have h2 := hx a
    simp only [coverCentre, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h2 ⊢
    have h3 : (depthLen j)⁻¹ * (x a - ringCentre j k a) - b i a =
        (x a - (ringCentre j k a + depthLen j * b i a)) / depthLen j := by field_simp; ring
    rw [h3, abs_div, abs_of_pos hl, div_le_iff₀ hl]
    linarith
  have h2 := hχ.square_subset i h1
  simp only [mem_ofPred_eq, norm_inv_smul_sub hl] at h2
  rw [le_div_iff₀ hl, div_le_iff₀ hl] at h2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- (11.10) is a closed condition. -/
theorem isClosed_hasCellBounds (b : Fin N → Plane) (M : ℝ) {ν : ℝ} (hν : 0 < ν) (j : ℕ)
    (k : Fin 2 → ℤ) : IsClosed {f : C(Plane, ℝ) | HasCellBounds γ b M ν j k f} := by
  have hs : 0 < depthLen j / 3 := div_pos (depthLen_pos j) (by norm_num)
  simp only [HasCellBounds, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun m => isClosed_iInter fun k' =>
    isClosed_le (InverseAsm.continuous_coarseNorm InverseContinuous.proof _
      (InverseAsm.side_pos hs m) hν) continuous_const

/-- (11.10) does not see a constant, and it concerns only the stream in `V_Q`. -/
theorem hasCellBounds_congr (hχ : IsRingShape χ b) {M ν : ℝ} (hν : 0 < ν) {f g : C(Plane, ℝ)}
    {a : ℝ} (h : ∀ x ∈ goodRing j k, f x = g x + a) (hf : HasCellBounds γ b M ν j k f) :
    HasCellBounds γ b M ν j k g := by
  have hs : 0 < depthLen j / 3 := div_pos (depthLen_pos j) (by norm_num)
  intro i m k'
  have hsub := (InverseAsm.closed_cell_subset hs k').trans
      (coverSquare_subset_goodRing (k := k) hχ i)
  have hc : subCentre (coverCentre b j k i) (depthLen j / 3) (3 ^ m) k' ∈
      closedSquare (subCentre (coverCentre b j k i) (depthLen j / 3) (3 ^ m) k')
        (depthLen j / 3 / 3 ^ m) := fun a => by
    have := InverseAsm.side_pos hs m
    simpa using (half_pos this).le
  have h1 := InverseLocal.proof _ _ ν (InverseAsm.side_pos hs m) hν f g fun x hx => by
    rw [h x (hsub hx), h _ (hsub hc)]; ring
  refine le_trans (le_of_eq ?_) (hf i m k')
  exact congrArg (fun A => ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A‖) h1.symm

end BCells

open BCells

/-- **§11.4**: "good" is a Borel event of the increments in the ring. -/
theorem GoodCellEvent.proof : GoodCellEvent.Stmt := by
  intro γ χ N b hχ C₁ K M ν hν j k
  constructor
  · have h : {f : C(Plane, ℝ) | IsGoodCell γ χ b C₁ K M ν j k f} =
        {f : C(Plane, ℝ) | osc f (goodRing j k) < K * depthLen j ^ γ} ∩
          ⋂ m : ℤ, ⋂ _ : |m * ampStep C₁ K M| ≤ 2,
            (fun f : C(Plane, ℝ) => f + (m * ampStep C₁ K M) • ringBump γ χ K j k) ⁻¹'
              {f | HasCellBounds γ b M ν j k f} := by
      ext f
      simp only [IsGoodCell, HasGridBounds, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq]
    rw [h]
    refine ((isOpen_lt (continuous_osc (isCompact_goodRing j k))
      continuous_const).measurableSet).inter (IsClosed.measurableSet ?_)
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      (isClosed_hasCellBounds b M hν j k).preimage (by fun_prop)
  · have key : ∀ f g : C(Plane, ℝ), (∀ x ∈ goodRing j k,
        f x - f (ringCentre j k) = g x - g (ringCentre j k)) →
        IsGoodCell γ χ b C₁ K M ν j k f → IsGoodCell γ χ b C₁ K M ν j k g := by
      intro f g hfg hf
      set a := f (ringCentre j k) - g (ringCentre j k) with ha
      have h1 : ∀ x ∈ goodRing j k, f x = g x + a := fun x hx => by linarith [hfg x hx]
      refine ⟨?_, fun m hm => ?_⟩
      · have h2 : f '' goodRing j k = (fun y => y + a) '' (g '' goodRing j k) := by
          rw [image_image]; exact image_congr h1
        have h3 := hf.1
        rwa [osc, h2, (isometry_add_right a).diam_image] at h3
      · refine hasCellBounds_congr hχ hν (a := a) (fun x hx => ?_) (hf.2 m hm)
        simp only [ContinuousMap.add_apply]
        rw [h1 x hx]; ring
    exact fun f g hfg => propext ⟨key f g hfg, key g f fun x hx => (hfg x hx).symm⟩

end PlanarASD
