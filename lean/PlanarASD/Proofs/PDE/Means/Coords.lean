module

public import PlanarASD.Defs.Sobolev

/-! Coordinates for the means on squares.
The map `(a, b) ↦ !₂[a, b]` preserves the volume and maps products of intervals to squares. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarASD.Means

/-- The point of the plane with the coordinates `q`, as a measurable equivalence. -/
noncomputable def ptEquiv : ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

/-- The point of the plane with the coordinates `q`. -/
noncomputable def pt (q : ℝ × ℝ) : Plane := ptEquiv q

lemma pt_apply_zero (q : ℝ × ℝ) : pt q 0 = q.1 := rfl

lemma pt_apply_one (q : ℝ × ℝ) : pt q 1 = q.2 := rfl

lemma pt_coords (x : Plane) : pt (x 0, x 1) = x := by
  ext i
  fin_cases i <;> rfl

lemma pt_eq_vec (a b : ℝ) : pt (a, b) = !₂[a, b] := by
  ext i
  fin_cases i <;> rfl

lemma measurePreserving_pt : MeasurePreserving pt volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

lemma measurableEmbedding_pt : MeasurableEmbedding pt := ptEquiv.measurableEmbedding

/-- The product of the two intervals of length `l` with left ends `α` and `β`. -/
def box (α β l : ℝ) : Set (ℝ × ℝ) := Ioo α (α + l) ×ˢ Ioo β (β + l)

lemma measurableSet_box (α β l : ℝ) : MeasurableSet (box α β l) :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma preimage_openSquare (z : Plane) (l : ℝ) :
    pt ⁻¹' openSquare z l = box (z 0 - l / 2) (z 1 - l / 2) l := by
  ext q
  simp only [mem_preimage, openSquare, mem_ofPred_eq, Fin.forall_fin_two, pt_apply_zero,
    pt_apply_one, box, mem_prod, mem_Ioo, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma isOpen_openSquare (z : Plane) (l : ℝ) : IsOpen (openSquare z l) := by
  have : openSquare z l = ⋂ i : Fin 2, {x : Plane | |x i - z i| < l / 2} := by
    ext x
    simp [openSquare]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  exact ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs

lemma measurePreserving_pt_box (z : Plane) (l : ℝ) :
    MeasurePreserving pt (volume.restrict (box (z 0 - l / 2) (z 1 - l / 2) l))
      (volume.restrict (openSquare z l)) := by
  have h := measurePreserving_pt.restrict_preimage_emb measurableEmbedding_pt (openSquare z l)
  rwa [preimage_openSquare] at h

lemma setIntegral_openSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Plane) (l : ℝ) (g : Plane → E) :
    ∫ x in openSquare z l, g x = ∫ q in box (z 0 - l / 2) (z 1 - l / 2) l, g (pt q) :=
  ((measurePreserving_pt_box z l).integral_comp measurableEmbedding_pt g).symm

lemma volume_box (α β l : ℝ) :
    volume (box α β l) = ENNReal.ofReal l * ENNReal.ofReal l := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  simp

lemma measureReal_box {α β l : ℝ} (hl : 0 ≤ l) : volume.real (box α β l) = l ^ 2 := by
  rw [Measure.real, volume_box, ENNReal.toReal_mul, ENNReal.toReal_ofReal hl, sq]

lemma volume_openSquare (z : Plane) (l : ℝ) :
    volume (openSquare z l) = ENNReal.ofReal l * ENNReal.ofReal l := by
  rw [← measurePreserving_pt.measure_preimage
    (isOpen_openSquare z l).measurableSet.nullMeasurableSet, preimage_openSquare, volume_box]

lemma measureReal_openSquare (z : Plane) {l : ℝ} (hl : 0 ≤ l) :
    volume.real (openSquare z l) = l ^ 2 := by
  rw [Measure.real, volume_openSquare, ENNReal.toReal_mul, ENNReal.toReal_ofReal hl, sq]

instance (α β l : ℝ) : IsFiniteMeasure (volume.restrict (box α β l)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_box]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

instance (z : Plane) (l : ℝ) : IsFiniteMeasure (volume.restrict (openSquare z l)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_openSquare]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

end PlanarASD.Means

end
