module

public import PlanarASD.Defs.Field

/-! Shifts of the noise, the `σ`-algebra of a subspace of the noise space, and the Hilbert–Schmidt
bound for the correlation of two subspaces: §4.1, §4.3. The noise itself is in
`PlanarASD.Defs.Field`. -/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace PlanarASD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The translation of a noise path by `h`, §4.1: it replaces `W g` by `W g + ⟪g, h⟫`. -/
def noiseShift (h : H) (w : H → ℝ) : H → ℝ := fun g => w g + ⟪g, h⟫

/-- The `σ`-algebra of the noise in the subspace `G` (§4.3), on noise paths. -/
@[reducible] def pathSigma (G : Submodule ℝ H) : MeasurableSpace (H → ℝ) :=
  ⨆ g ∈ G, MeasurableSpace.comap (fun w : H → ℝ => w g) inferInstance

/-- `|Cov(G, G')|_HS ≤ c` (§4.3) for `0 ≤ c`: the sum of the squares of the matrix entries is at
most `c²` for all finite orthonormal families of the two spaces. -/
def HSLe (G G' : Submodule ℝ H) (c : ℝ) : Prop :=
  ∀ (m n : ℕ) (e : Fin m → H) (e' : Fin n → H), Orthonormal ℝ e → Orthonormal ℝ e' →
    (∀ i, e i ∈ G) → (∀ j, e' j ∈ G') → ∑ i, ∑ j, ⟪e i, e' j⟫ ^ 2 ≤ c ^ 2

/-- The bound passes to subspaces and to larger constants, §4.3. -/
theorem HSLe.mono {G G' K K' : Submodule ℝ H} {c d : ℝ} (h : HSLe G G' c) (hK : K ≤ G)
    (hK' : K' ≤ G') (hc : 0 ≤ c) (hd : c ≤ d) : HSLe K K' d :=
  fun m n e e' he he' h1 h2 =>
    (h m n e e' he he' (fun i => hK (h1 i)) fun j => hK' (h2 j)).trans
      (pow_le_pow_left₀ hc hd 2)

end PlanarASD
