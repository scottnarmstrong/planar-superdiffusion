# Design

[Lean formalization](../README.md) · [Order of the constants](constants.md) · [Differences from the paper](differences.md)

The main choices in the definitions and in the internal statements.

**The probability space.** Any probability space with one centered Gaussian family W on the Hilbert space 𝓗 of the square integrable functions on ℤ × [1/3, 1] × ℝ², whose covariance is the inner product, and a random continuous function ψ with ψ(x) = W(g_x) almost surely for each x. The noise stays visible, because Section 10 of the paper changes the noise and not only ψ. The noise does not depend on γ, so the stream functions for all γ live on the same space.

**The exponent α.** A property, `IsCrossingExponent`. Theorem A proves that there is such a number, and all other statements are about any number with this property. So nothing is chosen, and Section 7 can use α before Theorem A is proved.

**Topology.** Contours are connected components and not curves. "Separates" refers to all connected subsets of a closed rectangle and not only to paths, as in Section 10.2.

**Squares.** One definition, `openSquare z l`, for every center z and side l. A triadic square is one whose side is a power of 3. The partitions of a square into smaller ones are indexed by finite types.

**Weak solutions and the matrix 𝖢_ν(S).** The Sobolev spaces, the weak solutions and the matrix are defined with Mathlib alone, for functions on the plane with an explicit gradient. That the supremum in (1.9) is finite, that the matrix is symmetric and lies between 0 and ν⁻¹, and that it is measurable in ψ, are separate theorems. The folder `Bridge/` transfers facts on Sobolev functions from the library CoarseGraining, such as the Poincaré inequality on a square, to these definitions.

**Two libraries.** From CoarseGraining we use the theory of the Sobolev spaces on cubes, and from MarkovProcess the theory of Feller processes. They are used in proofs only. No definition and no statement refers to them, so the Challenge of the comparator needs Mathlib alone.

**The particle.** `IsDiffusion ν ψ P` is a property of a family of laws on the space of continuous paths; see [The main theorems](theorems.md#two-definitions-which-are-not-the-obvious-ones). Existence and uniqueness are theorems.

**The barrier.** Proposition 3.3 is about one explicit pair (V, q), which Sections 11 and 13 use again. The predicate `IsBarrierPair` describes this pair, uniformly in ν.

**Uniformity in γ.** Only the continuity of α needs constants which are uniform in γ. The statements of Section 4, and those of Section 6 on which Proposition 6.1 (i) depends, have the form "for every compact interval I there is C such that for all γ in I". Everywhere else γ is fixed.

**Measurability.** If the exceptional set of an estimate is not known to be measurable, then the statement contains a measurable set which is larger. If all heights, components or solutions are considered at once, then the statement says that almost surely it holds for all of them.

**Statements and proofs.** Each result is a definition `X.Stmt : Prop`, and its proof a theorem `X.proof : X.Stmt`. Many proofs are first given as `X.proof_of`, with the statements which they use as hypotheses. The files in `Proofs/Closing` insert the proofs of these hypotheses. So a proof can be read without the proofs of the results on which it depends.

**Code from other projects.** A few files adapt code from [drift-lean](https://github.com/scottnarmstrong/drift-lean), [balaban-lean](https://github.com/scottnarmstrong/balaban-lean) and an unpublished project. The files say so.
