# Differences between the Lean and the text of the paper

[Lean formalization](../README.md) · [Correspondence with the paper](correspondence.md)

The Lean proves Theorems A, B, C and D and Corollary 1.1 as they are stated in the paper; the page [The main theorems](theorems.md) explains the few choices of reading. The proof has the architecture of the paper: the same seven propositions, the same order of the sections, and the same lemmas, except for Lemma 5.5, which has another form.

But the Lean is not a translation of the text line by line. Some internal statements have another form, and in some places the argument is another one. This page lists the major differences.

## In short

- **No Fourier series.** The paper proves the multiscale Poincaré inequality (Lemma 5.5) with a cosine series. The Lean has a direct proof, with weights which are a little larger (V1, V2).
- **No smooth approximation of the process.** The paper constructs the diffusion as a limit for smooth stream functions. The Lean builds it from the resolvents in squares (V6).
- **Connected sets in place of curves.** Where the paper uses the Jordan curve theorem, regular level curves and the coarea formula, the Lean works with compact connected sets and with areas (V8, V9).
- **No conditional probabilities in Section 10.** The Lean uses independent parts of the noise and Fubini's theorem (V5).
- **Real numbers in place of complex ones** in the borderline case (V13).
- **Theorems from the literature are proved or avoided.** See the [table below](#theorems-from-the-literature).

## What the Lean does not contain

The main theorems do not need the following statements in the form of the paper. **Lean has not checked them; for them there is only the argument in the paper, if it gives one.**

- **Lemma 5.5 (i),** the inequality for the norm of $H^s$ on all of $H^1$. Its only use is Lemma 5.6, which Lean proves as stated (V2).
- **Lemma 5.5 (ii) with the weights $3^{-j}$.** The Lean has the weights $(j+1)3^{-j}$ (V1).
- **Uniqueness of the diffusion among processes which may explode** (Definition 12.1, Proposition 12.4). The Lean compares processes which exist for all times (V3).
- **For smooth stream functions:** a smooth transition density with Gaussian bounds (Section 12.1). For them the Lean proves that the particle has the generator of the stochastic differential equation.
- **Convergence of the laws and the densities if the stream functions converge** (Section 12.1). The Lean proves that they depend measurably on the stream function.
- **Locally uniform convergence of the series (1.4).** The Lean proves convergence in mean square at every point, and that a continuous version exists.
- **The remarks of the introduction** which the paper states without a proof: that $\mu(du)=du/u$ gives the fractional Brownian surface, the formula (1.17), and the behavior for $\gamma\to1$.

## Statements and definitions

| No. | Place | The paper | The Lean | Reason |
|---|---|---|---|---|
| V1 | Lemma 5.5 (ii) and the numbers $\mathsf B_\nu(S)$ and $\mathsf K_\nu(S)$ defined after it; Lemmas 5.7, 11.2, 12.5, 12.7, 13.2 | Weights $3^{-j}$, by a cosine series | Weights $(j+1)3^{-j}$ (`MultiscalePoincare`, `cellSumB`, `cellSumK`), by piecewise linear test fields | No Fourier series. The larger weights are enough at every place where the lemma is used |
| V2 | Lemma 5.5 (i) | An inequality for the norm of $H^s$ for all functions in $H^1$ | No statement of this form. `CellsToLines` and `LinesToSquare` take its place in the proof of Lemma 5.6 | It is used only there |
| V3 | Theorems C and D, Definition 12.1, Proposition 12.4 | A process may explode; uniqueness among strong Markov processes; the generator is defined at each time | `IsDiffusion`: laws on paths which exist for all times, the Markov property at fixed times, the generator by Laplace transforms. The two forms of the generator are equivalent (`GeneratorTimeForm`) | The definition is shorter. The strong Markov property is a consequence |
| V4 | Propositions 3.3 and 3.7 | Expectations of the cost of the barrier (Proposition 3.3 (i)) and of the time spent in a disk (Proposition 3.7 (iv)) | A measurable upper bound of the random quantity, and a bound for its expectation | The measurability of the quantity itself is not needed |
| V5 | Section 10: Propositions 3.5 and 10.1, Lemmas 10.2–10.8 | Conditional expectations given a part of the noise; the hypothesis "with positive probability" | Fubini's theorem for independent parts of the noise. Proposition 3.5 assumes that it is not true that almost surely there is no carried function. This is formally weaker than the hypothesis in the paper | No question of measurability arises |

## Proofs

| No. | Place | The paper | The Lean | Reason |
|---|---|---|---|---|
| V6 | Section 12.1, Proposition 12.4 | Smooth stream functions with Gaussian bounds, tightness, a limit | Resolvents in squares, the theorem of Hille and Yosida, kernels as limits over growing squares (`TransitionKernelsExist`), then the paths (`PathKernelExists`, `StrongMarkovOfFeller`) | No stochastic differential equation is needed |
| V7 | Lemmas 12.2 and 12.3, and the Hölder estimate in Section 12.1 | Moser's iteration; Lemma 12.3 for smooth stream functions; a citation for the parabolic equation | Lemma 12.2: an energy estimate, a good circle and the maximum principle. The other two: an estimate for the resolvent (`InteriorHolder`), which is transferred to the time (`EvolutionContinuousVersion`), and `FixedExit` for all stream functions of the class | Shorter in dimension two. The constant in Lemma 12.2 is better than in the paper |
| V8 | Proposition 9.2, Sections 9.2 and 9.4 | Regular level curves by Sard's theorem, the coarea formula, limits in the Hausdorff metric | Connected parts of level sets reach the boundary by the maximum principle; an estimate of an area takes the place of the coarea formula, and finite unions of squares that of the limits (`NarrowSmooth`, `TwoHeights`, `RemainingLevels`) | These tools are not in Mathlib |
| V9 | Lemmas 8.3 and 9.4 | A theorem on closed sets in the sphere; the Jordan curve theorem | Lemma 8.3 in the plane (`FloodShores`). Lemma 9.4 for compact connected sets which join two disks (`CyclicNeighbours`) | The theorem of Jordan is not in Mathlib |
| V10 | Lemma 4.4 (i); Lemmas 4.7 and 4.8 | An explicit formula for the shift; interpolation with the Ornstein–Uhlenbeck semigroup, and a cited theorem on concentration | The shift by duality in a Hilbert space; many small Gaussian steps, with errors of third order | No semigroup is needed |
| V11 | Lemma 6.6 | Singular values, determinants, a limit of martingales | A Hölder inequality with weights, eigenvalues, finitely many variables | The estimates are finite dimensional, and extend to all events by approximation |
| V12 | Proposition 6.1 (Sections 6.7 and 6.8); Corollary 1.1 (Section 7.6) | Weak convergence in the space of continuous functions for the continuity in γ; ergodicity under dilations | The stream functions for all γ are defined with the same noise, and the loss from a change of the height gives the continuity. Events which depend on finitely many scales are independent of their distant dilations | No theorem on weak convergence or ergodicity is needed |
| V13 | Lemma 11.4 | Holomorphic continuation in the amplitude, Montel's theorem | Power series for real amplitudes (`AmplitudeExpansion`) and a compactness argument for them (`AnalyticLowerBound`) | No complex solutions |
| V14 | Section 3.4, "The path does not come back" | A stopping time, the first return | The first return in a finite set of times; the sets increase to a dense set | Needs only the Markov property at fixed times |
| V15 | Lemmas 12.7 and 12.8 | Projections, and a division into long and short scales; the semigroup for −ψ | A telescoping sum over the scales with a cutoff adapted to the mesh (`ExitAbsorb`); duality with the resolvent for ψ | Finite sums, and it fits V3 |
| V16 | Lemma 13.5 | Moments of the oscillation and the lemma of Borel and Cantelli | The almost sure growth of the stream function | Shorter |

There are further differences which are not listed: other numerical constants and exponents inside proofs, other cutoff functions, and other ways to count. In several places the Lean proves more than the paper says.

## Theorems from the literature

| Theorem | Used in | In Lean |
|---|---|---|
| Existence, regularity and the maximum principle for elliptic equations in divergence form | Sections 5, 8, 9, 11, 12 | proved, partly in CoarseGraining |
| Existence of Feller processes with given resolvents, strong Markov property | Section 12 | proved in MarkovProcess |
| Hölder inequality for correlated Gaussian vectors ([Chen, Dafnis and Paouris 2015](https://doi.org/10.1016/j.aim.2014.09.029)) | Lemma 4.7 | proved, by another argument |
| Gaussian concentration, the theorem of Cameron and Martin, existence of continuous versions | Sections 4, 6, 10 | proved, or taken from Mathlib |
| Facts on connected sets in the plane | Sections 6, 8, 9, 10 | proved |
| Sard's theorem, the coarea formula, the Jordan curve theorem | Sections 8, 9 | avoided (V8, V9) |
| Montel's theorem, Prokhorov's theorem, the ergodic theorem | Sections 6, 7, 11, 12 | avoided (V6, V12, V13) |
| Moser's iteration, parabolic Hölder estimates | Section 12 | avoided (V7) |
