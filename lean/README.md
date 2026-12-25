# Lean formalization

[Overview](../README.md) · [The main theorems](docs/theorems.md) · [Correspondence with the paper](docs/correspondence.md) · [Differences from the paper](docs/differences.md) · [Design](docs/design.md)

A complete formalization in [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4) of the [paper](../paper/planar-superdiffusion.pdf): Theorems A, B, C and D, Corollary 1.1, the seven propositions of Section 3, and everything they use. The library has about 111,000 lines in 600 files, not counting comments and blank lines. It contains no `sorry`, no axiom besides the standard ones (`propext`, `Classical.choice`, `Quot.sound`), and no option which bypasses the kernel.

## Main results

| In the paper | Statement | Proof |
|---|---|---|
| Theorem A: crossing probabilities | [`TheoremA.Stmt`](PlanarASD/Statements/Main.lean#L19) | [`Main/TheoremA.lean`](PlanarASD/Proofs/Main/TheoremA.lean#L61) |
| Corollary 1.1: dimension of the contours | [`ContourDimension.Stmt`](PlanarASD/Statements/Main.lean#L30) | [`Main/ContourDimension.lean`](PlanarASD/Proofs/Main/ContourDimension.lean#L317) |
| Theorem B: the effective diffusivity | [`TheoremB.Stmt`](PlanarASD/Statements/Main.lean#L38) | [`Main/TheoremB.lean`](PlanarASD/Proofs/Main/TheoremB.lean#L63) |
| Theorem C: the motion of the particle | [`TheoremC.Stmt`](PlanarASD/Statements/Main.lean#L55) | [`Main/TheoremC.lean`](PlanarASD/Proofs/Main/TheoremC.lean#L109) |
| Theorem D: bounds without loss for F < 0 | [`TheoremD.Stmt`](PlanarASD/Statements/Main.lean#L62) | [`Main/TheoremD.lean`](PlanarASD/Proofs/Main/TheoremD.lean#L14) |
| Proposition 3.1: moments of the coarse-grained inverse | [`Moments.Stmt`](PlanarASD/Statements/Section3/Moments.lean#L21) | [`Inverse/AssemblyRecursion.lean`](PlanarASD/Proofs/Inverse/AssemblyRecursion.lean#L356) |
| Proposition 3.2 (i): the count in one square | [`CountOne.Stmt`](PlanarASD/Statements/Section3/Counts.lean#L23) | [`Counting/AssemblyCounts.lean`](PlanarASD/Proofs/Counting/AssemblyCounts.lean#L38) |
| Proposition 3.2 (ii): moments of the count | [`CountMoments.Stmt`](PlanarASD/Statements/Section3/Counts.lean#L31) | [`Counting/AssemblyCounts.lean`](PlanarASD/Proofs/Counting/AssemblyCounts.lean#L49) |
| Proposition 3.2 (iii): all heights | [`CountUniform.Stmt`](PlanarASD/Statements/Section3/Counts.lean#L42) | [`Counting/AssemblyCounts.lean`](PlanarASD/Proofs/Counting/AssemblyCounts.lean#L351) |
| Proposition 3.2 (iv): the lower bound | [`CountLower.Stmt`](PlanarASD/Statements/Section3/Counts.lean#L54) | [`Counting/AssemblyLower.lean`](PlanarASD/Proofs/Counting/AssemblyLower.lean#L357) |
| Proposition 3.3: the barrier | [`Barrier.Stmt`](PlanarASD/Statements/Section3/Barrier.lean#L66) | [`Section3/Barrier.lean`](PlanarASD/Proofs/Section3/Barrier.lean#L44) |
| Proposition 3.4: a function on the contours | [`Scalar.Stmt`](PlanarASD/Statements/Section3/Contours.lean#L28) | [`Contours/AssemblyScalar.lean`](PlanarASD/Proofs/Contours/AssemblyScalar.lean#L218) |
| Proposition 3.5: there is no such function | [`Insertion.Stmt`](PlanarASD/Statements/Section3/Contours.lean#L38) | [`Insertion/AssemblyInsertion.lean`](PlanarASD/Proofs/Insertion/AssemblyInsertion.lean#L291) |
| Proposition 3.6: the borderline case | [`Equality.Stmt`](PlanarASD/Statements/Section3/Contours.lean#L43) | [`Borderline/AssemblyEquality.lean`](PlanarASD/Proofs/Borderline/AssemblyEquality.lean#L281) |
| Proposition 3.7 (i): bounds without loss | [`MotionSharp.Stmt`](PlanarASD/Statements/Section3/Motion.lean#L41) | [`Density/AssemblySharp.lean`](PlanarASD/Proofs/Density/AssemblySharp.lean#L186) |
| Proposition 3.7 (ii): the particle is not faster | [`MotionExit.Stmt`](PlanarASD/Statements/Section3/Motion.lean#L47) | [`Exits/AssemblyMotionExit.lean`](PlanarASD/Proofs/Exits/AssemblyMotionExit.lean#L154) |
| Proposition 3.7 (iii): the particle is not slower | [`MotionSpread.Stmt`](PlanarASD/Statements/Section3/Motion.lean#L58) | [`Exits/AssemblySpread.lean`](PlanarASD/Proofs/Exits/AssemblySpread.lean#L400) |
| Proposition 3.7 (iv): it does not come back | [`MotionOccupation.Stmt`](PlanarASD/Statements/Section3/Motion.lean#L68) | [`Exits/AssemblyOccupation.lean`](PlanarASD/Proofs/Exits/AssemblyOccupation.lean#L219) |

The [correspondence](docs/correspondence.md) lists every numbered result of the paper with its statements and proofs in Lean.

## How close it is to the paper

The theorems are those of the paper, and the proof has the same architecture: the same seven propositions, proved in the same order. Inside the proofs the Lean sometimes takes another way, mostly to avoid a tool which Mathlib does not have. The main examples:

- The diffusion is constructed from its resolvents in squares, and not as a limit of solutions of stochastic differential equations.
- The multiscale Poincaré inequality (Lemma 5.5) is proved without Fourier series, with slightly larger weights.
- Contours are treated as connected sets. Neither the Jordan curve theorem nor Sard's theorem nor the coarea formula is used.
- In the borderline case the analytic continuation to complex amplitudes is replaced by real power series.

The page [Differences from the paper](docs/differences.md) lists all major differences. It also lists what the paper says and the Lean does not contain; these points have to be regarded as not checked by Lean.

## What the theorems say

The page [The main theorems](docs/theorems.md) explains the formal statements in words, and the few places where a choice had to be made in reading the paper. The main ones:

- The stream function is any random continuous function, on any probability space, whose values are the integrals (1.4) of a white noise. Theorem A contains the statement that one exists.
- The exponent $\alpha$ is defined by its property: the crossing probabilities are comparable to $3^{-\alpha n}$. Theorem A says that there is such a number.
- The matrix $\mathsf C_\nu(S)$ is defined from the supremum (1.9), which is written as in the paper.
- The diffusion is a family of laws on the space of continuous paths with the Markov property and the generator (1.5). Theorems C and D contain its existence and its uniqueness for almost every stream function.
- The constants depend on $\varphi$, $\mu$, $\gamma$ and the powers $p$, $q$. They do not depend on the probability space, the stream function, $\nu$ or $t$.

## How it is checked

- **Build.** Lean checks every proof when the library is built.
- **Sources.** [`scripts/check-sources.py`](scripts/check-sources.py) checks that the code contains no `sorry`, no axiom and no option which bypasses the kernel.
- **Axioms.** [`scripts/check-axioms.py`](scripts/check-axioms.py) asks Lean for the axioms of each result of the table.
- **Comparator.** [`Comparator/Main/Challenge.lean`](Comparator/Main/Challenge.lean) states Theorems A, B, C and D and Corollary 1.1 in one file of about 490 lines. It imports only Mathlib and contains every definition which the statements need. Its one `sorry`, in place of the proof, is intentional. [`Solution.lean`](Comparator/Main/Solution.lean) proves the same statement from the library, with the help of [`SolutionBasic.lean`](Comparator/Main/SolutionBasic.lean). The program `lake comparator` checks that the two statements agree and that the proof uses only the standard axioms. Then it replays the proof in Lean's kernel and in two independent kernels, NanoDa and con-ron.

The workflows [Build and verify](https://github.com/scottnarmstrong/planar-superdiffusion/actions/workflows/build.yml) and [Comparator](https://github.com/scottnarmstrong/planar-superdiffusion/actions/workflows/comparator.yml) repeat these checks on GitHub.

**What no machine checks.** That the formal statements express the theorems of the paper is a matter of reading. AI agents who had not written the statements compared them with the paper, clause by clause. The Challenge file is made for readers who want to do this themselves.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The file `lean-toolchain` selects the version of Lean. Mathlib, [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining) and [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) are pinned to exact commits in `lakefile.lean`.

```bash
git clone https://github.com/scottnarmstrong/planar-superdiffusion && cd planar-superdiffusion/lean
lake exe cache get                  # Mathlib, already compiled
lake build PlanarASD Comparator
python3 scripts/check-sources.py
python3 scripts/check-axioms.py
scripts/verify-comparator.sh        # needs bubblewrap
```

## Organization

| | |
|---|---|
| [`PlanarASD/Defs`](PlanarASD/Defs) | definitions |
| [`PlanarASD/Statements`](PlanarASD/Statements) | the statements of the theorems, propositions and lemmas, as definitions `X.Stmt : Prop`, by section of the paper |
| [`PlanarASD/Proofs`](PlanarASD/Proofs) | their proofs, as theorems `X.proof : X.Stmt` |
| [`PlanarASD/Bridge`](PlanarASD/Bridge) | what is used from CoarseGraining |
| [`Comparator`](Comparator) | the independent statement and its proof from the library |
| [`docs`](docs) | documentation |
| [`scripts`](scripts) | the checks |

Many proofs are first given as `X.proof_of`, with the statements which they use as hypotheses. The files in `Proofs/Closing` insert the proofs of these hypotheses.

In the comments of the code, numbers such as Lemma 7.5, (7.20) or §7.5 are those of the paper. Names such as `u.beta`, `x.shells` or `l.selection` belong to steps inside a proof, to definitions and to results of the paper. The [correspondence](docs/correspondence.md) lists them.
