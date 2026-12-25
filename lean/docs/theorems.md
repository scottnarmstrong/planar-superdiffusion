# The main theorems in Lean

[Lean formalization](../README.md)

The Lean text is in [`Statements/Main.lean`](../PlanarASD/Statements/Main.lean), with the definitions in [`Defs/`](../PlanarASD/Defs) `Basic`, `Field`, `Crossing`, `Contour`, `Inverse`, `Particle` and `Motion`. These files import Mathlib only. The same text is in one file in [`Comparator/Main/Challenge.lean`](../Comparator/Main/Challenge.lean).

**The parameters.** `φ` is a smooth radial function on the plane with compact support and nonzero integral, `μ` a finite nonzero measure on [1/3, 1], and `γ` a number between 0 and 1. All theorems hold for all of them.

**The stream function** (`IsStream φ μ γ P ψ`). On any probability space, `ψ` is a random continuous function whose value at each point is almost surely the integral in (1.4), for one white noise. `EveryStream φ μ γ` means: for every such `ψ`, on every probability space.

**The exponent** `α` (`IsCrossingExponent`). A property and not a definition: `α` is an exponent for the crossing probabilities if (1.6) holds with some constant. Theorem A says that there is one, and then it is unique. `ForExponents` means: for all `φ`, `μ`, `γ` and the exponent `α`. In Lean `excess γ α` is F = 3γ + α − 2, and D is written 2 − γ − α.

**Constants.** A constant which is chosen before `EveryStream` depends only on `φ`, `μ`, `γ` and on the parameters which come before it. It does not depend on the probability space, the stream, ν or t.

## The statements

**Theorem A** (`TheoremA.Stmt`).
- For every γ there is a stream function. So the other theorems are not empty.
- There is a function α, continuous on (0, 1), such that for every γ: 0 < α(γ) < 1 − γ; α(γ) is the exponent of the crossing probabilities; F < 0 if γ ≤ 1/2, and F > 0 if γ ≥ 2/3.
- There is γ_c between 1/2 and 2/3 with F(γ_c) = 0, and F < 0 on (0, γ_c).

**Corollary 1.1** (`ContourDimension.Stmt`). Almost surely, every connected component of every level set of ψ is bounded and has upper box dimension at most D, and for one of them the lower box dimension is at least D. One null set serves all heights.

**Theorem B** (`TheoremB.Stmt`). With c(ν) as in (1.10) (`meanInv`):
- there is c₀ > 0, chosen before the stream, with c(ν) ≥ c₀ ν^{−F/γ} for 0 < ν ≤ 1;
- the expectation in (1.10) exists for every ν > 0;
- log c(ν) / log(1/ν) → max(F, 0)/γ as ν → 0;
- c is bounded on (0, 1] if and only if F < 0.

**Theorem C** (`TheoremC.Stmt`). Let ν > 0 and z = 2 − γ + max(F, 0). For almost every stream there is exactly one diffusion, and for it
- log |X_t − x| / log t → 1/z almost surely, for every starting point x;
- the four quantities (1.15) are t^{1/z + o(1)}, for every p > 0: for every ε > 0 they lie between t^{1/z − ε} and t^{1/z + ε} for all large t. The null set does not depend on x or p.

**Theorem D** (`TheoremD.Stmt`). Let F < 0.
- For almost every stream there is exactly one diffusion for every ν > 0.
- For p, q > 0 there is C, chosen before the stream, such that for all ν > 0 and t ≥ ν^{(2−γ)/γ} there is a random variable A ≥ 1 with 𝔼[A^q] ≤ C and the bounds (1.16).
- The averaged second moment is between C⁻¹ t^{2/(2−γ)} and C t^{2/(2−γ)}. That it is well defined is part of the statement.

## Two definitions which are not the obvious ones

**The coarse-grained inverse.** `responseForm` is the supremum (1.9), literally, for one vector e. The matrix `coarseInv` is defined from these numbers by polarization. That it has the form (1.9) for every e is a theorem of its own (`CoarseInvForm`).

**The particle.** `IsDiffusion ν ψ P` describes a family of laws P x, for x in the plane, on the space of continuous paths, by these properties:
- P x is a probability measure, and the paths start at x;
- the Markov property at fixed times;
- in every open square, the Laplace transform in time of the particle, killed when it leaves the square, solves the Dirichlet problem for the operator (1.5).

This is Definition 12.1 of the paper, written with Laplace transforms. The theorem `GeneratorTimeForm` says that the two forms are equivalent, `DiffusionExistsUnique` that there is exactly one such family for almost every stream and that it has the strong Markov property, and `DiffusionSmooth` that for a stream function with continuous first derivatives and |ψ(x)| ≤ M(1 + |x|)^β for some β < 1, the particle has the generator of the stochastic differential equation (1.1): for every test function φ, the expectation of φ at the position of the particle changes at the rate given by the expectation of νΔφ + 𝐟·∇φ.

## Choices of reading

| | The paper | The Lean | Effect |
|---|---|---|---|
| 1 | Independent white noises, one for each scale (§1.1) | One Gaussian family indexed by the square integrable functions on ℤ × [1/3, 1] × ℝ² | The same object. The noises of the scales are its parts, and their independence is a consequence |
| 2 | The process is unique, and it does not explode (§1.1) | The laws live on paths which are defined for all times, and uniqueness holds among these | Processes which could explode are not compared. The process of the theorem exists for all times |
| 3 | Theorem D: for every q < ∞ | for every q > 0 | The bound is trivial for q ≤ 0 |
| 4 | "For almost every ψ and every x" (Theorem C) | The null set depends on ν and on nothing else | As in the paper |
| 5 | Existence of the stream function (§1.1) | Part of Theorem A | The theorem says more |
| 6 | Finiteness of the expectations | Theorem B contains that the integral exists. In Theorems C and D the moments have values in [0, ∞], and the bounds contain that they are finite | The theorems say more |
