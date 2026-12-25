# Step 3. The coarse-grained inverse

[Overview](../README.md) · [← Step 2](2-counting.md) · [Step 4 →](4-barrier.md)

**In the argument** we spoke of the effective diffusivity in a square. This step says what it is, and why its mean controls everything.

![Solutions with the same boundary values for three molecular diffusivities](../figures/solution.png)

*Solutions of the equation with the same boundary values in the same flow (γ = 1/2), with some of their level curves. For a large molecular diffusivity the solution is almost a linear function. For a small one it is almost constant on large regions, and it changes across a few contour lines.*

## What is hard

The equation is $\nabla\cdot((\nu\mathrm I+\psi J)\nabla u)=0$, where $J$ is the rotation by a quarter turn. The stream function $\psi$ appears only in the antisymmetric part, so it drops out of the energy identity, and all we have is the tiny ellipticity $\nu$. Every constant in the classical theory of elliptic equations depends on the ratio of $\psi$ to $\nu$ and is useless as $\nu\to0$. Also, we cannot assume that the effective diffusivity
is of any particular size, since this is what we want to prove.

## What the paper does

**The matrix.** For a square $S$ let $\mathsf C_\nu(S)$ be the symmetric matrix with

$$e\cdot\mathsf C_\nu(S) e=\sup\Big\lbrace 2e\cdot\text{mean}_S\nabla u-\nu \text{mean}_S|\nabla u|^2\Big\rbrace$$

for all vectors $e$, where the supremum is over all solutions in $S$, with any boundary values. Without a flow it is $\nu^{-1}\mathrm I$. It is the inverse of an effective diffusivity, and we write $c(\nu)$ for half of its mean trace in a square of side one. By scaling, a square whose side $R$ is a power of three has the effective diffusivity $R^\gamma/c(\nu R^{-\gamma})$.

**One matrix controls all solutions.** By definition, every solution $u$ in $S$ satisfies

$$|\text{mean}_S\nabla u|^2\leq|\mathsf C_\nu(S)|\cdot\nu \text{mean}_S|\nabla u|^2 .$$

If we use this in all small squares at the same time, then we obtain a bound for $u$ in a space of functions with a fractional number of derivatives. The number of derivatives depends only on how the matrices of small squares grow, and not on $\nu$.

**The mean controls all moments.** The matrix of a large square is at most the average of those of its parts. If the matrix of a square is much larger than its mean, then either many of the parts are bad, or a few parts are extremely bad. The first is unlikely, because the parts are nearly independent. In the second case the average divides the few bad terms by the number of the parts, $l^{-2}$ if they have side $l$, while
a typical matrix grows only like $l^{-2\gamma}$. Since $\gamma\lt1$, averaging wins. So

$$\mathbb E\big[|\mathsf C_\nu(S)|^q\big]^{1/q}\leq C_q c(\nu)\qquad\text{for every }q ,$$

for squares of side one, with constants which do not depend on $\nu$. *Nothing is assumed about the size of* $c(\nu)$. This matters, because the bound is used to show that $c(\nu)$ is not too large.

**A variational formula.** The supremum over solutions can be replaced by a supremum over all functions, if the violation of the equation is penalized. From this formula one reads off that the matrix does not change if $\psi$ is replaced by $-\psi$, and how it depends on $\nu$. It also shows that every wall gives a lower bound for $c(\nu)$, which is used in [Step 4](4-barrier.md).

## Compared with the renormalization group

In [our earlier paper](https://arxiv.org/abs/2601.22142) these matrices are followed from scale to scale, as in the renormalization group, and one computes the diffusivity. For this each scale must change it only a little, so $\gamma$ has to be small. Here we do not follow it. We use the matrices only to transport information between scales, and find the exponent by a contradiction in [Step 5](5-function-on-contours.md) and [Step 6](6-insertion.md).

## Where to read more

- Paper: Subsection 2.1 for the idea, Section 5 for the proofs. The bound for the moments is Proposition 3.1.
- Lean: [`Defs/Inverse.lean`](../lean/PlanarASD/Defs/Inverse.lean), [`Statements/Section3/Moments.lean`](../lean/PlanarASD/Statements/Section3/Moments.lean), [`Statements/Inverse`](../lean/PlanarASD/Statements/Inverse).
- The theory of these matrices: S. Armstrong and T. Kuusi, *Elliptic homogenization from qualitative to quantitative* ([arXiv:2210.06488](https://arxiv.org/abs/2210.06488)) and *Renormalization group and elliptic homogenization in high contrast* ([Invent. Math. 2025](https://doi.org/10.1007/s00222-025-01370-9)).

---

[← Step 2](2-counting.md) · [Overview](../README.md) · [Step 4 →](4-barrier.md)
