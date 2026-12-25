# Step 9. The theorems

[Overview](../README.md) · [← Step 8](8-particle.md)

Step 1 is a power law for the crossings, and Steps 2 to 8 are seven propositions. The theorems follow from them in a few pages.

![The seven propositions and the theorems](../figures/proof-map.svg)

*Each arrow means that a result is used in the proof of another one.*

**Theorem A.** The power law and the continuity of $\alpha$ are [Step 1](1-crossings.md), and $\alpha\lt1-\gamma$ is [Step 2](2-counting.md). Let $F=2\gamma-D=3\gamma+\alpha-2$. Then

- for $\gamma\leq\frac12$: $F\lt3\gamma+(1-\gamma)-2=2\gamma-1\leq0$;
- for $\gamma\geq\frac23$: $F \gt 3\gamma-2\geq0$.

Since $\alpha$ is continuous, $F$ has a first zero $\gamma_c$ between $\frac12$ and $\frac23$.

**Theorem B.** The lower bound $c(\nu)\geq c_0\nu^{-F/\gamma}$ is the wall of [Step 4](4-barrier.md). For the upper bound, suppose that $c(\nu)$ grows faster than $\nu^{-F/\gamma}$ by a power, or that it is unbounded and $F\lt0$. Then [Step 5](5-function-on-contours.md) gives a function on the contour lines which has too many derivatives for [Step 6](6-insertion.md). If $F=0$, then $c(\nu)$ is unbounded by [Step 7](7-borderline.md).

**Theorems C and D.** By scaling, the diffusivity at the length $R$ is $R^\gamma/c(\nu R^{-\gamma})$ for powers $R$ of three, and [Step 8](8-particle.md) turns this into statements on the particle. Two more arguments are needed for the path.

- *All large times.* The estimates of Step 8 hold at one time with a probability close to one. The probabilities of the exceptions at the times $2^k$ have a finite sum. Between these times, the upper bound follows from the largest distance up to the time $2^{k+1}$, and the lower bound from the estimate that the particle does not come back.
- *All starting points.* The law of the stream is the same around every point, so the result holds for almost every starting point. From an arbitrary point, the particle moves for one unit of time. Then its position has a density, and it is at a good point with probability one.

## Where to read more

- Paper: Section 3 contains the seven propositions and the deduction of the theorems.
- Lean: [`Statements/Main.lean`](../lean/PlanarASD/Statements/Main.lean) contains the theorems, [`Statements/Section3`](../lean/PlanarASD/Statements/Section3) the propositions. The page [Theorems](../lean/docs/theorems.md) explains the definitions.

---

[← Step 8](8-particle.md) · [Overview](../README.md)
