# Step 8. The particle

[Overview](../README.md) · [← Step 7](7-borderline.md) · [Step 9 →](9-theorems.md)

**In the argument** the particle needs the time $R^z$ for the distance $R$, because the diffusivity at the length $R$ is $R^{2-z}$. This step proves it, for a given stream and for a single path.

![Many particles which start at the same point](../figures/cloud.png)

*Five thousand particles (black) which start at the red point, at three times. Top: γ = 0.3, the particles spread in all directions. Bottom: γ = 0.9, with the same noise. The particles run along the contour lines, and the regions on both sides stay empty. The two rows have different units of time, so the shapes can be compared but not the sizes.*

## What is hard

The effective diffusivity describes averages over squares. The particle starts from one point, and a point can be a bad place. Three things could go wrong: the particle leaves a region much earlier than expected, it stays concentrated in a small set, or it comes back. If the first law holds, then the coarse-grained matrices are bounded and one can hope for sharp estimates. If contour lines dominate, then the matrices contain
a large factor $H$, a power of $1/\nu$. Every estimate which loses $H$ even once gives the wrong exponent.

Also, the velocity is a distribution. The process has to be constructed first, from its generator.

## What the paper does

**The particle spreads.** The coarse-grained inverse gives a Poincaré inequality for each small square: a solution varies little on the square, compared with its dissipation and its source. The time $T_l$ which appears in it is the time that the particle should need to cross a square of side $l$. Let the particle run for a random time with an exponential law. Then its density solves an elliptic equation, and the inequality says that the density is almost constant on all squares with $T_l$ much smaller than the mean time. We do this for a sequence of random times
which increase geometrically, as in [Nash's proof](https://doi.org/10.2307/2372841) of the bounds for the heat kernel. So the density has a small norm in $L^2$. If $2\gamma\geq D$, we use the same inequality for the density at fixed times, before the particle leaves a large square.

**It does not leave too early, first law.** If $c(\nu)$ is bounded, this is an energy estimate for the exit time. The stream enters only where a cutoff function varies, and there the contributions of the scales $l$ form a convergent series.

**It does not leave too early, second law.** Now this estimate loses the factor $H$. But the walls of [Step 4](4-barrier.md) are strong, and we surround the particle by them. The cost of the wall is $H^{-1}$ in total. This is not enough, since the particle might spend its time exactly in the expensive places. On a square of side $l$ the fluctuation of a solution is controlled by $H$ times a power of $l$, and the cost of the wall by $H^{-1}$ times a power of $l$. *The factors* $H$ *cancel*, and
what remains is $l^{\beta-\gamma+F}$, with $\beta$ as close to $\gamma$ as we want. The sum over the small scales is finite because $F \gt 0$. So the wall is effective for the same reason for which the diffusivity vanishes.

A given ring carries such a wall only with some probability. Between the radii $R$ and $R^{1+\theta}$ there are $\theta\log R$ rings of increasing size, and for large $R$ at least one of them carries a wall.

**It does not come back.** The mean time which the particle spends in a disk of radius $d$ after the time $T$ is at most $d^2T^{1-2/z}$, up to small powers, and $z\lt2$. After a visit the particle stays near the disk for a time of order $d^z$, with a probability of at least $\frac12$. So between the times $T$ and $2T$ a visit to a disk which is smaller than $T^{1/z}$ by a small power is unlikely, and the sum of these probabilities over $T=2^k$ is finite. This gives the almost sure statement of Theorem C.

## Where to read more

- Paper: Subsection 2.6 for the idea, Section 12 for the construction of the process and for Theorem D, Section 13 for the case $F\geq0$. The result is Proposition 3.7.
- Lean: [`Statements/Section3/Motion.lean`](../lean/PlanarASD/Statements/Section3/Motion.lean), [`Statements/Density`](../lean/PlanarASD/Statements/Density), [`Statements/Exits`](../lean/PlanarASD/Statements/Exits). The process is constructed in [`Statements/Background/Process`](../lean/PlanarASD/Statements/Background/Process).

---

[← Step 7](7-borderline.md) · [Overview](../README.md) · [Step 9 →](9-theorems.md)
