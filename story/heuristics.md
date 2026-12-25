# The two predictions

[Overview](../README.md) · [Step 1 →](1-crossings.md)

This page derives the two laws for the motion of the particle, without proofs. We write $\approx$ if two sides agree up to constants.

## The first law: eddies

At the length $r$ the stream function varies by $r^\gamma$. So the eddies of this size have the velocity $r^\gamma/r=r^{\gamma-1}$. For small $r$ this is large, and the velocity is not even a function. In the time in which it crosses an eddy, the particle forgets where it came from, and on larger scales it makes steps of the length $r$ with the velocity $r^{\gamma-1}$. This gives
the diffusivity

$$r\cdot r^{\gamma-1}=r^\gamma ,$$

which is larger than the molecular diffusivity $\nu$ if $r\gg\nu^{1/\gamma}$. The largest eddies which the particle has seen matter most. If it has travelled the distance $R$, then its diffusivity is of order $R^\gamma$, and it has needed the time

$$T\approx\frac{R^2}{R^\gamma}=R^{2-\gamma} ,\qquad\text{that is,}\qquad R\approx T^{1/(2-\gamma)} .$$

The weak point is the sentence "the particle forgets where it came from". A particle on a contour line which closes up after a short distance goes around in a circle. It only leaves the circle by diffusion.

## How rough are the contour lines?

Walk from a point $x$ along positive heights, relative to the height of $x$, and also along negative heights. Both walks reach the distance $1$ from a small disk of radius $r$ around $x$ with a probability of order $r^\alpha$. This defines $\alpha$. If both walks succeed, then a contour line leads from the small disk to the distance one, since something must separate the two walks.

Now fix a height $h$, and count the squares of side $r$ which a contour line of diameter one at this height visits. The height of the square must match $h$ up to $r^\gamma$, and both walks must succeed. So the number is

$$r^{-2}\cdot r^\gamma\cdot r^\alpha=r^{-D} ,\qquad D=2-\gamma-\alpha .$$

The set of all points at the height $h$ is larger. It has the dimension $2-\gamma$. But most of its squares meet only short contour lines, and these play no role in the argument.

The bounds $0\lt\alpha\lt1-\gamma$ mean $1\lt D\lt2-\gamma$: the contour lines are rougher than smooth curves, and long contour lines are rare among all contour lines.

## How good is a wall?

A *wall* is a function $V$ which is one near the starting point, zero far away, and constant on contour lines. The flow does not change such a function. If it dissipates little, then the particle crosses the ring between the two regions slowly.

We use the contour lines at all heights in an interval of length one, and let $V$ change by $r^\gamma$ over each band of heights of width $r^\gamma$. A band visits $r^{-D}$ squares of side $r$, and there $V$ has a gradient of order $r^\gamma/r$. There are $r^{-\gamma}$ bands, so

$$\nu\int|\nabla V|^2\approx\nu\cdot r^{-\gamma}\cdot r^{-D}\cdot r^2\cdot\Big(\frac{r^\gamma}r\Big)^2=\nu r^{\gamma-D} .$$

Since $D \gt 1 \gt \gamma$, it is best to take $r$ as large as possible. What limits $r$? On distances shorter than $r$, the function $V$ is not constant on contour lines, so it is not transported exactly by the flow. The error is a flux of the size (variation of $\psi$ over the length $r$) times $|\nabla V|$. The [variational formula](3-coarse-grained-inverse.md) for the effective diffusivity says what we pay for it: $\nu^{-1}$ times the square of this flux, that is

$$\frac1\nu\int\big(r^\gamma|\nabla V|\big)^2=\Big(\frac{r^\gamma}\nu\Big)^2 \nu\int|\nabla V|^2 .$$

So it is not larger than the dissipation if $r^\gamma\leq\nu$. With $r^\gamma=\nu$ the cost is

$$\nu^{1+(\gamma-D)/\gamma}=\nu^{(2\gamma-D)/\gamma}=r^F ,\qquad F=2\gamma-D .$$

## The second law

If $F\lt0$, then our walls do not help, and the first law holds. If $F \gt 0$, then the wall at the length $R$ has the cost $R^{-F}$, in the units of the length $R$ and up to a constant which depends on $\nu$. The diffusivity is $R^{\gamma-F}$ in place of $R^\gamma$, and

$$T\approx R^{2-\gamma+F}=R^{2+\gamma-D} .$$

This is the law of [Isichenko and Kalda](https://doi.org/10.1007/BF02429846). With $z=2-\gamma+\max(F,0)$ both cases have the form $R\approx T^{1/z}$.

Since $D=2-\gamma-\alpha$, we have $z=2\gamma+\alpha$ if $F \gt 0$, and the bounds on $\alpha$ give

$$\frac1{1+\gamma}\lt\frac1z\lt\frac1{2\gamma} .$$

Both sides tend to $\frac12$ as $\gamma\to1$. The contour lines of a landscape with $\gamma$ close to one have a dimension close to one, and walls along them cost almost nothing.

## What is the dimension?

No proof of a formula for $D$ is known. There are predictions, and simulations of similar surfaces.

| Source | Dimension of a contour line | Transition $2\gamma=D$ at |
|---|---|---|
| [Isichenko and Kalda 1991](https://doi.org/10.1007/BF01238814), a heuristic argument | $(10-3\gamma)/7$ | $\gamma=10/17\approx0.588$ |
| [Kondev and Henley 1995](https://doi.org/10.1103/PhysRevLett.74.4580), scaling arguments | $(3-\gamma)/2$ | $\gamma=3/5$ |
| [Mandre and Kalda 2011](https://doi.org/10.1140/epjb/e2011-20386-4), simulations of a surface which is not Gaussian | $1.2820\pm0.0008$ at $\gamma=\frac12$ | $\gamma\approx0.61$, interpolated |
| our bounds | between $1$ and $2-\gamma$ | between $1/2$ and $2/3$ |

The criterion $2\gamma=D$ and the formula for the exponent do not depend on the value of $D$, and they are what we prove.

## A typical stream, and the average over all streams

Theorem C describes the particle in almost every stream. The average over the streams can behave differently. [Komorowski and Olla 2002](https://doi.org/10.1023/A:1015734109076) proved a lower bound for the time average of the second moment, averaged also over the streams, in a model with the same behavior at large scales. For $\gamma$ close to one this bound is larger than what Theorem C gives for a typical stream.

There is no contradiction. The probability that a contour line of diameter $R$ passes close to the starting point decreases only like a power of $R$. In such a stream we expect that the particle can follow the line over the distance $R$ in a short time. For almost every stream this does not happen at large scales, but these rare streams can contribute much to the average. [Isichenko](https://doi.org/10.1103/RevModPhys.64.961) already remarked that the second law
describes a typical starting point, and that averages are dominated by rare long streamlines.

If $2\gamma\lt D$, then there is no such difference: by Theorem D the averaged second moment has the exponent $2/(2-\gamma)$, twice that of the displacement in a typical stream.

---

[Overview](../README.md) · [Step 1 →](1-crossings.md)
