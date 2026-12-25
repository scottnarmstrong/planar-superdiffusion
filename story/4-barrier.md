# Step 4. The barrier

[Overview](../README.md) · [← Step 3](3-coarse-grained-inverse.md) · [Step 5 →](5-function-on-contours.md)

**In the argument** we built a wall from contour lines and computed what it costs. This step builds it, and proves that the effective diffusivity is at most $C\nu^{F/\gamma}$, where $F=2\gamma-D$.

![A barrier made of contour lines](../figures/flood.png)

*Left: a ring, between the dotted circles, in which the stream function increases from the inside (blue) to the outside (orange). The shores of a flood from outside, at different water levels, are drawn in red. Right: a function which is constant on these shores.*

## What is hard

We need a function on the plane which is one inside a ring, zero outside, and constant on contour lines. So we need, for every height in an interval, *one* contour line which goes around the ring, and these lines should be nested. A level set can be very complicated, and it is not clear which part of it to choose. Then the function has to be smoothed at the length $r$ without losing the relation to the contour lines, and its cost has
to be compared with a number of squares which we can count.

## What the paper does

**A flood.** Suppose that $\psi\leq-1$ on the inner circle of the ring and $\psi\geq1$ on the outer one. We think of $-\psi$ as the height of the land and of the outside as the sea, and let the water rise. When it stands at the height $-h$, it covers the points of the ring which are connected to the sea through $\lbrace \psi\geq h\rbrace$. The shore $\Gamma_h$ between this region and the inner disk is connected, $\psi=h$ on it, and it goes around the ring. For
different heights the shores are nested.

**The function.** For a point $x$ of the ring let $P(x)$ be the largest $h$ for which the flood reaches $x$. The function $V$ is a function of $P$, smoothed at a length $r$, a power of three with $r^\gamma\approx\nu$. Where $V$ is not locally constant, a shore passes within the distance $r$, and this is a long contour line.

**The cost.** The flow does not change a function of $\psi$, and $V$ is almost of this kind. We compare its flux $\psi J\nabla V$ with a vector field $q$ which is free of divergence. The total cost is

$$\int\Big(\nu|\nabla V|^2+\nu^{-1}|q-\psi J\nabla V|^2\Big) .$$

Only squares which are visited by long contour lines contribute. For the band of heights between $h$ and $h+r^\gamma$ their number is on average at most $Cr^{-D}$ by [Step 2](2-counting.md), and the sum over the bands is $Cr^{2\gamma-D}$. There is no loss of a small power in this bound, because the first moment of the count has none.

**The conclusion.** By the variational formula of [Step 3](3-coarse-grained-inverse.md) every such pair $(V,q)$ gives a lower bound for the coarse-grained inverse. We apply it in a square of side one whose center lies on the ring, where $V$ falls from one to zero. This gives $c(\nu)\geq c_0\nu^{-F/\gamma}$, for all $\gamma$. If $F \gt 0$, then the effective diffusivity tends to zero.

The same wall is used again in [Step 7](7-borderline.md), and around the particle in [Step 8](8-particle.md). There one also needs to know that its cost is not concentrated in a few small squares.

## Where to read more

- Paper: Subsection 2.5 for the idea, Section 8 for the proof. The barrier is Proposition 3.3.
- Lean: [`Defs/Flood.lean`](../lean/PlanarASD/Defs/Flood.lean) and [`Statements/Barrier/Flood.lean`](../lean/PlanarASD/Statements/Barrier/Flood.lean) for the flood, [`Statements/Section3/Barrier.lean`](../lean/PlanarASD/Statements/Section3/Barrier.lean) for the barrier.

---

[← Step 3](3-coarse-grained-inverse.md) · [Overview](../README.md) · [Step 5 →](5-function-on-contours.md)
