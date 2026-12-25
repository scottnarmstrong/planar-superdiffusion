# Step 1. Crossings of an annulus

[Overview](../README.md) · [← The two predictions](heuristics.md) · [Step 2 →](2-counting.md)

**In the argument** both signs of the landscape reach from a disk of radius $r$ to the distance one with probability $r^\alpha$. This step proves that there is such an exponent, and that it depends continuously on $\gamma$.

![Two landscapes, one in which both signs cross an annulus and one in which only one does](../figures/crossing.png)

*The height at the center is zero. The regions which are connected to the inner circle are shown in strong colors. Left: both signs reach the outer circle, and a contour line runs between them. Right: only the blue one does.*

Let $p_n$ be the probability that both signs cross the annulus between the radii $1$ and $3^n$. We want to show that $p_{m+n}\asymp p_mp_n$, since a power law follows from this.

## What is hard

**Nothing is independent.** Cut the annulus into two. Crossing the large one means crossing both parts and joining the paths. But both parts see the same large scales of the landscape. The correlation of two annuli decreases exponentially in the number of scales between them. Unfortunately the probabilities $p_n$ are exponentially small too, so that an error which is small compared with one is useless. It must be small compared with $p_mp_n$.

**The usual tools are missing.** In percolation one uses that two increasing events help each other, and that rectangles are crossed with a probability which is not small (the theorem of [Russo](https://doi.org/10.1007/BF00535274) and of [Seymour and Welsh](https://doi.org/10.1016/S0167-5060(08)70509-0)). Our event concerns both signs, so it is not monotone, and for $\gamma \gt \frac12$ the landscape can be negatively correlated at opposite points. We use neither tool.

## What the paper does

**Compare with a ratio.** Suppose that the first annulus is crossed. How much more likely can this make an event near its outer end? By at most a ratio such as $p_{m-i}/p_m$, if we look $i$ scales into the annulus. If these ratios grow at most exponentially, then the decay of correlations wins, and the crossings of the two annuli are independent up to a constant factor.

**Bound the ratio at good places.** To bound the ratio we must prolong a crossing at a bounded cost for each scale. But for this we have to know the landscape at its end, for which we wanted to use the ratio. To break this circular argument, we look only at those $m$ for which $e^{Am}p_m$ is larger than for all smaller indices, with a large constant $A$. There the ratio is bounded by definition. From such an index
the crossing can be prolonged at a cost which does not depend on $A$, after an initial cost which does. If $A$ is larger than the cost for each scale, then the next good index is at a bounded distance. So all indices are close to good ones.

**Long excursions are deep.** To prolong a crossing on positive heights, its end must not lie in a thin passage where the height is almost zero. This follows from a statement about *all heights at once*: with high probability, every long component of $\lbrace \psi \gt h\rbrace$, for every $h$, contains a point at which $\psi-h$ is not small. The proof shifts the landscape up or down in $2n$ parallel strips, independently, by one of $M$ amounts in each strip. If a component stays shallow for two
different combinations of the shifts, then we can follow it from the left and from the right. This leaves only about $M^n$ of the $M^{2n}$ combinations.

**Join in the plane.** The crossings of two annuli, with a gap of fixed size between them, have to be joined with the right signs. Two pairs of points on two concentric circles can be connected by two disjoint curves which wind around the annulus, and we raise the landscape along one curve and lower it along the other. This costs only a constant factor in the probability.

## Where to read more

- Paper: Subsection 2.7 for the idea, Section 4 for the Gaussian field, Section 6 for the proof. The power law is Proposition 6.1, and the statement on long excursions is Proposition 6.2.
- Lean: [`Statements/Crossings`](../lean/PlanarASD/Statements/Crossings), with [`Depth.lean`](../lean/PlanarASD/Statements/Crossings/Depth.lean), [`Compare.lean`](../lean/PlanarASD/Statements/Crossings/Compare.lean), [`Ratio.lean`](../lean/PlanarASD/Statements/Crossings/Ratio.lean) and [`Power.lean`](../lean/PlanarASD/Statements/Crossings/Power.lean).
- Crossings of fields with decaying and mostly positive correlations: [Beffara and Gayet 2017](https://doi.org/10.1007/s10240-017-0093-0), [Rivera and Vanneuville 2019](https://doi.org/10.1214/18-AIHP931), [Muirhead, Rivera and Vanneuville 2023](https://doi.org/10.1214/23-AOP1633).

---

[← The two predictions](heuristics.md) · [Overview](../README.md) · [Step 2 →](2-counting.md)
