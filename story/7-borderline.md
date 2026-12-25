# Step 7. The borderline case

[Overview](../README.md) · [← Step 6](6-insertion.md) · [Step 8 →](8-particle.md)

**In the argument** the wall costs $r^{2\gamma-D}$. At the critical point $2\gamma=D$ this is of order one for all $r$, and we learn nothing. This step shows that the effective diffusivity nevertheless has no positive lower bound as $\nu\to0$. So Theorem B is an equivalence: the diffusivity survives if *and only if* $2\gamma\lt D$.

## What is hard

There is no small quantity. All powers of $r$ cancel, and what we look for could be as small as a logarithm, or smaller. We have to show that the true solution is much better than the wall, although we do not know a better wall.

## What the paper does

**Compare the solution with the wall.** Let $u$ be the solution with the same boundary values as the wall $V$. An exact identity bounds the energy of $u$ by the cost of $V$ times the *fraction* of the energy of $u$ which lies in the region where $V$ varies. This region lies near long contour lines. So it suffices to show that $u$ has only a small fraction of its energy near long contour lines, if $c(\nu)$ is bounded.

**How to escape from a long contour line.** If the values of the stream function on one circle around a point $x$ are all smaller than those on another one, then no contour line meets both circles, and a long contour line cannot come close to $x$. We call $x$ *separated* at the scale $l$ if this is the case for two circles of a size of order $l$. Every scale between $\nu^{1/\gamma}$ and one offers a chance.

![A point which is not separated, and the same point after a bump was added in a ring](../figures/separated.png)

*Left: the values of the stream function on the two circles overlap, and a contour line can pass close to the center. Right: a smooth bump was added in a ring. Now all values on the outer circle (orange) are larger than those on the inner one (blue).*

**A little is lost at each scale.** We can separate a point by hand: add a smooth bump to the stream function in a ring around $x$. If the sign of the bump is right, then this costs only a bounded factor in the probability. How does the energy of $u$ near $x$ react? The solution is an analytic function of the amplitude of the bump, with bounds which do not depend on $\nu$, because $c(\nu)$ is bounded. An analytic function which is one at zero cannot be small for all amplitudes in an interval. So a fixed part of
the energy survives, on average over the amplitudes. Read backwards, this says that at each scale a fixed part of the energy near points which are not yet separated becomes separated, up to a small error.

**Sum over the scales.** The energies which become separated at different scales add up to at most the total energy. But the number $n$ of scales tends to infinity as $\nu\to0$. So the fraction which is left after $n$ scales is on average at most

$$C\tau+\frac{C_\tau}n$$

for every small $\tau$, up to an exponentially small term. It tends to zero, and then the energy of $u$ tends to zero in probability. This contradicts that $c(\nu)$ is bounded.

The argument is by contradiction. So it shows only that the diffusivity comes arbitrarily close to zero for some small $\nu$. We do not know if it tends to zero, and at which rate.

## Where to read more

- Paper: Subsection 2.5 for the idea, Section 11 for the proof. The result is Proposition 3.6.
- Lean: [`Statements/Borderline`](../lean/PlanarASD/Statements/Borderline). [`Amplitude.lean`](../lean/PlanarASD/Statements/Borderline/Amplitude.lean) contains the expansion in the amplitude. The paper uses complex amplitudes there, and the Lean uses power series of real ones.

---

[← Step 6](6-insertion.md) · [Overview](../README.md) · [Step 8 →](8-particle.md)
