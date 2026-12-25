# Step 5. A function on the contour lines

[Overview](../README.md) · [← Step 4](4-barrier.md) · [Step 6 →](6-insertion.md)

**In the argument** we tried one wall. Could there be a better one? Suppose that there is, along a sequence $\nu\to0$. This step shows what remains of it in the limit: a function $U$ in a rectangle, which is not constant, is constant on every contour line in the rectangle, and has more derivatives than one would expect.

![A landscape and a solution for a small molecular diffusivity](../figures/carried.png)

*Left: a landscape with γ = 0.8. Right: a solution for a small molecular diffusivity, with some of its level curves. They follow the contour lines of the landscape.*

## What is hard

By [Step 3](3-coarse-grained-inverse.md) there are solutions $u_j$ with a slope of order one, whose dissipation tends to zero, and which are bounded in the Sobolev space $H^s$ for every $s$ less than $1-\gamma/2$. So a subsequence converges to a function $U$. Formally it solves $\mathbf f\cdot\nabla U=0$, and this seems to say that $U$ is constant on contour lines.

But this conclusion is wrong in general. The velocity $\mathbf f$ is the derivative of a rough function, and $U$ has less than one derivative. There is no chain rule in this situation. Worse, a contour line has area zero, and a function in $H^s$ is only defined up to sets of area zero. It is not clear what it means that $U$ is constant on a contour line.

## What the paper does

**A second function.** In the plane every solution has a partner. The flux of $u$ is free of divergence, so there is a function $v$ with

$$\nabla v=\psi \nabla u-\nu J\nabla u .$$

Walk along a level curve of $u$. Then only the last term contributes, and in total it is as small as the dissipation. So $v$ is almost constant on most level curves of $u$. Now step from one level curve to the next, from the level $t$ to $t+dt$, at a place where the stream function has the value $h$. Then $v$ changes by $h dt$.

**Level curves cannot change their height.** Suppose that many neighboring level curves of $u$ pass both through a small square where $\psi$ is close to $h$ and through another one where $\psi$ is close to $h'$. The change of $v$ from one curve to the next is $h dt$ in one place and $h' dt$ in the other. But $v$ is almost constant on the curves, so both must agree. Hence there are few such curves if $h\neq h'$: *most level curves of* $u$ *stay in a thin band around one
height of* $\psi$.

**The converse.** This says that level curves of $u$ are almost contour lines. We need the opposite: $u$ is almost constant on every contour line. Suppose that $u$ takes an interval of values on a connected set where $\psi$ is close to $h$. By the maximum principle the level curves through these points do not close up, so they are long, and they stay in the band around $h$. By [Step 2](2-counting.md) the *long* connected pieces of the band visit only $r^{-D}$ squares, which have the total area $r^{2-D}=r^{\gamma+\alpha}$.
A function in $H^s$ takes few values on a set of so small an area. If we measure along lines, the values which remain form a set of the size

$$r^{s-1} \big(r^{\gamma+\alpha}\big)^{1/2} .$$

For $s$ close to $1-\gamma/2$ the exponent is close to $\alpha/2 \gt 0$, and so this tends to zero.

**Where the rarity of long contour lines is used.** All points at which $\psi$ is within $r^\gamma$ of a typical height $h$ have the area $r^\gamma$. If we knew only this, then the exponent would be slightly less than zero, and the argument would fail. It is saved by the fact that long contour lines are rare, $\alpha \gt 0$.

**The result.** If $\nu^bc(\nu)$ is unbounded as $\nu\to0$ for some $0\leq b\lt1$, then with positive probability there is a nonconstant function $U$ in a rectangle, in $H^s$ for all $s\lt1-\frac12\gamma(1-b)$, such that $|U(x)-U(y)|$ is at most a power of the oscillation of $\psi$ on any connected set which contains $x$ and $y$. Such a function is continuous and constant on contour lines. We say that it is *carried by the contours*.

## Where to read more

- Paper: Subsections 2.1 and 2.3 for the idea, Section 9 for the proof. The result is Proposition 3.4.
- Lean: [`Statements/Section3/Contours.lean`](../lean/PlanarASD/Statements/Section3/Contours.lean), [`Defs/Carried.lean`](../lean/PlanarASD/Defs/Carried.lean), [`Statements/Contours`](../lean/PlanarASD/Statements/Contours).

---

[← Step 4](4-barrier.md) · [Overview](../README.md) · [Step 6 →](6-insertion.md)
