# Step 2. Counting squares

[Overview](../README.md) · [← Step 1](1-crossings.md) · [Step 3 →](3-coarse-grained-inverse.md)

**In the argument** the long contour lines at one height visit $r^{-D}$ squares of side $r$, with $D=2-\gamma-\alpha$. This step makes the count precise, proves the Corollary on the box dimension, and shows that $D \gt 1$.

![The squares which meet a long contour line, for three sizes of the squares](../figures/boxes.png)

*Contour lines of one landscape with γ = 1/2, all at the same height. The colored squares meet a long one (blue), which spans at least 0.3 in one direction; the short ones (gray) are ignored. If the side of the squares is divided by 3, then their number grows by a factor of about 4. For a smooth curve it would be 3.*

## What is hard

![The number of visited squares as a function of the height](../figures/heights.svg)

*The number of squares of side 1/81 at 240 heights, for the same landscape. It changes with the height, and it jumps where contour lines merge or split.*

The mean number of squares at a height which is chosen at random follows from [Step 1](1-crossings.md). But the later steps need more.

- An upper bound for *all heights at once*. Contour lines at an exceptional height could visit many more squares.
- A lower bound for the number itself, not only for its mean, and for squares which are connected to two given points.
- The bound $\alpha\lt1-\gamma$. It decides that the first law holds for all $\gamma\leq\frac12$, since $2\gamma-D=3\gamma+\alpha-2\lt2\gamma-1$.

## What the paper does

**High moments.** The number of $k$-tuples of squares at one height has the expected size, up to a constant which depends on $k$. The reason is that distant squares are almost independent, while two squares at the distance $d$ share the crossing from $d$ to one. The bound for all heights then comes for free: if a long contour line meets a square at one height, then after a small change of the definition the square is counted at all heights in an interval of length $r^\gamma$. So a height with
too many squares would come with a whole interval of such heights, and high moments exclude this, up to a factor $r^{-\varepsilon}$.

**A typical height.** For a random height which is independent of the landscape, at least a constant times $r^{-D}$ squares are visited, with a positive probability which does not depend on $r$. We lead the crossing paths of each square to two given points and compare the first two moments. Note the difference: the upper bound holds for all heights, but the lower bound only for a typical one. This gap is the reason for [Step 6](6-insertion.md).

**The dimension is larger than one.** Suppose that $D\leq1$. Then for a sequence of lengths $r\to0$, a long contour line would be covered by $C/r$ squares of side $r$, so it would contain a curve of finite length. Such a curve has a tangent almost everywhere. So near most of its points it looks like a segment, at all small scales, and $\psi$ would take the same value at several points of this segment. At one scale this is unlikely, and at many scales it is so unlikely that it does not happen
anywhere. In fact no contour line contains a piece of finite length.

## Where to read more

- Paper: Section 7. The counts are Proposition 3.2, and $D \gt 1$ is Proposition 7.1.
- Lean: [`Statements/Section3/Counts.lean`](../lean/PlanarASD/Statements/Section3/Counts.lean) for Proposition 3.2, and [`Statements/Counting`](../lean/PlanarASD/Statements/Counting) for the lemmas.

---

[← Step 1](1-crossings.md) · [Overview](../README.md) · [Step 3 →](3-coarse-grained-inverse.md)
