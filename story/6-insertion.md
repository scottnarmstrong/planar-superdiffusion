# Step 6. The insertion theorem

[Overview](../README.md) · [← Step 5](5-function-on-contours.md) · [Step 7 →](7-borderline.md)

**In the argument** we counted squares at a typical height. The function $U$ of [Step 5](5-function-on-contours.md) can choose its heights after it has seen the landscape. This step shows that this does not help. If $U$ is not constant, is carried by the contours, and has $s \gt \frac12$ derivatives, then

$$D-\gamma\leq2-2s .$$

## The count

Cut the heights into bands of width $a^\gamma$, and let $m_k$ be the amount by which $U$ varies in the $k$-th band. The sum of the $m_k$ is of order one, and there are $a^{-\gamma}$ bands. Fix two points on different sides of the contour lines. We call a square *accessible* in a band if one can walk from the first point to it above the heights of the band, and from the second point below them. Suppose that in each band $a^{-D}$ squares of side $a$ are accessible. The two walks and a closed curve around such a square connect the two points. So all contour lines of the band cross the closed curve, and $U$ varies by at least $m_k$ on it. Therefore

$$\sum_{\text{squares}}(\text{variation of }U)^2\gtrsim a^{-D}\sum_km_k^2\geq a^{-D}\cdot a^\gamma ,$$

while for a function with $s$ derivatives the left side is at most $a^{2s-2}$. Let $a\to0$.

## What is hard

$U$ can vary at those heights only at which the contour lines visit much fewer than $a^{-D}$ squares. Do such heights exist? [Step 2](2-counting.md) does not exclude it. Its lower bound holds with positive probability, at one height which is independent of the landscape. We need a bound for the probability of an exceptional height which is smaller than *any power of* $a$, because there are $a^{-\gamma}$ heights. Second moments, and moments in general, do not give this.

## What the paper does

**A contour line with few squares would betray itself.** Suppose that a contour line of length one at the height $h$ visits very few squares. We cut the plane into squares of side $L$, where $L$ is a small power of $a$. The contour line passes through at least $L^{-1}$ of them. Choose one, and change the noise there, in a small disk near the contour line. With a probability that does not tend to zero, the disk then contains contour lines which visit about $a^{-D}$ small squares, up to a small loss. We also add a smooth function which leads the paths from the two sides of the old contour line to these squares, so that they are
accessible.

![A local change of the landscape near a contour line](../figures/insertion.svg)

*Top: a contour line which visits few small squares, and three of the squares of side L through which it passes. Bottom: in each of them the landscape was changed in a disk. The contour lines there now visit many small squares, and so the new landscape shows where it was changed.*

Now look at the new landscape. There are many accessible squares near the place of the change, and few elsewhere. So we can *read off where the change was made*. There were about $L^{-1}$ choices for the place, but each new landscape comes from few choices. So the old landscapes must have been unlikely, with a probability of at most a power of $L$. If we change $k$ places at the same time, then the probability is at most

$$C_k L^{3k/10} .$$

Since $k$ is arbitrary, this is smaller than any power of $a$. We conclude that almost surely there are no exceptional heights, apart from a small number of short intervals, in which $U$ can vary only little.

**Two difficulties take most of the work.**

- *A local change can have an effect far away.* It can connect two regions which were separated by a thin passage, and new squares could appear at a distance. We show that at most of the places along a contour line this does not happen: this would need two large regions which are about to merge, and most squares are not of this kind.
- *The contour line chooses the place where it passes through a square.* There the landscape could be atypical, so that a change is expensive. We show that for every point of a fine grid there is a radius at which the landscape looks typical. The landscape in annuli of different sizes is almost independent, so among $\log(1/L)$ radii at least one is good, except with a very small probability.

## The conclusion

Suppose that $\nu^bc(\nu)$ is unbounded for some $0\leq b\lt1$. Then Step 5 gives a function $U$ with $s$ derivatives for all $s\lt1-\frac12\gamma(1-b)$, and the inequality above gives $D-\gamma\leq\gamma(1-b)$, which is $\gamma b\leq2\gamma-D=F$.

- If $F\geq0$, then this is false for $b \gt F/\gamma$. So $c(\nu)$ grows at most like $\nu^{-F/\gamma}$, up to a factor $\nu^{-\varepsilon}$: up to this factor, the wall of [Step 4](4-barrier.md) is the best one.
- If $F\lt0$, then it is false for $b=0$. So $c(\nu)$ is bounded, and the effective diffusivity survives.

## Where to read more

- Paper: Subsections 2.2 and 2.4 for the idea, Section 10 for the proof. The insertion theorem is Proposition 3.5, and the statement on exceptional heights is Proposition 10.1.
- Lean: [`Statements/Section3/Contours.lean`](../lean/PlanarASD/Statements/Section3/Contours.lean), [`Statements/Insertion`](../lean/PlanarASD/Statements/Insertion), in particular [`Sites.lean`](../lean/PlanarASD/Statements/Insertion/Sites.lean) for the count of the places.

---

[← Step 5](5-function-on-contours.md) · [Overview](../README.md) · [Step 7 →](7-borderline.md)
