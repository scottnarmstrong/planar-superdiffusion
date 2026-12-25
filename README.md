# Superdiffusion and contour lines in planar random flows

[![Build and verify](https://github.com/scottnarmstrong/planar-superdiffusion/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/planar-superdiffusion/actions/workflows/build.yml)
[![Comparator](https://github.com/scottnarmstrong/planar-superdiffusion/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/planar-superdiffusion/actions/workflows/comparator.yml)

**Authors of this repository: Scott Armstrong, Ahmed Bou-Rabee and Tuomo Kuusi**

This repository contains the paper

> *Superdiffusion and contour lines in planar random flows* ([PDF](paper/planar-superdiffusion.pdf)),

a guide to its proof, and a [formalization in Lean](lean/README.md).

![A particle in three planar flows](figures/particle.gif)

*A particle in a random flow which does not change in time. The flow follows the contour lines of a random landscape (low in blue, high in orange), and the particle also diffuses a little. The three landscapes are made from the same noise, with the roughness exponents γ = 0.3, 0.6 and 0.9.
In the first one the particle finds its way as if the contour lines did not matter. In the last one it is almost a prisoner of a single contour line. This page explains what decides between the two.*

## The problem

A particle in the plane is carried by an incompressible flow and also diffuses:

$$dX_t=\mathbf f(X_t) dt+\sqrt{2\nu} dW_t ,\qquad \mathbf f=(\partial_2\psi,-\partial_1\psi) .$$

Here $\nu \gt 0$ is the molecular diffusivity, and the *stream function* $\psi$ is a random function on the plane. It is chosen once and does not depend on time. We call one realization of it a *stream*, and we think of it as a landscape. A *contour line* is a connected piece of a level set $\lbrace \psi=h\rbrace$. In a smooth landscape and without the Brownian motion, the particle would walk along its contour line forever.

We are interested in landscapes without a characteristic length, in which the height difference between two points at distance $r$ is of order $r^\gamma$ at all distances, for some $\gamma$ between $0$ and $1$. The basic example is the fractional Brownian surface with Hurst exponent $\gamma$.

How far does the particle travel in the time $t$? Without the flow, the distance is of order $t^{1/2}$. The motion is called *superdiffusive* if in a given stream the particle spreads faster than this. There are two predictions.

- **The eddies.** The eddies of size $r$ have the velocity $r^{\gamma-1}$, so they should give the particle a diffusivity of order $r^\gamma$. Then it needs the time $r^{2-\gamma}$ for the distance $r$, and after the time $t$ it is at the distance $t^{1/(2-\gamma)}$. Physicists derived this law by the renormalization group
  ([Bouchaud, Comtet, Georges and Le Doussal 1987](https://doi.org/10.1051/jphys:019870048090144500), [Honkonen and Karjalainen 1988](https://doi.org/10.1088/0305-4470/21/22/023)) and by a self-consistent theory ([Koch and Brady 1989](https://doi.org/10.1063/1.857522)), in every dimension.
- **The contour lines.** In the plane a contour line separates its inside from its outside. A particle can cross it only with the help of the molecular diffusion. [Isichenko and Kalda 1991](https://doi.org/10.1007/BF02429846) argued that the first law fails if $2\gamma \gt D$, where $D$ is the fractal dimension of a contour line, and that the distance is
  then only $t^{1/(2+\gamma-D)}$; see the review [Isichenko 1992](https://doi.org/10.1103/RevModPhys.64.961).

We prove that Isichenko and Kalda were right, both about the criterion and about the exponent, and that both cases occur.

## What we prove

The stream function is an isotropic Gaussian field with stationary increments, a sum of independent fields of the sizes $3^{\gamma n}$ at the lengths $3^n$, for all integers $n$. The fractional Brownian surface is included.

- **Theorem A (long contour lines are rare).** Set the height at the center to zero. Let $p_n$ be the probability that one can walk from the circle of radius $1$ to the circle of radius $3^n$ on positive heights, and also on negative heights. Then there is an exponent $\alpha$, which depends continuously on $\gamma$, with

$$p_n\asymp3^{-\alpha n}\qquad\text{and}\qquad0\lt\alpha\lt1-\gamma .$$

- **Corollary (the dimension of contour lines).** Let $D=2-\gamma-\alpha$. Almost surely, every contour line at any height is bounded and has upper box dimension at most $D$, and there is a contour line whose box dimension is equal to $D$.

- **Theorem B (the effective diffusivity).** Let $\bar\kappa(\nu)$ be the effective diffusivity in a square of side one, if the molecular diffusivity is $\nu$. As $\nu\to0$, it stays between two positive constants if $2\gamma\lt D$, and it tends to zero like $\nu^{(2\gamma-D)/\gamma}$, up to factors $\nu^{o(1)}$, if $2\gamma \gt D$. For
  $2\gamma=D$ it has no positive lower bound, but it is larger than every positive power of $\nu$, for small $\nu$.

- **Theorem C (the particle).** Let $z=\max(2-\gamma, 2+\gamma-D)$. For almost every stream function and every starting point $x$, almost surely

$$\lim_{t\to\infty}\frac{\log|X_t-x|}{\log t}=\frac1z .$$

  Let the particle start from the origin. In a given stream, the size of the displacement (the $p$-th root of its $p$-th moment, for any $p \gt 0$), its spread around the best center, the distance between two independent particles, and the largest distance up to the time $t$ are all equal to $t^{1/z+o(1)}$.

- **Theorem D (the sharp law).** If $2\gamma\lt D$, then these quantities are equal to $t^{1/(2-\gamma)}$ up to random factors, for all $t\geq\nu^{(2-\gamma)/\gamma}$. Before this time the molecular diffusion dominates. The moments of these factors are bounded uniformly in $\nu$ and $t$. In particular, the second moment of the displacement, averaged also over the streams, is between two constant multiples of $t^{2/(2-\gamma)}$.

We do not know the number $\alpha$. But the bounds in Theorem A are enough to decide most cases: $2\gamma\lt D$ holds for all $\gamma\leq\frac12$, and $2\gamma \gt D$ for all $\gamma\geq\frac23$. For $\gamma=\frac12$, Theorem D gives a displacement of order $t^{2/3}$, whose second moment has the exponent $4/3$.

![The exponent of the displacement as a function of the roughness](figures/exponent.svg)

*The exponent of the displacement. The thick line is 1/(2−γ), by Theorem D. For larger γ the graph lies in the shaded region, above 1/(1+γ) and below both 1/(2−γ) and 1/(2γ), by Theorems A and C. The dotted line is what the exponent would be if the dimension of the contour lines were (3−γ)/2, as [Kondev and Henley 1995](https://doi.org/10.1103/PhysRevLett.74.4580) derived from scaling arguments.*

## Why this is surprising

**A stronger flow can be slower.** If $\gamma$ increases, then the large eddies become stronger, and the first law predicts that the exponent of the displacement always grows. This is true up to a critical value $\gamma_c$ between $\frac12$ and $\frac23$, where the particle travels farther than $t^{2/3}$. But for $\gamma$ close to $1$ the exponent is close to $\frac12$ again, as for a particle without any flow: the contour lines
are then almost smooth curves, and such curves are good walls.

**The diffusivity can survive the loss of diffusion.** In a smooth landscape, a particle without molecular diffusion never leaves its contour line. So one might expect that the effective diffusivity tends to zero with $\nu$. If $2\gamma \gt D$ it does. But if $2\gamma\lt D$ it does not: the contour lines are so rough that an arbitrarily small molecular diffusivity lets the particle change from one to another, at every scale.

## The argument, without rigor

**1. How many squares does a contour line visit?** Take a square of side $r\ll1$. For which heights $h$ does a contour line of diameter one at the height $h$ pass through the square? First, $h$ must be a value of $\psi$ in the square, and these form an interval of length $r^\gamma$. Second, one must be able to walk away from the square to a distance of order one, both on
greater and on smaller heights. This has the probability $r^\alpha$ of Theorem A. There are $r^{-2}$ squares in a region of size one. So for a typical height, the long contour lines visit

$$r^{-2}\cdot r^\gamma\cdot r^\alpha=r^{-D}$$

of them. This is why $D$ is the dimension.

![The squares which meet a long contour line, for three sizes of the squares](figures/boxes.png)

*The long contour lines at one height (those which span at least 0.3 in one direction), and the squares which they visit, for γ = 1/2.*

**2. How good is a wall made of contour lines?** Let $V$ be a function which is constant on contour lines and decreases from one to zero across a ring. The flow does not change it, only the molecular diffusion does. If it dissipates little, then the particle crosses the ring slowly: the effective diffusivity is at most of the order of the dissipation $\nu\int|\nabla V|^2$, for any such $V$.

We let $V$ change by $r^\gamma$ over each band of heights of width $r^\gamma$. A band visits $r^{-D}$ squares of side $r$, and adding up the bands [we find](story/heuristics.md#how-good-is-a-wall) that the dissipation is $\nu r^{\gamma-D}$. This is smaller for larger $r$. But $V$ is constant on contour lines only down to the length $r$, and this does no harm only if the stream varies by at most $\nu$ over this length. So the best choice is $r^\gamma=\nu$, and then

$$\nu\int|\nabla V|^2\approx r^{2\gamma-D} ,\qquad r=\nu^{1/\gamma} .$$

If $2\gamma \gt D$, then this is small, and contour lines are good walls. If $2\gamma\lt D$, then it is large, and other functions do better.

![A barrier made of contour lines](figures/flood.png)

*Left: a ring (between the dotted circles) in which the stream function increases from the inside to the outside. Imagine the picture upside down, so that the outside is a sea. When the water rises, it enters the ring. Its shores at different water levels (red) are contour lines which go around the ring. Right: a function V which is constant on these shores.*

**3. From a wall to an exponent.** At the length $R$, in the units of this length, the molecular diffusivity is $\nu R^{-\gamma}$. It is small for large $R$. So the wall reduces the diffusivity $R^\gamma$ of the eddies by the factor $R^{-(2\gamma-D)}$, up to a constant, if $2\gamma \gt D$. The particle needs the time $R^{2-\gamma}\cdot R^{2\gamma-D}=R^{2+\gamma-D}$ to travel the distance $R$. This is the formula of Isichenko and Kalda.

The page [**The two predictions**](story/heuristics.md) carries out these computations, compares the known values of $D$, and explains why the average over all streams can behave differently from a typical stream.

## Why this is not a proof

- **We tried one wall.** The computation shows that the diffusivity is at most that of our wall. Another function could dissipate much less. We have to exclude all of them, for all small $\nu$ at once.
- **The best function sees the landscape.** The count $r^{-D}$ is correct for a height which is chosen independently of the landscape. The best function can use the few heights at which the contour lines visit unusually few squares.
- **"Constant on contour lines" has no meaning yet.** To exclude other functions we pass to a limit as $\nu\to0$. The limit $U$ has less than one derivative, and the velocity $\mathbf f$ is a distribution. For such functions the equation $\mathbf f\cdot\nabla U=0$ does not imply that $U$ is constant on contour lines.
- **The probability $p_n$ is hard to control.** All annuli see the same large scales of the landscape, so crossings of different annuli are not independent. The usual tools of percolation use that increasing events are positively correlated. For the fractional Brownian surface, the values of $\psi$ at opposite points are negatively correlated if $\gamma \gt \frac12$, and this is where the transition takes place.
- **At the critical point the computation says nothing.** If $2\gamma=D$, then the dissipation of the wall is of order one for all $\nu$.

## How it becomes a proof

The [coarse-graining theory](https://doi.org/10.1007/s00222-025-01370-9) of S. Armstrong and T. Kuusi measures the effective diffusivity in a square $S$ by a matrix. Its inverse $\mathsf C_\nu(S)$ is given by

$$e\cdot\mathsf C_\nu(S) e=\sup_u\frac{\big(e\cdot\text{mean of }\nabla u\big)^2}{\nu\cdot\text{mean of }|\nabla u|^2} ,$$

where $e$ is a unit vector and $u$ runs over all nonconstant solutions of $\nu\Delta u+\mathbf f\cdot\nabla u=0$ in $S$. It is large if some solution has a slope of order one and dissipates little. One such matrix controls all solutions in the square, and it can be compared at different scales.

The main step is a proof by contradiction. Suppose that the diffusivity were much smaller than our wall suggests, along some sequence $\nu\to0$. Then there are solutions with a slope of order one and a dissipation which tends to zero. The coarse-grained matrices of the small squares show that these solutions have almost $1-\gamma/2$ derivatives, or more, uniformly in $\nu$. In the limit we obtain a function $U$ in a rectangle which is not constant, is constant on contour lines, and
has almost $1-\gamma/2$ derivatives. We show that the contour lines are too rough for such a function.

## The proof, step by step

Each page explains what is hard about the step, what the paper does, and where to read more.

| Step | In the argument | In the proof |
|---|---|---|
| [1. Crossings of an annulus](story/1-crossings.md) | the probability $r^\alpha$ | $p_{m+n}\asymp p_mp_n$ for strongly dependent annuli, without positive correlation |
| [2. Counting squares](story/2-counting.md) | a long contour line visits $r^{-D}$ squares | upper bounds at all heights at once, and a lower bound at a typical height |
| [3. The coarse-grained inverse](story/3-coarse-grained-inverse.md) | the effective diffusivity | one matrix for each square controls all solutions, and its mean controls all its moments |
| [4. The barrier](story/4-barrier.md) | the wall | a flood, whose shores at all heights are contour lines around a ring |
| [5. A function on the contour lines](story/5-function-on-contours.md) | "constant on contour lines" | a second function, the conjugate of the solution, sees at which height a level curve runs |
| [6. The insertion theorem](story/6-insertion.md) | no better heights | a contour line which visits few squares would betray itself |
| [7. The borderline case](story/7-borderline.md) | the critical point $2\gamma=D$ | the energy near long contour lines disappears, a little at each scale |
| [8. The particle](story/8-particle.md) | the time $R^z$ | the particle spreads, does not leave too early, and does not come back |

The page [9. The theorems](story/9-theorems.md) puts the steps together.

## What was known

For $\gamma=0$, the critical case, the stream function is close to the Gaussian free field. [Koch and Brady 1989](https://doi.org/10.1063/1.857522) predicted that the second moment of the displacement, averaged over the streams, is of order $t\sqrt{\log t}$. In the sense of Laplace transforms this was proved by [Cannizzaro, Haunschmid-Sibitz and Toninelli 2022](https://doi.org/10.1214/22-AOP1589) up to powers of $\log\log t$ and by
[Chatzigeorgiou, Morfe, Otto and Wang 2025](https://doi.org/10.1214/24-AOP1740) with matching bounds, after bounds by [Tóth and Valkó 2012](https://doi.org/10.1007/s10955-012-0462-5). For almost every stream, we proved an [invariance principle](https://doi.org/10.1007/s00222-026-01455-z) with a variance of this order.

For $\gamma \gt 0$, [Komorowski and Olla 2002](https://doi.org/10.1023/A:1015734109076) proved upper and lower bounds, with different exponents, for the time average of the second moment, averaged also over the streams, in a related model. The first law was proved in our paper [*Superdiffusion and anomalous regularization in self-similar random incompressible flows*](https://arxiv.org/abs/2601.22142) for small $\gamma$ in every dimension, by a rigorous renormalization group. That argument follows the diffusivity
from scale to scale and needs that each scale changes it only a little. Here we do not compute the diffusivity. We suppose that the law is false and find a contradiction. This works for all $\gamma\leq\frac12$, but only in the plane.

[Bagnara, Boutros, De Lellis and Mayboroda 2026](https://arxiv.org/abs/2603.11466) proved that random *continuous* velocity fields on the two-dimensional torus, which do not depend on time, have no anomalous dissipation, under a mild condition. The velocity here is a distribution, and both cases occur: the effective diffusivity survives the limit $\nu\to0$ if $2\gamma\lt D$, and it tends to zero if $2\gamma \gt D$.

[Colombo, Hess-Childs and Rowan 2026](https://arxiv.org/abs/2608.05931) study random velocity fields which are built from independent fields of all scales and do not depend on time, as here, but for $\gamma \gt 1$, in every dimension and without molecular diffusion. Such a field is Hölder continuous with every exponent less than $\gamma-1$, and it is not Lipschitz. They prove that for $\gamma \gt \frac32$ the trajectories are nevertheless unique, almost surely and away from the zeros of the velocity:
the large scales sweep the particle through the small scales, whose effect averages out. For $\gamma \lt \frac32$ uniqueness can fail in dimensions four and higher. They view superdiffusion as the same problem for $\gamma \lt 1$, and suggest a change of regime at $\gamma=1$. In the plane the contour lines cause an earlier change: the first law is already false for $\gamma\geq\frac23$.

In our paper on a [small random drift in two dimensions](https://github.com/scottnarmstrong/drift-problem-2d) the drift is not divergence free, and the gradient part and the divergence-free part cancel each other to leading order. Here there is only a divergence-free part, and it is not small.

## What we do not know

- The value of $\alpha$, and so of $D$ and $\gamma_c$. [Scaling arguments](https://doi.org/10.1103/PhysRevLett.74.4580) give $\gamma_c=\frac35$, and [simulations](https://doi.org/10.1140/epjb/e2011-20386-4) of similar surfaces about $0.61$.
- Whether there is only one transition between $\frac12$ and $\frac23$.
- Whether the diffusivity tends to zero at the critical point, and at which rate. We only know that it has no positive lower bound.
- The second moment averaged over the streams, if $2\gamma \gt D$.
- Whether there is such a transition in three dimensions, where a flow does not follow the level sets of a function.

## The formalization

Theorems A, B, C and D and the Corollary are proved in Lean 4, together with everything they use. The library has about 111,000 lines in 600 files. It contains no `sorry` and uses only the three standard axioms of Lean. The planar topology, the Gaussian fields, the elliptic regularity theory, and the existence and uniqueness of the diffusion are proved as well, here or in the libraries on which this one builds.

One does not have to read the library to know what is proved. A single file of about 490 lines, which uses nothing but [Mathlib](https://github.com/leanprover-community/mathlib4), states the theorems with all definitions. A separate program checks that the library proves exactly these statements, with Lean's kernel and with two independent ones. GitHub repeats the build and these checks when the Lean code changes; the badges at the
top show the result.

The page [**Lean formalization**](lean/README.md) contains the statements, the correspondence with the paper, the differences, and the instructions for checking. The formal proof has the architecture of the paper, but it is not a translation line by line. The [major differences](lean/docs/differences.md) are listed and explained.

## What is in this repository

| | |
|---|---|
| [`paper/`](paper) | the paper, as [PDF](paper/planar-superdiffusion.pdf) and LaTeX |
| [`story/`](story) | the argument and the nine steps of the proof |
| [`lean/`](lean) | the formalization |
| [`figures/`](figures) | the figures, and the programs which draw them |
| [`formalization.yaml`](formalization.yaml) | data about the formalization in a standard format |

## Use of AI

The detailed proof was developed, and the paper was written, by AI agents. Every statement and every proof was checked by agents other than those which wrote it.

Theorems A, B, C and D and Corollary 1.1, with everything they use, have been proved in Lean from the standard library Mathlib. The Lean code was also written by AI agents.

## Authors, citation and license

The authors of this repository are Scott Armstrong, Ahmed Bou-Rabee and Tuomo Kuusi. To cite it, use [`CITATION.cff`](CITATION.cff). The Lean code and the programs are licensed under the [Apache License 2.0](LICENSE). The paper, the texts and the figures are not covered by this license; all rights to them are reserved.
