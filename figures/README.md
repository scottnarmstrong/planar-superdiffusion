# Figures

[Overview](../README.md)

The pictures are simulations. They show what the objects of the paper look like, and they are not evidence for the theorems: the grids are small. The counts of squares belong to single samples.

**The stream function** ([`stream.py`](src/stream.py)). A Gaussian field with the spectrum of the fractional Brownian surface with exponent $\gamma$, on a periodic grid, smoothed at the size of a cell and normalized so that its increments have the size one at a fixed distance. For the pictures which compare several $\gamma$ the noise is the same.

**The particle** ([`flow.c`](src/flow.c)). A random walk in continuous space with small time steps, which is carried by the flow of a smooth interpolation of the stream function between the points of the grid. The program is compiled when it is first used.

**The solutions** ([`solution.py`](src/solution.py)). The equation $\nu\Delta u+\mathbf f\cdot\nabla u=0$ in a square with the boundary values $x_1$, by finite volumes. The linear system is solved by elimination.

| Picture | Program | |
|---|---|---|
| `particle.gif` | [`animate.py`](src/animate.py) | one particle in each of three streams |
| `cloud.png` | [`cloud.py`](src/cloud.py) | many particles with the same starting point |
| `exponent.svg` | [`exponent.py`](src/exponent.py) | the exponent $1/z$; no simulation |
| `crossing.png` | [`crossing.py`](src/crossing.py) | a crossing of an annulus |
| `boxes.png` | [`boxes.py`](src/boxes.py) | the squares which meet long contours |
| `heights.svg` | [`heights.py`](src/heights.py) | the number of these squares at 240 heights |
| `solution.png`, `carried.png` | [`solution.py`](src/solution.py) | solutions of the equation, and a landscape with a solution |
| `flood.png` | [`flood.py`](src/flood.py) | the barrier |
| `insertion.svg` | [`insertion.py`](src/insertion.py) | a rough function is added in three disks |
| `separated.png` | [`separated.py`](src/separated.py) | a bump is added in a ring around a point |
| `proof-map.svg` | [`tikz/proof-map.tex`](src/tikz/proof-map.tex) | the structure of the proof, drawn with TikZ |

```bash
cd src                                         # needs numpy, matplotlib, Pillow and a C compiler
for p in cloud crossing boxes flood separated; do python3 $p.py ../$p.png; done
for p in exponent insertion heights; do python3 $p.py ../$p.svg; done
python3 solution.py ../solution.png nu; python3 solution.py ../carried.png contours
python3 animate.py ../particle.gif
```
