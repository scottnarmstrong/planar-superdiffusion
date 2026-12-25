"""Many particles which start at the same point of the same stream, at three times. The two rows have different units of time, chosen so that the clouds have similar sizes."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from landscape import draw
from stream import sample, spline, walk

n = 1536
fig, ax = plt.subplots(2, 3, figsize=(15, 10.5), facecolor="white")
for row, g, unit in zip(ax, (0.3, 0.9), (6000, 700)):
    f = sample(n, g, 5)
    v = np.abs(f - np.roll(f, 1, 0)).max()
    c, dt = spline(f), 0.2 / v
    x, done = np.repeat([[n / 2, n / 2]], 5000, 0), 0
    for a, k in zip(row, (1, 5, 25)):
        x = walk(c, 0.002 * v, dt, x, 1, k * unit - done, seed=k)[:, 0]
        done = k * unit
        draw(a, f, levels=13, lw=0.25)
        a.plot(x[:, 0], x[:, 1], ".", color="#191919", ms=2, alpha=0.6, mew=0)
        a.plot(n / 2, n / 2, "o", ms=9, color="#c2410c", mec="white", mew=1.6)
        a.set_title("$\\gamma=%.1f$, time %d" % (g, k), fontsize=15, color="#191919", pad=6)
        print(g, k, "outside the picture:", np.mean((x.min(1) < 0) | (x.max(1) > n)), "size:", np.sqrt(np.mean((x - n / 2) ** 2)))
fig.subplots_adjust(0.005, 0.005, 0.995, 0.965, wspace=0.03, hspace=0.07)
fig.savefig(sys.argv[1], dpi=75)
