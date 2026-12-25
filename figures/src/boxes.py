"""The squares which meet the long contours at one height, for three sizes of the squares."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from stream import sample

n = 729
f = sample(2 * n, 0.5, int(sys.argv[2]) if len(sys.argv) > 2 else 7)[: n + 1, : n + 1]
h = np.median(f)
fig, ax = plt.subplots(1, 3, figsize=(15, 5.4), facecolor="white")
x = np.linspace(0, 1, n + 1)
P = [p for p in ax[0].contour(x, x, f.T, levels=[h], alpha=0).allsegs[0] if len(p) > 3]
long_ = [p for p in P if np.ptp(p, 0).max() >= 0.3]
for a, m in zip(ax, (9, 27, 81)):
    box = set()
    for p in long_:
        for t in np.linspace(0, 1, 4):
            q = np.minimum((p[:-1] + t * (p[1:] - p[:-1])) * m, m - 1e-9).astype(int)
            box |= set(map(tuple, q))
    g = np.zeros((m, m))
    for i, j in box:
        g[i, j] = 1
    a.imshow(np.ma.masked_equal(g, 0).T, origin="lower", extent=(0, 1, 0, 1), cmap=matplotlib.colors.ListedColormap(["#f6b48f"]), interpolation="nearest")
    for p in P:
        a.plot(p[:, 0], p[:, 1], color="#9aa3b0", lw=0.35)
    for p in long_:
        a.plot(p[:, 0], p[:, 1], color="#143a6b", lw=0.7)
    a.set_title("squares of side 1/%d: %d" % (m, len(box)), fontsize=14, color="#191919", pad=7)
    a.set_xlim(0, 1), a.set_ylim(0, 1), a.set_xticks([]), a.set_yticks([]), a.set_aspect("equal")
    for s in a.spines.values():
        s.set_color("#5c6675")
    print(m, len(box))
fig.subplots_adjust(0.005, 0.01, 0.995, 0.925, wspace=0.03)
fig.savefig(sys.argv[1], dpi=85)
