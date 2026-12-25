"""The number of squares which the long contours visit, at every height, for one stream."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from stream import sample

n, m = 729, 81
f = sample(2 * n, 0.5, int(sys.argv[2]) if len(sys.argv) > 2 else 7)[: n + 1, : n + 1]
x = np.linspace(0, 1, n + 1)
hs = np.linspace(f.min(), f.max(), 240)
tmp, axt = plt.subplots()
count = []
for h in hs:
    box = set()
    for p in axt.contour(x, x, f.T, levels=[h]).allsegs[0]:
        if len(p) > 3 and np.ptp(p, 0).max() >= 0.3:
            for t in np.linspace(0, 1, 4):
                box |= set(map(tuple, np.minimum((p[:-1] + t * (p[1:] - p[:-1])) * m, m - 1e-9).astype(int)))
    count.append(len(box))
    axt.clear()
plt.close(tmp)
fig, a = plt.subplots(figsize=(9.6, 3.7), facecolor="white")
a.fill_between(hs, count, color="#cfe0f5", lw=0)
a.plot(hs, count, color="#143a6b", lw=1.6)
a.set_xlabel("height", fontsize=12, color="#191919")
a.set_title("squares of side 1/%d which meet a long contour line at this height" % m, fontsize=12.5, color="#191919", loc="left", pad=9)
a.set_xlim(hs[0], hs[-1]), a.set_ylim(0, None)
a.grid(axis="y", color="#e3e6ea", lw=0.8), a.set_axisbelow(True)
a.tick_params(colors="#5c6675", length=0)
for s in ("top", "right", "left"):
    a.spines[s].set_visible(False)
a.spines["bottom"].set_color("#9aa3b0")
fig.tight_layout()
fig.savefig(sys.argv[1], metadata={"Date": None} if sys.argv[1].endswith("svg") else None)
