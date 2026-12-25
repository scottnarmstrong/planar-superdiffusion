"""The idea of the insertion theorem: a contour line which visits few small squares, before and after a change of the landscape in three disks."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Rectangle
from stream import sample

N, W, H, S, a, R = 240, 6.0, 3.0, 1.0, 0.05, 0.42
x, y = (np.arange(int(W * N)) + 0.5) / N, (np.arange(int(H * N)) + 0.5) / N
X, Y = np.meshgrid(x, y, indexing="ij")
base = 1.5 + 0.3 * np.sin(np.pi * (x - 0.5) / 2) * np.exp(-0.05 * x) + 0.04 * np.sin(6 * x)
smooth = Y - base[:, None]
rough = sample(2048, 0.12, int(sys.argv[2]) if len(sys.argv) > 2 else 5)[: len(x), : len(y)]
places = [(c, base[np.argmin(np.abs(x - c))]) for c in (0.5, 2.5, 4.5)]
changed = smooth.copy()
for p in places:
    d = np.hypot(X - p[0], Y - p[1]) / R
    m = np.clip(1.35 * (1 - d), 0, 1)
    changed += m * (0.55 * (rough - rough[d < 1].mean()) - 0.75 * smooth)


def longest(f):
    fig, ax = plt.subplots()
    P = [p for p in ax.contour(x, y, f.T, levels=[0]).allsegs[0] if len(p) > 6]
    plt.close(fig)
    P.sort(key=lambda p: -np.ptp(p[:, 0]))
    return P[0], P[1:]


fig, ax = plt.subplots(2, 1, figsize=(11, 6.3), facecolor="white")
count = []
for b, f, t in zip(ax, (smooth, changed), ("before the change", "after the change")):
    c, rest = longest(f)
    big = {tuple(z) for z in np.floor(np.column_stack([x, base]) / S).astype(int)}
    small = {tuple(z) for z in np.floor(c / a).astype(int)}
    count.append(len(small))
    for i, j in big:
        b.add_patch(Rectangle((i * S, j * S), S, S, fc="#f3f4f6", ec="#c3c2b7", lw=0.9))
    for i, j in small:
        b.add_patch(Rectangle((i * a, j * a), a, a, fc="#f6b48f", ec="none"))
    for p in rest:
        b.plot(*p.T, color="#b9c2d0", lw=0.5)
    b.plot(*c.T, color="#1f3f77", lw=1.0)
    for p in places:
        b.add_patch(Circle(p, R, fill=False, ec="#c2410c", lw=1.7, ls=(0, (4, 2)) if f is smooth else "-"))
    b.set(xlim=(0, W), ylim=(0.8, 2.2), aspect="equal", xticks=[], yticks=[])
    b.set_title(t, fontsize=14, color="#191919", pad=8)
    for s in b.spines.values():
        s.set_color("#8a8a8a")
print(count)
fig.subplots_adjust(left=0.01, right=0.99, top=0.94, bottom=0.01, hspace=0.16)
fig.savefig(sys.argv[1], dpi=110, metadata={"Date": None} if sys.argv[1].endswith("svg") else None)
