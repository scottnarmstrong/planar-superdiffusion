"""The barrier: a flood enters a ring from outside. The shores at the different heights are contours, and V is constant on them."""
import heapq, sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from landscape import MAP
from stream import sample

n, L = 640, 1.6
f = sample(2 * n, 0.75, int(sys.argv[2]) if len(sys.argv) > 2 else 4)[:n, :n]
x = (np.arange(n) + 0.5) / n * 2 * L - L
X, Y = np.meshgrid(x, x, indexing="ij")
R = np.hypot(X, Y)
f = f - f[n // 2, n // 2]
# a stream on the ring event: a smooth function is added, as in the proof that this event has positive probability
f = 0.55 * f + 2.6 * (np.clip((R - 0.7) / 0.6, 0, 1) - 0.5)
E = (R >= 0.75) & (R <= 1.25)
lo, hi = f[np.abs(R - 0.75) < 0.01].max(), f[np.abs(R - 1.25) < 0.01].min()
print("heights with a shore:", lo, hi)
P = np.where(R >= 1.25, np.inf, -np.inf)
seen = R >= 1.25
heap = [(-np.inf, int(i), int(j)) for i, j in np.argwhere((R >= 1.25) & (R < 1.27))]
heapq.heapify(heap)
while heap:  # P(x) = the largest h at which the flood reaches x
    m, i, j = heapq.heappop(heap)
    for a, b in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
        if 0 <= a < n and 0 <= b < n and not seen[a, b] and R[a, b] > 0.75:
            seen[a, b] = True
            P[a, b] = min(-m, f[a, b])
            heapq.heappush(heap, (-P[a, b], a, b))
V = np.clip((hi - P) / (hi - lo), 0, 1)
fig, ax = plt.subplots(1, 2, figsize=(12.4, 6.1), facecolor="white")
hs = np.linspace(lo, hi, 9)[1:-1]
for k, a in enumerate(ax):
    if k == 0:
        m = np.abs(f).max()
        a.imshow(f.T, origin="lower", extent=(-L, L, -L, L), cmap=MAP, vmin=-m, vmax=m)
        a.contour(x, x, f.T, levels=np.linspace(f.min(), f.max(), 22), colors="#5c6675", linewidths=0.4, linestyles="solid")
    else:
        a.imshow(V.T, origin="lower", extent=(-L, L, -L, L), cmap=matplotlib.colors.LinearSegmentedColormap.from_list("v", ["#ffffff", "#d3d6cf", "#4f5b57"]), vmin=0, vmax=1.15)
    a.contour(x, x, np.where(np.isfinite(P), P, np.where(P > 0, 9, -9)).T, levels=hs, colors="#c2410c" if k == 0 else "#191919", linewidths=1.3 if k == 0 else 0.9, linestyles="solid")
    t = np.linspace(0, 2 * np.pi, 300)
    for r in (0.75, 1.25):
        a.plot(r * np.cos(t), r * np.sin(t), color="#191919", lw=1, ls=(0, (1, 3)))
    a.axis("off")
ax[1].text(0, 0, "$V=1$", ha="center", va="center", fontsize=17, color="white")
ax[1].text(-1.32, 1.36, "$V=0$", ha="center", va="center", fontsize=17, color="#191919")
fig.subplots_adjust(0.005, 0.005, 0.995, 0.995, wspace=0.02)
fig.savefig(sys.argv[1], dpi=90)
