"""A point near a long contour, and the same point after a bump was added to the stream in a ring around it."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from landscape import MAP
from stream import sample

n, L = 500, 1.5
f = sample(2 * n, 0.6, int(sys.argv[2]) if len(sys.argv) > 2 else 4)[:n, :n]
x = (np.arange(n) + 0.5) / n * 2 * L - L
X, Y = np.meshgrid(x, x, indexing="ij")
R, T = np.hypot(X, Y), np.linspace(-np.pi, np.pi, 721)
f = f - f[n // 2, n // 2]
r, s = 0.55, 1.15


def on(g, rho):
    return g[np.clip(((rho * np.cos(T) + L) / (2 * L) * n).astype(int), 0, n - 1), np.clip(((rho * np.sin(T) + L) / (2 * L) * n).astype(int), 0, n - 1)]


need = on(f, r).max() - on(f, s).min()
bump = lambda q: np.clip(1 - ((q - s) / 0.4) ** 2, 0, None) ** 2
g = f + 1.15 * need * bump(R)
fig, ax = plt.subplots(2, 2, figsize=(11.6, 8.1), facecolor="white", gridspec_kw=dict(height_ratios=(2.75, 1)))
m = np.abs(g).max()
top = max(on(g, s).max(), on(f, s).max()) + 0.15
low = min(on(f, s).min(), on(f, r).min()) - 0.15
for k, h in enumerate((f, g)):
    a = ax[0, k]
    a.imshow(h.T, origin="lower", extent=(-L, L, -L, L), cmap=MAP, vmin=-m, vmax=m, interpolation="bilinear")
    a.contour(x, x, h.T, levels=np.linspace(-m, m, 27), colors="#5c6675", linewidths=0.5, linestyles="solid")
    for rho, c in ((r, "#143a6b"), (s, "#c2410c")):
        a.plot(rho * np.cos(T), rho * np.sin(T), color=c, lw=2.4)
        ax[1, k].plot(T, on(h, rho), color=c, lw=1.8)
    a.plot(0, 0, "o", ms=8, color="#191919", mec="white", mew=1.5)
    a.set_title(("before: not separated", "after: separated")[k], fontsize=14, color="#191919", pad=7)
    a.axis("off")
    b = ax[1, k]
    b.set_xlim(-np.pi, np.pi), b.set_ylim(low, top), b.set_xticks([]), b.set_yticks([])
    b.set_title("the heights on the two circles", fontsize=11.5, color="#5c6675", pad=5)
    for sp in b.spines.values():
        sp.set_color("#c9ced6")
fig.subplots_adjust(0.01, 0.015, 0.99, 0.96, wspace=0.04, hspace=0.12)
fig.savefig(sys.argv[1], dpi=85)
