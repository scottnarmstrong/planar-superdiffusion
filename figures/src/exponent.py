"""The exponent 1/z as a function of gamma: what is proved (shaded) and the conjectural curve."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

INK, SOFT, BLUE, ORANGE, AQUA = "#191919", "#666666", "#257de0", "#f47230", "#00b894"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 12, "svg.fonttype": "path", "mathtext.fontset": "cm"})
g = np.linspace(0, 1, 801)
dim = 1 / (2 - g)
low, high = 1 / (1 + g), np.minimum(dim, 1 / (2 * g + 1e-12))
fig, ax = plt.subplots(figsize=(8.6, 4.9), facecolor="white")
half = g >= 0.5
ax.fill_between(g[half], np.minimum(low, high)[half], high[half], color=BLUE, alpha=0.13, lw=0)
ax.plot(g[half], dim[half], color=ORANGE, lw=2, ls=(0, (5, 3)))
ax.plot(g[~half], dim[~half], color=BLUE, lw=3, solid_capstyle="round")
a = (1 - g) / 2
z = np.maximum(2 - g, 2 * g + a)
ax.plot(g[half], (1 / z)[half], color=BLUE, lw=2.2, ls=(0, (1.2, 1.6)), dash_capstyle="round")
ax.plot([0.5], [2 / 3], "o", ms=8, color=BLUE, mec="white", mew=1.6, zorder=5)
ax.axhline(0.5, color="#b9bec7", lw=1)
ax.text(0.27, 0.484, "ordinary diffusion: 1/2", color=SOFT, fontsize=11, ha="center")
ax.text(0.19, 0.645, "proved, and sharp:\nthe dimensional law  $1/(2-\\gamma)$", color=INK, ha="center")
ax.annotate("dimensional law:\nwrong for $\\gamma\\geq2/3$", (0.86, 1 / 1.14), (0.60, 0.905), color=INK, arrowprops=dict(arrowstyle="-", color=SOFT, lw=0.9), va="center")
ax.annotate("contour lines hold\nthe particle back", (0.86, 0.555), (0.80, 0.70), color=INK, arrowprops=dict(arrowstyle="-", color=SOFT, lw=0.9))
for x, t in ((0.5, "$\\frac{1}{2}$"), (2 / 3, "$\\frac{2}{3}$")):
    ax.plot([x, x], [0.47, 1 / (2 - x)], color="#b9bec7", lw=1, zorder=0)
ax.set_xlim(0, 1), ax.set_ylim(0.47, 1.0)
ax.set_xticks([0, 0.25, 0.5, 2 / 3, 1], ["0", "1/4", "1/2", "2/3", "1"])
ax.set_yticks([0.5, 0.6, 0.7, 0.8, 0.9, 1.0])
ax.set_xlabel("roughness exponent $\\gamma$ of the stream function", color=INK)
ax.set_ylabel("exponent of the displacement", color=INK)
for s in ("top", "right"):
    ax.spines[s].set_visible(False)
for s in ("left", "bottom"):
    ax.spines[s].set_color("#b9bec7")
ax.tick_params(colors=SOFT)
fig.tight_layout()
fig.savefig(sys.argv[1], dpi=110 if sys.argv[1].endswith("png") else None, metadata={"Date": None} if sys.argv[1].endswith("svg") else None)
