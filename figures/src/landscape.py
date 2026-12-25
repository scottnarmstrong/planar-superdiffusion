"""One noise, three roughness exponents: the stream function, its contour lines, and the path of one particle."""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from stream import sample, spline, walk

MAP = LinearSegmentedColormap.from_list("m", ["#8fb8ea", "#cfe0f5", "#f4f4f2", "#f6dccd", "#eeb394"])


def draw(ax, f, levels=15, lw=0.45):
    n = f.shape[0]
    m = np.abs(f - np.median(f)).max()
    ax.imshow(f.T - np.median(f), origin="lower", cmap=MAP, vmin=-m, vmax=m, extent=(0, n, 0, n), interpolation="bilinear")
    ax.contour(np.arange(n) + 0.5, np.arange(n) + 0.5, f.T, levels=np.linspace(f.min(), f.max(), levels), colors="#5c6675", linewidths=lw, linestyles="solid")
    ax.set_xlim(0, n), ax.set_ylim(0, n), ax.axis("off")


if __name__ == "__main__":
    n = 768
    fig, ax = plt.subplots(1, 3, figsize=(15.6, 5.75), facecolor="white")
    for a, g in zip(ax, (0.3, 0.6, 0.9)):
        f = sample(n, g, 5)
        v = np.abs(f - np.roll(f, 1, 0)).max()
        out = walk(spline(f), 0.002 * v, 0.2 / v, [[n / 2, n / 2]], 4000, 20, seed=3)[0]
        draw(a, f)
        far = np.nonzero((out.min(1) < 2) | (out.max(1) > n - 2))[0]
        out = out[: far[0]] if len(far) else out
        a.plot(out[:, 0], out[:, 1], color="#c2410c", lw=1.3)
        a.plot(*out[0], "o", ms=8, color="#191919", mec="white", mew=1.5)
        a.set_title("$\\gamma=%.1f$" % g, fontsize=17, color="#191919", pad=8)
    fig.subplots_adjust(0.005, 0.01, 0.995, 0.92, wspace=0.025)
    fig.savefig(sys.argv[1], dpi=100)
