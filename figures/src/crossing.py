"""The event of Theorem A: both signs of the stream, pinned to zero at the centre, cross an annulus."""
import sys
from collections import deque
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from stream import sample

n = 540
r0, r1 = n / 2 / 27, n / 2 - 2
i = np.arange(n) - (n - 1) / 2
X, Y = np.meshgrid(i, i, indexing="ij")
R = np.hypot(X, Y)


def reach(mask):
    """cells of mask in the annulus which are connected, inside it, to the inner circle; and whether they reach the outer one"""
    seen = np.zeros_like(mask)
    q = deque(map(tuple, np.argwhere(mask & (R <= r0 + 1.5) & (R >= r0))))
    for a in q:
        seen[a] = True
    while q:
        a, b = q.popleft()
        for c, d in ((a + 1, b), (a - 1, b), (a, b + 1), (a, b - 1)):
            if 0 <= c < n and 0 <= d < n and mask[c, d] and not seen[c, d]:
                seen[c, d] = True
                q.append((c, d))
    return seen, bool(seen[R > r1 - 1.5].any())


def field(seed, gamma):
    f = sample(2 * n, gamma, seed)[:n, :n]
    return f - f[n // 2 - 1 : n // 2 + 1, n // 2 - 1 : n // 2 + 1].mean()


if __name__ == "__main__":
    gamma, yes, no = 0.5, None, None
    ann = (R >= r0) & (R <= r1)
    for seed in range(1, 200):
        f = field(seed, gamma)
        P, a = reach((f > 0) & ann)
        N, b = reach((f < 0) & ann)
        if a and b and yes is None:
            yes = (seed, P, N, f)
        if (a != b) and no is None:
            no = (seed, P, N, f)
        if yes and no:
            break
    print("seeds", yes[0], no[0])
    fig, ax = plt.subplots(1, 2, figsize=(12, 6.1), facecolor="white")
    for s, (_, P, N, f), t in zip(ax, (yes, no), ("both signs cross the annulus", "only one sign crosses")):
        c = np.full((n, n), np.nan)
        c[ann & (f > 0)], c[ann & (f <= 0)] = 1, 2
        c[P], c[N] = 3, 4
        s.imshow(c.T, origin="lower", cmap=ListedColormap(["#fae9e0", "#e6eefa", "#f0a27a", "#6ea6e8"]), vmin=0.5, vmax=4.5, interpolation="nearest")
        th = np.linspace(0, 2 * np.pi, 400)
        for r in (r0, r1):
            s.plot((n - 1) / 2 + r * np.cos(th), (n - 1) / 2 + r * np.sin(th), color="#191919", lw=1.4)
        s.set_title(t, fontsize=13, color="#191919", pad=6)
        s.axis("off")
    fig.subplots_adjust(0.005, 0.005, 0.995, 0.93, wspace=0.03)
    fig.savefig(sys.argv[1], dpi=80)
