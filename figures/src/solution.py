"""Solutions u of nu Laplace u + f . grad u = 0 in a square with the boundary values x_1 (finite volumes, solved exactly).

solution.py OUT nu       the solutions for three values of nu
solution.py OUT contours a stream with its long contours, and the solution for a small nu
"""
import sys
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from landscape import MAP
from stream import sample

N = 400
UMAP = LinearSegmentedColormap.from_list("u", ["#fbf7ee", "#d9ddc4", "#9fbf9f", "#4f8f86", "#1f5a66"])


def solve(p, nu):
    """p: values at the (N+1)^2 corners of the cells; u is computed at the centres. The scheme conserves the flux nu grad u + f u."""
    n = p.shape[0] - 1
    x = (np.arange(-1, n + 1) + 0.5) / n
    E = nu + (p[1:, 1:] - p[1:, :-1]) / 2  # coefficients of the four neighbours
    W = nu - (p[:-1, 1:] - p[:-1, :-1]) / 2
    U = nu - (p[1:, 1:] - p[:-1, 1:]) / 2
    D = nu + (p[1:, :-1] - p[:-1, :-1]) / 2
    G, g = np.zeros((n, n, n)), np.zeros((n, n))
    for i in range(n):  # block elimination, one column of cells at a time
        A = np.diag(np.full(n, -4 * nu)) + np.diag(U[i, :-1], 1) + np.diag(D[i, 1:], -1)
        r = np.zeros(n)
        r[0] -= D[i, 0] * x[i + 1]
        r[-1] -= U[i, -1] * x[i + 1]
        if i == 0:
            r -= W[0] * x[0]
        else:
            A -= W[i][:, None] * G[i - 1]
            r -= W[i] * g[i - 1]
        if i == n - 1:
            r -= E[i] * x[-1]
        s = np.linalg.solve(A, np.column_stack([np.diag(E[i]), r]))
        G[i], g[i] = s[:, :n], s[:, n]
    u = np.zeros((n, n))
    u[-1] = g[-1]
    for i in range(n - 2, -1, -1):
        u[i] = g[i] - G[i] @ u[i + 1]
    return u


def show(a, u, lw=0.7):
    t = (np.arange(N) + 0.5) / N
    a.imshow(u.T, origin="lower", extent=(0, 1, 0, 1), cmap=UMAP, vmin=0, vmax=1, interpolation="bilinear")
    a.contour(t, t, u.T, levels=np.linspace(0, 1, 21)[1:-1], colors="#191919", linewidths=lw)


mode = sys.argv[2]
if mode == "nu":
    p = sample(2 * N, 0.5, 11, core=2)[: N + 1, : N + 1]
    fig, ax = plt.subplots(1, 3, figsize=(15, 5.45), facecolor="white")
    for a, nu in zip(ax, (3, 0.3, 0.03)):
        u = solve(p, nu)
        show(a, u)
        a.set_title("$\\nu=%g$" % nu, fontsize=16, color="#191919", pad=8)
        print(nu, u.min(), u.max(), "dissipation", nu * (np.diff(u, axis=0) ** 2).sum() + nu * (np.diff(u, axis=1) ** 2).sum())
else:
    p = sample(2 * N, 0.8, int(sys.argv[3]) if len(sys.argv) > 3 else 3, core=2)[: N + 1, : N + 1]
    u = solve(p, 0.04)
    print(u.min(), u.max())
    fig, ax = plt.subplots(1, 2, figsize=(12, 6.35), facecolor="white")
    t, m = np.linspace(0, 1, N + 1), np.abs(p - np.median(p)).max()
    ax[0].imshow(p.T - np.median(p), origin="lower", extent=(0, 1, 0, 1), cmap=MAP, vmin=-m, vmax=m, interpolation="bilinear")
    ax[0].contour(t, t, p.T, levels=np.linspace(p.min(), p.max(), 26), colors="#5c6675", linewidths=0.6, linestyles="solid")
    ax[0].set_title("the landscape $\\psi$", fontsize=15, color="#191919", pad=8)
    show(ax[1], u, 0.8)
    ax[1].set_title("a solution $u$ for small $\\nu$", fontsize=15, color="#191919", pad=8)
for a in ax:
    a.set_xlim(0, 1), a.set_ylim(0, 1), a.axis("off")
fig.subplots_adjust(0.005, 0.01, 0.995, 0.925, wspace=0.03)
fig.savefig(sys.argv[1], dpi=80)
