"""Samples of the stream function on a periodic grid, and particles in its flow (flow.c)."""
import ctypes, os, subprocess
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def sample(n, gamma, seed, core=1.5):
    """Gaussian field on the n x n torus with spectrum |k|^(-2-2 gamma), smoothed at `core` cells; unit variance of the increments at distance one tenth of the period."""
    g = np.random.default_rng(seed)
    k = np.fft.fftfreq(n) * 2 * np.pi
    K = np.sqrt(k[:, None] ** 2 + k[None, :] ** 2)
    K[0, 0] = 1
    A = K ** (-1 - gamma) * np.exp(-((core * K) ** 2) / 2)
    A[0, 0] = 0
    f = np.fft.ifft2(np.fft.fft2(g.standard_normal((n, n))) * A).real
    m = n // 10
    f /= np.sqrt(np.mean((f - np.roll(f, m, 0)) ** 2))
    return f - f[0, 0]


def spline(f):
    """Coefficients of the interpolating cubic B-spline."""
    n = f.shape[0]
    d = (4 + 2 * np.cos(np.fft.fftfreq(n) * 2 * np.pi)) / 6
    return np.ascontiguousarray(np.fft.ifft2(np.fft.fft2(f) / (d[:, None] * d[None, :])).real)


def lib():
    so = os.path.join(os.environ.get("TMPDIR", "/tmp"), "flow_%d.so" % os.getuid())
    if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(HERE + "/flow.c"):
        subprocess.run(["gcc", "-O3", "-march=native", "-fopenmp", "-shared", "-fPIC", HERE + "/flow.c", "-o", so, "-lm"], check=True)
    L = ctypes.CDLL(so)
    P = np.ctypeslib.ndpointer(np.float64, flags="C")
    L.walk.argtypes = [P, ctypes.c_int, ctypes.c_double, ctypes.c_double, ctypes.c_long, P, ctypes.c_long, ctypes.c_long, ctypes.c_uint64, P]
    return L


def walk(c, nu, dt, x0, nout, every, seed=1):
    x = np.array(x0, float).reshape(-1, 2).copy()
    out = np.empty((len(x), nout, 2))
    lib().walk(c, c.shape[0], nu, dt, len(x), x, nout, every, seed, out)
    return out
