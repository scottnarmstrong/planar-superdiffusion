/* Particles in the flow (d2 psi, -d1 psi) of a periodic stream function plus noise.
   psi is interpolated by a cubic B-spline (coefficients c, period n), so the velocity is a smooth, exactly divergence-free field. */
#include <math.h>
#include <stdint.h>
typedef struct { uint64_t s; } rng;
static double U(rng *r) { r->s ^= r->s << 13; r->s ^= r->s >> 7; r->s ^= r->s << 17; return ((r->s >> 11) + 0.5) / 9007199254740992.0; }
static void gauss(rng *r, double *a, double *b) { double u = sqrt(-2 * log(U(r))), v = 6.283185307179586 * U(r); *a = u * cos(v); *b = u * sin(v); }
static void w(double t, double *b, double *d) {
  double s = 1 - t;
  b[0] = s * s * s / 6; b[1] = (4 - 6 * t * t + 3 * t * t * t) / 6; b[2] = (4 - 6 * s * s + 3 * s * s * s) / 6; b[3] = t * t * t / 6;
  d[0] = -s * s / 2; d[1] = (-4 * t + 3 * t * t) / 2; d[2] = (4 * s - 3 * s * s) / 2; d[3] = t * t / 2;
}
static double eval(const double *c, int n, double x, double y, double *px, double *py) {
  double fx = floor(x), fy = floor(y), bx[4], dx[4], by[4], dy[4], v = 0, gx = 0, gy = 0;
  long i0 = (long)fx, j0 = (long)fy; w(x - fx, bx, dx); w(y - fy, by, dy);
  for (int a = 0; a < 4; a++) {
    long i = ((i0 + a - 1) % n + n) % n; double r = 0, q = 0;
    for (int b = 0; b < 4; b++) { long j = ((j0 + b - 1) % n + n) % n; r += c[i * n + j] * by[b]; q += c[i * n + j] * dy[b]; }
    v += bx[a] * r; gx += dx[a] * r; gy += bx[a] * q;
  }
  *px = gx; *py = gy; return v;
}
/* np particles from (x[2p], x[2p+1]); steps of length dt; positions are written to out every `every` steps (nout of them) */
void walk(const double *c, int n, double nu, double dt, long np, double *x, long nout, long every, uint64_t seed, double *out) {
#pragma omp parallel for schedule(static)
  for (long p = 0; p < np; p++) {
    rng r = {88172645463325252ULL ^ (seed * 1000003ULL + 7919ULL * (uint64_t)(p + 1)) * 2654435761ULL}; for (int k = 0; k < 20; k++) U(&r);
    double X = x[2 * p], Y = x[2 * p + 1], s = sqrt(2 * nu * dt), a, b, g1, g2, h1, h2;
    for (long o = 0; o < nout; o++) {
      for (long k = 0; k < every; k++) { /* midpoint rule for the flow, then the noise */
        eval(c, n, X, Y, &g1, &g2); eval(c, n, X + 0.5 * dt * g2, Y - 0.5 * dt * g1, &h1, &h2);
        X += dt * h2; Y -= dt * h1; gauss(&r, &a, &b); X += s * a; Y += s * b;
      }
      out[2 * (p * nout + o)] = X; out[2 * (p * nout + o) + 1] = Y;
    }
    x[2 * p] = X; x[2 * p + 1] = Y;
  }
}
