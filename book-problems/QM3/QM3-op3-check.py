# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for QM3-op3.tex (the ensemble space of a quantum vector space).

Operator inequalities are tested on random finite matrices; closed formulas are
compared with sympy or with sums.  This checks the formulas, not the proofs.

Run:  python3 QM3-op3-check.py
"""
import math
import numpy as np
import sympy as sp

rng = np.random.default_rng(33)
TOL = 1e-9


def cplx(*shape):
    return rng.normal(size=shape) + 1j*rng.normal(size=shape)


def density(dim, rank):
    g = cplx(dim, rank)
    r = g @ g.conj().T
    return r/np.trace(r).real


def trace_norm(a):
    return float(np.linalg.svd(a, compute_uv=False).sum())


def mean(A, rho):
    """M_A(rho) = tr A rho A^dagger"""
    return float(np.trace(A @ rho @ A.conj().T).real)


def parts(T):
    w, u = np.linalg.eigh(T)
    return (u*np.clip(w, 0, None)) @ u.conj().T, (u*np.clip(-w, 0, None)) @ u.conj().T


def S(rho):
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-14]
    return float(-(w*np.log(w)).sum())


def I(p):
    return 0.0 if p in (0, 1) else -p*math.log(p) - (1 - p)*math.log(1 - p)


def rnd():
    dim = int(rng.integers(3, 8))
    return dim, density(dim, int(rng.integers(1, dim + 1))), density(dim, int(rng.integers(1, dim + 1)))


# ------------------------------------------------------------------ cut-off with a projector
for _ in range(300):
    dim, rho, _s = rnd()
    q = np.linalg.qr(cplx(dim, dim))[0][:, :int(rng.integers(1, dim))]
    E = q @ q.conj().T
    Q = np.eye(dim) - E
    mid = trace_norm(Q @ rho) + trace_norm(E @ rho @ Q)
    assert trace_norm(rho - E @ rho @ E) <= mid*(1 + TOL)
    assert mid <= 2*math.sqrt(np.trace(Q @ rho).real)*(1 + TOL)
print('ok   ||rho - E rho E||_1 <= 2 (tr (1-E) rho)^(1/2)')

# ------------------------------------------------------------------ a phase that polynomials do not see
# exact: the polynomial words act locally, so the cross term has an empty support
x = sp.symbols('x', real=True)
bump = lambda a, b: (x - a)**6*(b - x)**6          # times the indicator of (a, b); smooth enough for order 4
iv = [(-3, -2), (1, 3)]
f = [bump(*i)/sp.sqrt(sp.integrate(bump(*i)**2, (x, *i))) for i in iv]
words = [lambda u: x*u, lambda u: x**2*u, lambda u: -sp.diff(u, x, 2), lambda u: -x*sp.diff(x*u, x, 2),
         lambda u: sp.diff(u, x, 4), lambda u: -sp.I*(x*sp.diff(u, x) + sp.diff(x*u, x))/2]
xs = np.linspace(-4, 4, 160001)
dx = xs[1] - xs[0]


def grid(expr, i):
    v = sp.lambdify(x, expr, 'numpy')(xs)*np.ones_like(xs, dtype=complex)
    return np.where((xs > iv[i][0]) & (xs < iv[i][1]), v, 0)


g0, g1 = grid(f[0], 0), grid(f[1], 1)
for w in words:
    Ag0, Ag1 = grid(sp.expand(w(f[0])), 0), grid(sp.expand(w(f[1])), 1)
    vals = []
    for th in (0, 0.7, 2.0, math.pi):
        psi, Apsi = (g0 + np.exp(1j*th)*g1)/math.sqrt(2), (Ag0 + np.exp(1j*th)*Ag1)/math.sqrt(2)
        vals.append(np.sum(psi.conj()*Apsi)*dx)
        flip = 2*(np.sum(psi.conj()*g0)*np.sum(g1.conj()*psi)*dx*dx).real
        assert abs(flip - math.cos(th)) < 1e-8
    assert np.ptp(np.real(vals)) < 1e-9*max(1, abs(vals[0]))
print('ok   averages of polynomials do not depend on the phase, the flip has the average cos(theta)')

# ------------------------------------------------------------------ positive and negative part
for _ in range(400):
    dim, rho, sig = rnd()
    r, s = rng.uniform(0, 2, 2)
    T = r*rho - s*sig
    A = cplx(dim, dim)
    Tp, Tm = parts(T)
    bound = trace_norm(A.conj().T @ A @ T)
    assert max(mean(A, Tp), mean(A, Tm)) <= bound*(1 + TOL)
    assert np.all(np.linalg.eigvalsh(Tp) <= r*np.linalg.eigvalsh(rho) + TOL)
    D = rho - sig
    Dp, Dm = parts(D)
    assert np.allclose(rho + Dm, sig + Dp)
    assert abs(np.trace(Dp).real - trace_norm(D)/2) < TOL
print('ok   M_A(T_+-) <= ||A^dagger A T||_1, eigenvalues of T_+, common dilution')

nu0, nun = sp.symbols('nu0 nun', positive=True)
c2, s2 = nun/(nu0 + nun), nu0/(nu0 + nun)          # tan^2 alpha = nu0/nun
ratio = 2*sp.sqrt(c2*s2)*(nu0 + nun)/2/(2*(c2*nu0 + s2*nun))
assert sp.simplify(ratio - (nu0 + nun)/(4*sp.sqrt(nu0*nun))) == 0
for n in (1, 5, 60):
    v0, v1 = 0.5, n + 0.5
    al = math.atan(math.sqrt(v0/v1))
    a, b = np.array([math.cos(al), math.sin(al)]), np.array([math.cos(al), -math.sin(al)])
    Nn = np.diag([v0, v1])
    Tp, _t = parts(np.outer(a, a) - np.outer(b, b))
    assert np.allclose(Tp, math.sin(2*al)*np.full((2, 2), 0.5))
    assert abs(np.trace(Nn @ Tp)/(a @ Nn @ a + b @ Nn @ b) - (v0 + v1)/(4*math.sqrt(v0*v1))) < TOL
print('ok   mean of N in T_+ against the means in rho and sigma')

# ------------------------------------------------------------------ one semi-norm bounds others
for _ in range(300):
    dim, rho, sig = rnd()
    A1, A2 = cplx(dim, dim), cplx(dim, dim)
    B = np.eye(dim) + A1.conj().T @ A1 + A2.conj().T @ A2
    T = rho - rng.uniform(0, 2)*sig
    for L, R in ((A1, A2), (A1, A1), (A1, np.eye(dim))):
        assert trace_norm(L @ T @ R.conj().T) <= trace_norm(B @ T @ B.conj().T)*(1 + TOL)
print('ok   ||A_1 T A_2^dagger||_1 <= ||B T B^dagger||_1')

# ------------------------------------------------------------------ small admixtures: distance and entropy converge, M_A does not
for j in (10, 10**3, 10**5):
    # rho = h_0 of the oscillator, A = N, psi_j = h_j
    q = 1/(j + 0.5)**2
    rho_j = np.diag([1 - q, q])
    assert S(rho_j) <= I(q) + TOL and abs(trace_norm(rho_j - np.diag([1., 0]))/2 - q) < TOL
    assert abs((1 - q)*0.25 + q*(j + 0.5)**2 - 1.25) <= 0.25*q + TOL
print('ok   tau_V is strictly finer than the topology of distance and entropy')

# ------------------------------------------------------------------ small portions that carry one unit of entropy
for _ in range(200):
    dim = int(rng.integers(6, 30))
    rho, tau = density(dim, int(rng.integers(1, 6))), density(dim, dim)
    q = 1/S(tau)
    assert q < 1
    s = S((1 - q)*rho + q*tau)
    assert (1 - q)*S(rho) + 1 - TOL <= s <= (1 - q)*S(rho) + 1 + I(q) + TOL
print('ok   (1-q) S(rho) + 1 <= S((1-q) rho + q tau) <= (1-q) S(rho) + 1 + I(q) for q = 1/S(tau)')

# ------------------------------------------------------------------ embedding: portions inversely proportional to the cost
for _ in range(200):
    dim, n = 30, int(rng.integers(2, 20))
    rho0, C = density(dim, 6), cplx(dim, dim)*rng.uniform(0.1, 1)
    v = np.linalg.qr(cplx(dim, n))[0]
    p = rng.dirichlet(np.ones(n))
    eps = rng.uniform(0.01, 1)
    pure = [np.outer(v[:, i], v[:, i].conj()) for i in range(n)]
    cost = [mean(C, r_) + 1 for r_ in pure]
    ti = [eps/c_ for c_ in cost]
    for a, r_ in zip(ti, pure):
        one = (1 - a)*rho0 + a*r_
        assert trace_norm(C @ (one - rho0) @ C.conj().T) <= a*(mean(C, r_) + mean(C, rho0))*(1 + TOL)
        assert abs(S(one) - S(rho0)) <= a*S(rho0) + I(a) + TOL
    tau = sum(a*r_ for a, r_ in zip(p, pure))
    t = eps/(mean(C, tau) + 1)
    w = [t*a/b for a, b in zip(p, ti)]
    assert abs(sum(w) - 1) < TOL and abs(sum(a*b for a, b in zip(w, ti)) - t) < TOL
    mixed = sum(a*((1 - b)*rho0 + b*r_) for a, b, r_ in zip(w, ti, pure))
    assert np.allclose(mixed, (1 - t)*rho0 + t*tau)
    assert S(mixed) >= t*S(tau) - TOL
print('ok   selection of the portions t_i with the weights t p_i/t_i gives (1-t) rho_0 + t tau')

# ------------------------------------------------------------------ the entropy on a bounded set
for _ in range(400):
    dim, e, a = rnd()
    p = rng.uniform(0, 0.999)
    d = abs(S(p*e + (1 - p)*a) - S(e))                # the text has d < 1
    assert (1 - p)*S(a) <= (1 - p)*S(e) + d + TOL
    assert (1 - p)*S(a) >= (1 - p)*S(e) - d - I(p) - TOL
print('ok   bounds of the entropy on a set that is bounded around e')

# ------------------------------------------------------------------ the values log log k: compact, but no entropy condition
y = sp.symbols('y', positive=True)                    # y = log log k, log k = e^y
for m in (1, 2, 5):
    assert sp.limit((1 + y**m)**2*sp.exp(-y), y, sp.oo) == 0
print('ok   |q(log log k)|^2 = o(log k) for polynomials q')

# ------------------------------------------------------------------ high levels with small probabilities; the real line
for n in (1, 2, 5, 20, 40):
    p = [sp.Rational(1, 2**k) for k in range(1, n + 1)]
    P = sum(p)
    EN = sum(a*(2**k + sp.Rational(1, 2)) for k, a in enumerate(p, 1))/P
    assert EN == (n + P/2)/P and EN >= n
    ent = -sum(float(a/P)*math.log(float(a/P)) for a in p)
    assert ent <= 2*math.log(2) + TOL
    s = sum(a*(-1)**k*2**k for k, a in enumerate(p, 1))
    assert s == (-1 if n % 2 else 0) and abs(s/P) <= 2
print('ok   partial mixtures of the levels h_(2^k): two bits, E[N] >= n; partial sums on the real line')

# ------------------------------------------------------------------ hydrogen ground state
r, p = sp.symbols('r p', positive=True)               # units a = hbar = 1
u = sp.exp(-r)/sp.sqrt(sp.pi)
lap = sp.simplify(sp.diff(r**2*sp.diff(u, r), r)/r**2)
assert sp.integrate(4*sp.pi*r**2*lap**2, (r, 0, sp.oo)) == 5          # <P^4> = ||P^2 u||^2
dens = 8/(sp.pi**2*(1 + p**2)**4)                     # momentum density
assert sp.simplify(sp.integrate(4*sp.pi*p**2*dens, (p, 0, sp.oo))) == 1
assert sp.simplify(sp.integrate(4*sp.pi*p**6*dens, (p, 0, sp.oo))) == 5
assert sp.limit(p**2*p**6*dens, p, sp.oo) == 8/sp.pi**2               # integrand of <P^6> does not decrease to 0
print('ok   hydrogen ground state: <P^4> = 5, <P^6> infinite')
print('all checks passed')
