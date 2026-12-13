# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for QM3-op1.tex (ensembles for quantum vector spaces).

Inequalities are tested on random finite matrices and, for the count operator,
in the Hermite basis; series by explicit sums with tail bounds.  This checks the
formulas, not the proofs.

Run:  python3 QM3-op1-check.py
"""
import math
from fractions import Fraction
import mpmath as mp
import numpy as np
import sympy as sp

rng = np.random.default_rng(31)
TOL = 1e-9


def cplx(*shape):
    return rng.normal(size=shape) + 1j*rng.normal(size=shape)


def density(dim, rank):
    g = cplx(dim, rank)
    r = g @ g.conj().T
    return r/np.trace(r).real


def entropy(rho):
    p = np.linalg.eigvalsh(rho)
    p = p[p > 1e-15]
    return float(-(p*np.log(p)).sum())


def trace_norm(a):
    return float(np.linalg.svd(a, compute_uv=False).sum())


def mean(A, rho):
    """M_A(rho) = tr A^dagger A rho"""
    return float(np.trace(A.conj().T @ A @ rho).real)


# ------------------------------------------------------------------ Lemma 1(1)
for _ in range(200):
    dim, n = int(rng.integers(2, 7)), int(rng.integers(1, 4))
    As = [cplx(dim, dim) for _ in range(n)]
    B = np.eye(dim) + sum(a.conj().T @ a for a in As)
    v = cplx(dim)
    lhs = np.linalg.norm(B @ v)**2
    rhs = np.linalg.norm(v)**2 + 2*sum(np.linalg.norm(a @ v)**2 for a in As)
    assert lhs >= rhs*(1 - TOL)
print('ok   ||Bv||^2 >= ||v||^2 + 2 sum ||A_i v||^2')

# ------------------------------------------------------------------ M_A: decomposition, bound on A rho
for _ in range(200):
    dim, n = int(rng.integers(2, 7)), int(rng.integers(1, 8))
    A = cplx(dim, dim)
    q = rng.dirichlet(np.ones(n))
    phi = [cplx(dim) for _ in range(n)]
    phi = [f/np.linalg.norm(f) for f in phi]
    rho = sum(qi*np.outer(f, f.conj()) for qi, f in zip(q, phi))
    M = mean(A, rho)
    assert abs(M - sum(qi*np.linalg.norm(A @ f)**2 for qi, f in zip(q, phi))) < TOL*max(1, M)
    assert trace_norm(A @ rho) <= math.sqrt(M)*(1 + TOL)
print('ok   M_A does not depend on the decomposition; ||A rho||_1 <= M_A^(1/2)')

# ------------------------------------------------------------------ tail bound in the completion theorem
for _ in range(200):
    dim = int(rng.integers(3, 8))
    B, sigma = cplx(dim, dim), density(dim, dim)
    lam, u = np.linalg.eigh(B.conj().T @ B)
    L = float(rng.choice(lam))*float(rng.uniform(0.5, 1.2))
    high = u[:, lam > L] @ u[:, lam > L].conj().T
    low = np.eye(dim) - high
    assert trace_norm(B @ high @ sigma)**2 <= mean(B.conj().T @ B, sigma)/L*(1 + TOL) + TOL
    assert np.linalg.norm(B @ low, 2) <= math.sqrt(L)*(1 + TOL) + TOL
print('ok   ||B(1-E_L) sigma||_1^2 <= M_{B^dagger B}(sigma)/L')

# ------------------------------------------------------------------ weights under the count condition
# one degree of freedom, N = k + 1/2, p = 2: tr N^-2 = pi^2/2
dim = 60
nu = np.arange(dim) + 0.5
trN = math.pi**2/2
for _ in range(50):
    g = np.diag(np.exp(-0.4*np.arange(dim))) @ cplx(dim, dim)
    rho = g @ g.conj().T
    rho /= np.trace(rho).real
    p = np.sort(np.linalg.eigvalsh(rho))[::-1]
    for l in (1, 2, 4, 6):
        c = np.linalg.norm(np.diag(nu**l) @ rho, 2)
        i = np.arange(1, dim + 1)
        assert np.all(p <= c*(trN/i)**(l/2)*(1 + TOL) + 1e-12)
print('ok   p_i <= ||N^l rho|| (tr N^-p / i)^(l/p)')

# ------------------------------------------------------------------ count condition passes to Delta
# ||S v|| <= C ||R v|| for all v (S, R positive) gives the eigenvalues s_i <= C r_i
# and tr R^-1 <= C tr S^-1
for _ in range(200):
    dim = int(rng.integers(2, 8))
    S, R = (g @ g.conj().T + 0.05*np.eye(dim) for g in (cplx(dim, dim), cplx(dim, dim)))
    C = np.linalg.norm(S @ np.linalg.inv(R), 2)
    s_, r_ = np.linalg.eigvalsh(S), np.linalg.eigvalsh(R)
    assert np.all(s_ <= C*r_*(1 + 1e-7))
    assert (1/r_).sum() <= C*(1/s_).sum()*(1 + 1e-7)
print('ok   ||Sv|| <= C||Rv|| gives tr R^-1 <= C tr S^-1')

# ------------------------------------------------------------------ momentum alone
# 2^-n m_n with m_n = ceil(2^n/n^2) lies between 1/n^2 and 1/n^2 + 2^-n
K = 4000
m = [-((-2**n)//n**2) for n in range(1, K + 1)]
w = [Fraction(mn, 2**n) for n, mn in zip(range(1, K + 1), m)]
assert all(Fraction(1, n*n) <= x <= Fraction(1, n*n) + Fraction(1, 2**n)
           for n, x in zip(range(1, K + 1), w))
s = math.fsum(float(x) for x in w)
lo, hi = s + 1/(K + 1), s + 1/K + 1e-15            # tail of sum 1/n^2
assert round(lo, 3) == round(hi, 3) == 1.69
# first moment: partial sums exceed the harmonic series
part = 0.0
for n, x in zip(range(1, K + 1), w):
    part += n*float(x)
assert part >= math.fsum(1/n for n in range(1, K + 1)) - TOL
assert sp.summation(1/sp.Symbol('n', positive=True, integer=True), (sp.Symbol('n', positive=True, integer=True), 1, sp.oo)) == sp.oo
# P^k rho is bounded: 2^-n (n+1)^k has a maximum and tends to zero
n = sp.symbols('n', positive=True)
for k in range(1, 9):
    assert sp.limit((n + 1)**k/2**n, n, sp.oo) == 0
print('ok   momentum alone: 1/c = %.4f, first moment diverges, P^k rho bounded' % lo)

# weights 1/(i log^2 i): sum converges, entropy diverges (integral tests)
x = sp.symbols('x', positive=True)
assert sp.integrate(1/(x*sp.log(x)**2), (x, 3, sp.oo)).is_finite
assert sp.integrate(1/(x*sp.log(x)), (x, 3, sp.oo)) == sp.oo
# -p log p >= p log i for p = 1/(i log^2 i), i >= 3
assert all(math.log(i*math.log(i)**2) >= math.log(i) for i in range(3, 10000))
print('ok   weights 1/(i log^2 i): summable, infinite entropy')

# ------------------------------------------------------------------ entropy bound and the thermal ensemble
for _ in range(200):
    dim = int(rng.integers(2, 8))
    A, rho = cplx(dim, dim), density(dim, int(rng.integers(1, dim + 1)))
    T = A.conj().T @ A
    lam, u = np.linalg.eigh(T)
    Z = np.exp(-lam).sum()
    assert entropy(rho) <= mean(A, rho) + math.log(Z) + TOL
    th = (u*np.exp(-lam)/Z) @ u.conj().T
    p = np.exp(-lam)/Z
    assert abs(-(p*np.log(p)).sum() - mean(A, th) - math.log(Z)) < 1e-7
    for E in lam:
        assert (lam <= E).sum() <= math.exp(E)*Z*(1 + TOL)
# the same on a subspace F: form ||Av||^2 restricted to F
for _ in range(100):
    dim = 8
    A = cplx(dim, dim)
    f, _r = np.linalg.qr(cplx(dim, 3))
    lam, u = np.linalg.eigh(f.conj().T @ A.conj().T @ A @ f)
    phi = f @ u
    Z = np.exp(-lam).sum()
    rho = (phi*np.exp(-lam)/Z) @ phi.conj().T
    p = np.exp(-lam)/Z
    assert abs(-(p*np.log(p)).sum() - mean(A, rho) - math.log(Z)) < 1e-7
print('ok   S <= M_A + log Z, equality for the thermal ensemble, n_A(E) <= e^E Z')

# ------------------------------------------------------------------ beta l^2 >= l - 1/(4 beta)
l, b = sp.symbols('lambda beta', positive=True)
assert sp.simplify(b*l**2 - l + 1/(4*b) - b*(l - 1/(2*b))**2) == 0
print('ok   beta lambda^2 - lambda + 1/(4 beta) is a square')

# ------------------------------------------------------------------ levels nu_j = log(j+1)
J = 20000
s = math.fsum(math.exp(-math.log(j + 1)**2) for j in range(1, J + 1))
# tail: int_{J}^oo e^{-log^2 x} dx = int_{log J}^oo e^{u-u^2} du
tail = float(mp.quad(lambda u: mp.e**(u - u*u), [mp.log(J), mp.inf]))
assert tail < 1e-10 and round(s, 2) == 1.24
# sum nu_j^-p diverges: (j+1)/log(j+1)^p -> oo, so the terms exceed 1/(j+1) eventually
for p in range(1, 12):
    assert sp.limit(x/sp.log(x)**p, x, sp.oo) == sp.oo
print('ok   levels log(j+1): sum exp(-nu^2) = %.4f, sum nu^-p = oo' % s)

# ------------------------------------------------------------------ cutting out a point (l = 1)
# N(chi_e f) - N f for f = exp(-r^2/2) and chi = smooth step between r = 1/2 and r = 1
r, e = sp.symbols('r epsilon', positive=True)
t = 2*r - 1
chi = sp.expand(t**3*(10 - 15*t + 6*t**2))            # C^2 step, enough for the Laplacian
assert [chi.subs(r, sp.Rational(1, 2)), chi.subs(r, 1)] == [0, 1]
assert all(sp.diff(chi, r, k).subs(r, v) == 0 for k in (1, 2) for v in (sp.Rational(1, 2), 1))
f = sp.exp(-r**2/2)


def defect(d, eps):
    """|| N(chi_eps f) - N f ||^2 without the area of the unit sphere"""
    lap = lambda g: sp.diff(g, r, 2) + (d - 1)/r*sp.diff(g, r)
    N = lambda g: (r**2*g - lap(g))/2
    c = chi.subs(r, r/eps)
    inner = sp.lambdify(r, N(f)**2*r**(d - 1), 'mpmath')
    shell = sp.lambdify(r, (N(c*f) - N(f))**2*r**(d - 1), 'mpmath')
    return mp.quad(inner, [0, eps/2]) + mp.quad(shell, [eps/2, eps])


# the decomposition into three terms
d = sp.symbols('d', positive=True)
g = sp.Function('g')(r)
h = sp.Function('h')(r)
lap = lambda u: sp.diff(u, r, 2) + (d - 1)/r*sp.diff(u, r)
Nop = lambda u: (r**2*u - lap(u))/2
assert sp.simplify(Nop(h*g) - Nop(g) - ((h - 1)*Nop(g) - sp.diff(h, r)*sp.diff(g, r) - lap(h)*g/2)) == 0
for dd in (3, 5, 6, 7):
    a, b2 = defect(dd, sp.Rational(1, 100)), defect(dd, sp.Rational(1, 1000))
    slope = float(mp.log(a/b2)/mp.log(10))
    assert abs(slope - (dd - 4)) < 0.02                # squared norm of order eps^(d-4)
    print('     d = %d: ||N(chi f) - N f||^2 ~ eps^%.3f' % (dd, slope))
print('ok   the cut-off error tends to zero for d >= 5')
print('all checks passed')
