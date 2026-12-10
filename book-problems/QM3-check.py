# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for QM3.tex (ensembles for Schwartz spaces), one degree of freedom.

N = (X^2/l^2 + l^2 P^2/hbar^2)/2 with values nu_k = k + 1/2 on the Hermite
functions h_k.  Matrices are in the Hermite basis, truncated where exact.

Run:  python3 QM3-check.py
"""
import itertools
import numpy as np
import sympy as sp

rng = np.random.default_rng(3)

# ------------------------------------------------------------------ operators in the Hermite basis
def ladder(dim):
    a = np.zeros((dim, dim))
    for k in range(1, dim):
        a[k-1, k] = np.sqrt(k)
    return a


def XP(dim, ell=1.0, hbar=1.0):
    a = ladder(dim)
    X = ell*(a + a.T)/np.sqrt(2)
    P = (hbar/ell)*(a - a.T)/(1j*np.sqrt(2))
    return X, P


# ------------------------------------------------------------------ Lemma (bounds)
# ||X^n P^m phi|| <= l^n (hbar/l)^m 2^(r/2) ||(N + r)^(r/2) phi||,  r = n + m
K = 12
for ell, hbar in ((1.0, 1.0), (0.3, 2.0), (5.0, 0.1)):
    for n, m in itertools.product(range(4), repeat=2):
        r = n + m
        dim = K + r + 1                              # exact for phi in span(h_0..h_K)
        X, P = XP(dim, ell, hbar)
        nu = np.arange(dim) + 0.5
        for _ in range(20):
            phi = np.zeros(dim, complex)
            phi[:K+1] = rng.normal(size=K+1) + 1j*rng.normal(size=K+1)
            lhs = np.linalg.norm(np.linalg.matrix_power(X, n) @ np.linalg.matrix_power(P, m) @ phi)
            rhs = ell**n*(hbar/ell)**m*2**(r/2)*np.linalg.norm((nu + r)**(r/2)*phi)
            assert lhs <= rhs*(1 + 1e-12)
print('ok   ||X^n P^m phi|| <= l^n (hbar/l)^m 2^(r/2) ||(N+r)^(r/2) phi||')

# ------------------------------------------------------------------ Lemma (mixtures)
# M_k(rho) = sum_i q_i <phi_i| N^k phi_i> for a mixture of non-orthogonal unit vectors
dim = 30
nu = np.arange(dim) + 0.5
vecs = [rng.normal(size=dim) + 1j*rng.normal(size=dim) for _ in range(7)]
vecs = [w/np.linalg.norm(w) for w in vecs]
q = rng.random(7); q /= q.sum()
rho = sum(qi*np.outer(w, w.conj()) for qi, w in zip(q, vecs))
for k in range(5):
    Mk = np.sum(nu**k*np.real(np.diag(rho)))
    mix = sum(qi*np.sum(nu**k*abs(w)**2) for qi, w in zip(q, vecs))
    assert abs(Mk - mix) < 1e-9*max(1, Mk)
print('ok   M_k(rho) = sum_i q_i <phi_i|N^k phi_i> for non-orthogonal mixtures')

# ------------------------------------------------------------------ kernel estimate
# sum_{a,b} (nu_a + nu_b)^(2k) |rho_ab|^2 <= 2^(2k+1) M_2k(rho)
for k in range(4):
    lhs = np.sum((nu[:, None] + nu[None, :])**(2*k)*abs(rho)**2)
    M2k = np.sum(nu**(2*k)*np.real(np.diag(rho)))
    assert lhs <= 2**(2*k+1)*M2k*(1 + 1e-12)
print('ok   sum (nu_a+nu_b)^2k |rho_ab|^2 <= 2^(2k+1) M_2k')

# ------------------------------------------------------------------ entropy bound
# S(rho) <= beta M_1(rho) + log Z(beta),  Z = 1/(2 sinh(beta/2)); equality for thermal states
p = np.linalg.eigvalsh(rho); p = p[p > 1e-15]
S = -np.sum(p*np.log(p))
M1 = np.sum(nu*np.real(np.diag(rho)))
for beta in (0.05, 0.3, 1.0, 3.0):
    assert S <= beta*M1 - np.log(2*np.sinh(beta/2)) + 1e-9
smax = (M1 + 0.5)*np.log(M1 + 0.5) - (M1 - 0.5)*np.log(M1 - 0.5)
assert S <= smax + 1e-9
b, M = sp.symbols('beta M', positive=True)
bstar = sp.log((M + sp.Rational(1, 2))/(M - sp.Rational(1, 2)))      # minimiser
val = bstar*M - sp.log(2*sp.sinh(bstar/2))
closed = (M + sp.Rational(1, 2))*sp.log(M + sp.Rational(1, 2)) - (M - sp.Rational(1, 2))*sp.log(M - sp.Rational(1, 2))
for Mv in (sp.Rational(3, 4), 2, 17):
    assert abs(sp.N((val - closed).subs(M, Mv), 30)) < sp.Float(10)**-25
    assert abs(sp.N(sp.diff(b*M - sp.log(2*sp.sinh(b/2)), b).subs(b, bstar).subs(M, Mv), 30)) < sp.Float(10)**-25
print('ok   S(rho) <= beta M_1 + log Z(beta), minimum (M+1/2)log(M+1/2) - (M-1/2)log(M-1/2)')

# ------------------------------------------------------------------ examples
qq, k = sp.symbols('q', positive=True), sp.symbols('k', integer=True, nonnegative=True)
# thermal ensemble: weights (1-q) q^k
M1th = sp.summation((k + sp.Rational(1, 2))*(1 - qq)*qq**k, (k, 0, sp.oo))
assert sp.simplify(M1th.subs(qq, sp.Rational(1, 3)) - (sp.Rational(1, 2) + sp.Rational(1, 3)/(1 - sp.Rational(1, 3)))) == 0
# its Wigner function is normalised
x, pp, ell, hb, tt = sp.symbols('x p ell hbar t', positive=True)
Wig = tt/(sp.pi*hb)*sp.exp(-tt*(x**2/ell**2 + ell**2*pp**2/hb**2))
assert sp.simplify(sp.integrate(Wig, (x, -sp.oo, sp.oo), (pp, -sp.oo, sp.oo)) - 1) == 0
# weights 6/(pi^2 i^2) on h_i: first moment diverges
i = sp.symbols('i', integer=True, positive=True)
assert sp.summation(i**-2, (i, 1, sp.oo)) == sp.pi**2/6
assert sp.summation((i + sp.Rational(1, 2))/i**2, (i, 1, sp.oo)) == sp.oo
# Lorentzian wave function: normalisable, <X^2> finite, <X^4> infinite
psi2 = 1/(1 + x**2)**2
assert sp.integrate(psi2, (x, -sp.oo, sp.oo)).is_finite
assert sp.integrate(x**2*psi2, (x, -sp.oo, sp.oo)).is_finite
assert sp.integrate(x**4*psi2, (x, -sp.oo, sp.oo)) == sp.oo
# a density operator with infinite entropy: p_i ~ 1/(i log^2 i)
ii = sp.symbols('ii', positive=True)
assert sp.integrate(1/(ii*sp.log(ii)**2), (ii, 2, sp.oo)).is_finite          # weights summable
assert sp.integrate(1/(ii*sp.log(ii)), (ii, 2, sp.oo)) == sp.oo              # -p log p not summable
print('ok   examples: thermal, weights i^-2, Lorentzian, infinite entropy')
print('all checks passed')
