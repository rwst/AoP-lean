# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for QM2.tex (the spectral theorem on quantum vector spaces).

Run:  python3 QM2-check.py
"""
import sympy as sp
from sympy import symbols, exp, sqrt, pi, oo, integrate, simplify, binomial, Rational, factorial
import mpmath as mp

# ------------------------------------------------------------------ count of states
# N = (1/2) sum_i (X_i^2/l^2 + l^2 P_i^2/hbar^2) has eigenvalues |alpha| + n/2.
# n(E) = #{alpha : |alpha| + n/2 <= E} = binom(floor(E - n/2) + n, n)
for n in (1, 2, 3):
    for E in (10, 40, 160):
        k = sp.floor(E - Rational(n, 2))
        count = binomial(k + n, n)
        brute = sum(1 for a in __import__('itertools').product(range(int(k) + 1), repeat=n)
                    if sum(a) <= k) if E <= 40 else count
        assert brute == count
    # leading term E^n/n!
    Es = symbols('E', positive=True)
    lead = sp.limit(binomial(Es + n, n)/(Es**n/factorial(n)), Es, oo)
    assert lead == 1
print('ok   n(E) = binom(floor(E - n/2) + n, n) ~ E^n / n!')

# phase-space volume of {N <= E}: ball of radius sqrt(2E) in 2n dimensionless
# coordinates times hbar^n; divided by (2 pi hbar)^n it is E^n/n!
Es, hbar = symbols('E hbar', positive=True)
for n in (1, 2, 3, 4):
    ball = pi**n/factorial(n)*(sqrt(2*Es))**(2*n)       # volume of the 2n-ball
    assert simplify(ball*hbar**n/(2*pi*hbar)**n - Es**n/factorial(n)) == 0
print('ok   volume of {N <= E} / (2 pi hbar)^n = E^n / n!')

# tr N^{-p} for one degree of freedom, p = 2:  sum (k + 1/2)^{-2} = pi^2/2
k = symbols('k', integer=True, nonnegative=True)
assert simplify(sp.summation((k + Rational(1, 2))**-2, (k, 0, oo)) - pi**2/2) == 0
assert sp.summation(1/(k + Rational(1, 2)), (k, 0, oo)) == oo
print('ok   one degree of freedom: tr N^-2 = pi^2/2, tr N^-1 = infinity')

# ------------------------------------------------------------------ the bound of the theorem
# |psi(x)| <= G(x) ||N psi|| with G(x)^2 = sum_k nu_k^-2 h_k(x)^2  (p = 2, l = 1)
mp.mp.dps = 30
K = 80


def hermite_functions(x, K):
    """Orthonormal Hermite functions h_0..h_{K-1} at x, by the stable recurrence."""
    h = [mp.pi**mp.mpf(-0.25)*mp.e**(-x*x/2)]
    if K > 1:
        h.append(mp.sqrt(2)*x*h[0])
    for j in range(2, K):
        h.append(mp.sqrt(mp.mpf(2)/j)*x*h[j-1] - mp.sqrt(mp.mpf(j-1)/j)*h[j-2])
    return h


coef = [mp.mpf((-1)**j)/(j + 1)**3 for j in range(K)]          # a test state in V
nu = [mp.mpf(j) + mp.mpf(1)/2 for j in range(K)]
normN = mp.sqrt(sum((nu[j]*coef[j])**2 for j in range(K)))    # ||N psi||
for x in (mp.mpf(0), mp.mpf('0.7'), mp.mpf(2), mp.mpf(5)):
    h = hermite_functions(x, K)
    psi = sum(coef[j]*h[j] for j in range(K))
    G = mp.sqrt(sum(h[j]**2/nu[j]**2 for j in range(K)))
    assert abs(psi) <= G*normN
print('ok   |psi(x)| <= G(x) ||N psi|| at sample points')

# ------------------------------------------------------------------ momentum alone
# phi_eps in the momentum representation: Gaussian of width eps.
p, eps, hb = symbols('p epsilon hbar', positive=True)
phi = (pi*eps**2)**Rational(-1, 4)*exp(-p**2/(2*eps**2))
assert simplify(integrate(phi**2, (p, -oo, oo)) - 1) == 0
for j in (1, 2, 3):
    normPj2 = integrate(p**(2*j)*phi**2, (p, -oo, oo))
    assert simplify(normPj2/eps**(2*j)).is_number                 # ||P^j phi||^2 = c_j eps^(2j)
assert sp.limit(phi.subs(p, 0), eps, 0, '+') == oo                # amplitude at p = 0 diverges
# position spread: X = i hbar d/dp in the momentum representation
normX2 = integrate((hb*sp.diff(phi, p))**2, (p, -oo, oo))
assert simplify(normX2 - hb**2/(2*eps**2)) == 0
print('ok   momentum alone: ||P^j phi|| -> 0, phi(0) -> infinity, ||X phi|| = hbar/(sqrt(2) eps)')

# ------------------------------------------------------------------ a symmetric element that is no generator
# T = X^3 P + P X^3 on S(R):  T psi = -i hbar (2 x^3 psi' + 3 x^2 psi).
# Solutions of T* psi = -i kappa psi and T* psi = +i kappa psi on x > 0:
x, kap = symbols('x kappa', positive=True)
a = kap/(4*hb)
for sign, square_integrable in ((-1, True), (1, False)):
    psi = x**Rational(-3, 2)*exp(sign*a/x**2)
    lhs = -sp.I*hb*(2*x**3*sp.diff(psi, x) + 3*x**2*psi)
    assert simplify(lhs - sign*sp.I*kap*psi) == 0
    norm = integrate(psi**2, (x, 0, oo))
    assert (norm.is_finite is True) == square_integrable or (norm == oo and not square_integrable)
print('ok   X^3 P + P X^3: deficiency solutions x^(-3/2) exp(-+ kappa/(4 hbar x^2))')
print('all checks passed')
