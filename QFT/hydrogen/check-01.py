# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for Chapter 1 of hydrogen.tex. Exact arithmetic, except the numerical constants."""
from fractions import Fraction as F
from math import factorial, log, pi

import sympy as sp

failed = 0


def ok(name, cond):
    global failed
    failed += not cond
    print("  ok  " if cond else "  FAIL", name)


# Ground state, with units
r, hb, m, ka = sp.symbols("r hbar m kappa", positive=True)
a = hb**2/(m*ka)
Eh = ka/a
psi = sp.exp(-r/a)/sp.sqrt(sp.pi*a**3)


def lap(g):
    return sp.diff(g, r, 2) + 2*sp.diff(g, r)/r


def ham(g):
    return -hb**2/(2*m)*lap(g) - ka*g/r


ok("H psi_0 = -(E_h/2) psi_0", sp.simplify(ham(psi) + Eh/2*psi) == 0)
norm = sp.integrate(4*sp.pi*r**2*psi**2, (r, 0, sp.oo))
ok("psi_0 is normalized", sp.simplify(norm - 1) == 0)
q = sp.expand(sp.simplify(lap(psi)/psi)**2*r**2)
P4 = sp.integrate(sp.expand(4*sp.pi*hb**4*q*psi**2), (r, 0, sp.oo))
ok("mean of P^4 in psi_0 is 5 hbar^4/a^4", sp.simplify(P4 - 5*hb**4/a**4) == 0)

# The 1/r term of H g for g = g0 + g1 r + g2 r^2
g0, g1, g2 = sp.symbols("g0 g1 g2")
c = sp.expand(r*ham(g0 + g1*r + g2*r**2)).subs(r, 0)
ok("1/r term of H g is -(hbar^2 g1/m + kappa g0)", sp.expand(c + hb**2*g1/m + ka*g0) == 0)
ok("it vanishes exactly for g1 = -g0/a", sp.simplify(sp.solve(c, g1)[0] + g0/a) == 0)
x, y, z = sp.symbols("x y z", real=True)
R = sp.sqrt(x**2 + y**2 + z**2)
ok("sum of the squares of X~_i is r^2 exp(-a^2/r^2)",
   sp.simplify(sum((s*sp.exp(-a**2/(2*R**2)))**2 for s in (x, y, z)) - R**2*sp.exp(-a**2/R**2)) == 0)


# First power of the energy with an infinite mean, from the behaviour at the nucleus. Atomic units.
# A state of angular momentum l is a series {power of r: coefficient} times a spherical harmonic.
# r^s is square integrable at 0 for s > -3/2; its kinetic energy is finite for s > -1/2.
def H(g, l):
    h = {}
    for s, co in g.items():
        h[s-2] = h.get(s-2, 0) - F(s*(s+1) - l*(l+1), 2)*co
        h[s-1] = h.get(s-1, 0) - co
    return {s: co for s, co in h.items() if co != 0 and s < 8}  # cut-off far above the terms used


def first_infinite(g, l, kmax=5):
    for k in range(kmax + 1):
        s = min(g)
        if s <= -1.5:
            return 2*k
        if s <= -0.5:
            return 2*k + 1
        g = H(g, l)
    return None


def expo(c, p=0):  # r^p exp(-c r)
    return {p + n: F(-c)**n/factorial(n) for n in range(24)}


gauss = {2*n: F((-1)**n, factorial(n)) for n in range(14)}
ok("ground state: no infinite mean up to H^11", first_infinite(expo(1), 0) is None)
ok("Gaussian: H^3 is the first infinite mean", first_infinite(gauss, 0) == 3)
ok("ground state of charge 2: H^3 is the first infinite mean", first_infinite(expo(2), 0) == 3)
# (H + F z)^3 psi_0 = F H^2 z psi_0 + square integrable terms. So the mean of its square is infinite
# if the mean of H^4 in z psi_0 is.
ok("z psi_0: H^4 is the first infinite mean", first_infinite(expo(1, 1), 1) == 4)
# The other terms: H z H psi_0 and z H^2 psi_0 are multiples of H z psi_0 and z psi_0;
# H z^2 psi_0, z H z psi_0 and z^3 psi_0 are bounded at the nucleus (z^2 = r^2/3 + a part with l = 2).
ok("H z psi_0 and H z^2 psi_0 are bounded at the nucleus",
   min(H(expo(1, 1), 1)) >= 0 and min(H(expo(1, 2), 0)) >= 0 and min(H(expo(1, 2), 2)) >= 0)

# Numerical constants: CODATA 2022, SI units
hbar, me, e = 1.054571817e-34, 9.1093837139e-31, 1.602176634e-19
eps0, clight, rp = 8.8541878188e-12, 299792458.0, 8.4075e-16
k = e**2/(4*pi*eps0)
a0 = hbar**2/(me*k)
lc = hbar/(me*clight)
ok(f"a = {a0*1e9:.4f} nm, E_h = {k/a0/e:.2f} eV", abs(a0*1e9 - 0.0529) < 5e-5 and abs(k/a0/e - 27.2) < 0.05)
ok(f"binding energy E_h/2 = {k/a0/e/2:.2f} eV", abs(k/a0/e/2 - 13.6) < 0.05)
ok(f"hbar/(m_e c) = {lc*1e15:.1f} fm = {lc/rp:.0f} proton radii", abs(lc*1e15 - 386) < 0.5 and lc/rp > 400)
ok(f"1/ln 2 = {1/log(2):.3f}", abs(1/log(2) - 1.443) < 5e-4)

print("ALL OK" if not failed else f"{failed} FAILED")
raise SystemExit(failed > 0)
