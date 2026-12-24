# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for Chapter 3 of hydrogen.tex. Exact, except section 5, which is numerical. a = E_h = hbar = m = 1."""
import numpy as np
import sympy as sp
from sympy.physics.hydrogen import R_nl

failed = 0


def ok(name, cond):
    global failed
    failed += not cond
    print("  ok  " if cond else "  FAIL", name)


def zero(e):
    return sp.simplify(e) == 0


x, y, z = X = sp.symbols("x y z", real=True)
r, s, b = sp.symbols("r s beta", positive=True)
R = sp.sqrt(x**2 + y**2 + z**2)


def grad(g):
    return [sp.diff(g, q) for q in X]


def lap(g):
    return sum(sp.diff(g, q, 2) for q in X)


def dot(u, v):
    return sum(p*q for p, q in zip(u, v))


def ham(g):
    return -lap(g)/2 - g/R


print("1. The operators")
phi = sp.exp(-1/(2*R**2))
Xt = [q*phi for q in X]
F = R**2*sp.exp(-1/R**2)
ok("sum of X~_i^2 is f", zero(dot(Xt, Xt) - F))
g = sp.Function("g")(*X)
h = sp.Function("h")(*X)
u = sp.Function("u")(*X)
ok("[g, [H, h]] = grad g . grad h",
   zero(sp.expand(g*(ham(h*u) - h*ham(u)) - (ham(h*g*u) - h*ham(g*u)) - dot(grad(g), grad(h))*u)))
G = sp.Function("G", real=True)(*X)
ok("G H G = (G^2 H + H G^2)/2 + |grad G|^2/2",
   zero(sp.expand(G*ham(G*u) - (G**2*ham(u) + ham(G**2*u))/2 - dot(grad(G), grad(G))*u/2)))
# g_1 = X~_1, g_(n+1) = grad g_n . grad X~_1 is phi^n times a rational function with leading term (n-1)! x^n/r^(6(n-1))
good, gn = True, Xt[0]
t = sp.symbols("t", positive=True)
for n in range(1, 4):
    lead = sp.simplify((gn/phi**n).subs({x: t*sp.Rational(1, 3), y: t*sp.Rational(2, 3), z: t*sp.Rational(2, 3)}))
    good &= sp.limit(lead*t**(6*(n - 1) - n), t, 0) == sp.factorial(n - 1)*sp.Rational(1, 3)**n
    gn = sp.simplify(dot(grad(gn), grad(Xt[0]))/phi**(n + 1))*phi**(n + 1)
ok("iterated commutators g_n: factor phi^n, leading term (n-1)! x^n/r^(6(n-1)); n <= 3", good)
fr = r**2*sp.exp(-1/r**2)
q = (sp.diff(fr, r)**2/fr).subs(r, 1/sp.sqrt(s))
ok("|grad f|^2 = 4 (1+s)^2 e^(-s) f with s = 1/r^2, at most (16/e) f",
   zero(q - 4*(1 + s)**2*sp.exp(-s)) and sp.solve(sp.diff(q, s), s) == [1] and zero(q.subs(s, 1) - 16/sp.E))
ok("r e^(-1/2r^2) is strictly increasing", zero(sp.diff(r*sp.exp(-1/(2*r**2)), r) - (1 + 1/r**2)*sp.exp(-1/(2*r**2))))

print("2. Count and entropy")
osc = sp.exp(-R**2)
ok("P^2/4 + r^2: ground state e^(-r^2), value 3/2; first excited 5/2",
   zero(-lap(osc)/4 + R**2*osc - sp.Rational(3, 2)*osc)
   and zero(-lap(x*osc)/4 + R**2*x*osc - sp.Rational(5, 2)*x*osc))
osc2 = sp.exp(-R**2/sp.sqrt(2))
ok("P^2/2 + r^2: value (3/2) sqrt 2", zero(-lap(osc2)/2 + R**2*osc2 - 3*sp.sqrt(2)/2*osc2))
w = sp.symbols("w", positive=True)
ser = sp.series(1/(1 - w)**3, w, 0, 9).removeO()
ok("tr exp(-beta N_0) = (2 sinh(beta/2))^-3: levels k+3/2 with (k+1)(k+2)/2 states",
   all(ser.coeff(w, k) == sp.Rational((k + 1)*(k + 2), 2) for k in range(9))
   and zero(((2*sp.sinh(b/2))**-3 - sp.exp(-3*b/2)/(1 - sp.exp(-b))**3).rewrite(sp.exp)))
nu = sp.symbols("nu", positive=True)
bb = sp.log((nu + 1)/nu)                     # beta at the mean number nu per direction
S = bb*3*(nu + sp.Rational(1, 2)) - 3*sp.log(2*sp.sinh(bb/2)).rewrite(sp.exp)
S0 = 3*((nu + 1)*sp.log(nu + 1) - nu*sp.log(nu))
ok("the minimum over beta is 3 s(nu)", all(abs(sp.N((S - S0).subs(nu, v), 30)) < 1e-25 for v in (sp.Rational(1, 7), 1, 13)))
ok("... where the derivative in beta is zero",
   zero((3*(nu + sp.Rational(1, 2)) - sp.Rational(3, 2)*sp.coth(b/2)).subs(b, bb).rewrite(sp.exp)))
r2 = sp.integrate(4*r**4*sp.exp(-2*r), (r, 0, sp.oo))
ok("ground state: mean of r^2 is 3, so the bound is 3 s(2/3)",
   r2 == 3 and (-sp.Rational(1, 2) + r2 + 1)/3 - sp.Rational(1, 2) == sp.Rational(2, 3))
ok("3 s(2/3) = 3.37, or 4.9 bits",
   abs(sp.N(S0.subs(nu, sp.Rational(2, 3))) - 3.37) < 0.01 and abs(sp.N(S0.subs(nu, sp.Rational(2, 3))/sp.log(2)) - 4.9) < 0.05)

print("3. Ehrenfest's equations for a mixture of 1s and 2p")
# v = (c e^(-i E1 t) psi_1s + d e^(-i E2 t) psi_2pz); only the cross terms contribute
one = 2*sp.exp(-r)
two = r*sp.exp(-r/2)/sp.sqrt(24)
ang = 1/sp.sqrt(3)                             # <Y00| cos |Y10>
I = lambda e: sp.integrate(sp.expand(e), (r, 0, sp.oo))
zc = ang*I(one*two*r**3)                       # <1s|z|2p>
pz = ang*I(one*(sp.diff(two, r) + 2*two/r)*r**2)  # <1s| d_z |2p>
fz = ang*I(one*two)                            # <1s| z/r^3 |2p>
w21 = -sp.Rational(1, 8) + sp.Rational(1, 2)
# <1s|[H, z]|2p> = (E1-E2) <1s|z|2p>, and [H, z] = -d_z
ok("<1s|d_z|2p> = (E2-E1) <1s|z|2p>", zero(pz - w21*zc))
ok("<1s|z/r^3|2p> = (E2-E1)^2 <1s|z|2p>", zero(fz - w21**2*zc))

print("4. Bound states")
ok("mean of r^2 in level n is at most C n^4: r^2 = n^2(5n^2+1-3l(l+1))/2 for n <= 4",
   all(zero(sp.integrate(sp.expand(R_nl(n, l, r)**2*r**4), (r, 0, sp.oo))
            - sp.Rational(n**2*(5*n**2 + 1 - 3*l*(l + 1)), 2)) for n in range(1, 5) for l in range(n)))

print("5. Numerics on a radial grid")


def radial(l, n, L, pot):
    d = L/(n + 1)
    rr = d*np.arange(1, n + 1)
    return rr, (np.diag(1/d**2 + l*(l + 1)/(2*rr**2) - 1/rr + pot(rr))
                - np.diag(np.full(n - 1, 0.5/d**2), 1) - np.diag(np.full(n - 1, 0.5/d**2), -1))


levels = []
for l in range(9):
    rr, A = radial(l, 700, 8.0, lambda q: q**2*np.exp(-1/q**2) + 2)
    levels += [e for e in np.linalg.eigvalsh(A)[:8] for _ in range(2*l + 1)]
levels = np.sort(levels)[:84]
n0 = np.repeat(np.arange(7) + 1.5, [(k + 1)*(k + 2)//2 for k in range(7)])
n2 = np.sqrt(2)*n0 + 2
ok(f"the first 84 eigenvalues of N ({levels[0]:.2f} to {levels[-1]:.2f}) lie between those of N_0 and of the upper oscillator",
   np.all(levels > n0) and np.all(levels < n2))
rr, A = radial(0, 900, 60.0, lambda q: 0*q)
e, U = np.linalg.eigh(A)
worst = 1.0
for c, k in ((6.0, 2.0), (3.0, -1.0), (10.0, 0.5)):
    v = np.exp(-(rr - c)**2/2 + 1j*k*rr)
    v = v/np.linalg.norm(v)
    co = U.T@v
    en = np.sum(e*abs(co)**2)
    r0 = np.sqrt(np.sum(rr**2*abs(v)**2))
    for tt in np.linspace(0, 8, 33):
        vt = U@(np.exp(-1j*e*tt)*co)
        worst = min(worst, r0 + 2*tt*np.sqrt(en + 1) - np.sqrt(np.sum(rr**2*abs(vt)**2)) + 1e-9)
ok("size: sqrt<r^2>_t <= sqrt<r^2>_0 + 2 t sqrt((<H>+E_h)/m) on three orbits", worst >= 0)

print("ALL OK" if not failed else f"{failed} FAILED")
raise SystemExit(failed > 0)
