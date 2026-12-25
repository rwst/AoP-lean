# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for Chapter 5 of hydrogen.tex. Exact, except section 4, which is numerical. a = E_h = hbar = m = 1."""
import numpy as np
import sympy as sp

failed = 0


def ok(name, cond):
    global failed
    failed += not cond
    print("  ok  " if cond else "  FAIL", name)


def zero(e):
    return sp.simplify(sp.expand(e)) == 0


def zero3(e):
    """zero test for sums of derivatives of f with coefficients in x, y, z and powers of R: normal form by z^2 = R^2 - x^2 - y^2"""
    rho = sp.Symbol("rho", positive=True)
    s2 = x**2 + y**2 + z**2
    e = e.doit().replace(lambda t: t.is_Pow and t.base == s2, lambda t: rho**(2*t.exp))
    d = {t: sp.Dummy() for t in e.atoms(sp.Derivative, sp.Function)}
    e = sp.expand(sp.expand(e.xreplace(d))*rho**20)
    return sp.rem(sp.Poly(e, z), sp.Poly(z**2 - rho**2 + x**2 + y**2, z)).as_expr().expand() == 0


x, y, z = X = sp.symbols("x y z", real=True)
r, lam = sp.symbols("r lambda", positive=True)
R = sp.sqrt(x**2 + y**2 + z**2)
I = sp.I
f = sp.Function("f")(*X)


def P(i, g):
    return -I*sp.diff(g, X[i])


def L(i, g):
    j, k = (i + 1) % 3, (i + 2) % 3
    return X[j]*P(k, g) - X[k]*P(j, g)


def lap(g):
    return sum(sp.diff(g, q, 2) for q in X)


def H(g):
    return -lap(g)/2 - g/R


def A(i, g):
    j, k = (i + 1) % 3, (i + 2) % 3
    return (P(j, L(k, g)) - P(k, L(j, g)) - L(j, P(k, g)) + L(k, P(j, g)))/2 - X[i]*g/R


def L2(g):
    return sum(L(i, L(i, g)) for i in range(3))


print("1. The Runge-Lenz vector, on a general smooth function away from the nucleus")
ok("A_i = -x_i Lap + (x.grad) d_i + d_i - x_i/r",
   all(zero3(A(i, f) + X[i]*lap(f) - sum(q*sp.diff(f, X[i], q) for q in X) - sp.diff(f, X[i]) + X[i]*f/R) for i in range(3)))
ok("A_i psi_0 = 0", all(zero(A(i, sp.exp(-R))) for i in range(3)))
ok("[H, A_i] = 0", all(zero3(H(A(i, f)) - A(i, H(f))) for i in range(3)))
ok("[H, L_i] = 0", all(zero3(H(L(i, f)) - L(i, H(f))) for i in range(3)))
eps = sp.LeviCivita
ok("[L_i, L_j] = i eps L_k and [L_i, A_j] = i eps A_k",
   all(zero3(L(i, B(j, f)) - B(j, L(i, f)) - I*sum(eps(i, j, k)*B(k, f) for k in range(3)))
       for B in (L, A) for i in range(3) for j in range(3)))
ok("[A_i, A_j] = -2i eps H L_k",
   all(zero3(A(i, A((i + 1) % 3, f)) - A((i + 1) % 3, A(i, f)) + 2*I*H(L((i + 2) % 3, f))) for i in range(3)))
ok("L.A = A.L = 0", zero3(sum(L(i, A(i, f)) for i in range(3))) and zero3(sum(A(i, L(i, f)) for i in range(3))))
ok("A^2 = 1 + 2H(L^2 + 1)", zero3(sum(A(i, A(i, f)) for i in range(3)) - f - 2*H(L2(f) + f)))

ok("the zero test sees a wrong sign", not zero3(H(A(0, f)) - A(0, H(f)) + f/R**3))

print("2. The levels")
ok("(x + iy)^(n-1) e^(-r/n) has the energy -1/2n^2, n <= 5",
   all(zero(H(g) + g/(2*n**2)) for n in range(1, 6) for g in [(x + I*y)**(n - 1)*sp.exp(-R/n)]))
n, l2 = sp.symbols("n L2", positive=True)
e = -1/(2*n**2)
AA = 1 + 2*e*(l2 + 1)
ok("level n: A^2 = 1 - (L^2+1)/n^2, and L^2 + K^2 + 1 = n^2 with K^2 = A^2/2|e|",
   zero(AA - 1 + (l2 + 1)/n**2) and zero(l2 + AA/(-2*e) + 1 - n**2))

print("3. The radial equation")
Q, u = sp.Function("Q", positive=True)(r), sp.Function("u")(r)
up = sp.diff(u, r)
Jt = up**2/sp.sqrt(Q) + sp.sqrt(Q)*u**2 + sp.diff(Q, r)*Q**sp.Rational(-3, 2)*u*up/2
d = sp.diff(Jt, r).subs(sp.diff(u, r, 2), -Q*u)
ok("the derivative of J~", zero(d - sp.diff(sp.diff(Q, r)*Q**sp.Rational(-3, 2), r)*u*up/2))
c = sp.symbols("c0:4")
good = True
for l in range(4):
    chi = r**(-l - 1)
    g = sum(ci*r**(l + i) for i, ci in enumerate(c))
    # int chi (H g) r^2 dr - int (H chi) g r^2 dr = (1/2) lim_{r->0} r^2 (chi g' - chi' g)
    good &= zero(sp.limit(sp.expand(r**2*(chi*sp.diff(g, r) - sp.diff(chi, r)*g)), r, 0)/2 - sp.Rational(2*l + 1, 2)*c[0])
ok("term at the nucleus (2l+1) c_0/2 for the singular solution, l <= 3", good)
al = sp.symbols("alpha", positive=True)
v = sp.exp(-al*r)*(1 + r**2)
ok("... from the integration by parts, l = 0",
   zero(sp.integrate(sp.expand(sp.simplify(1/r*(-sp.diff(v, r, 2)/2 - sp.diff(v, r)/r)*r**2)), (r, 0, sp.oo)) - sp.Rational(1, 2)))


def phi(m):
    """regular solution with l = 0 at the level m, value 1 at the nucleus"""
    return sp.exp(-r/m)*sum(sp.rf(1 - m, k)/sp.rf(2, k)/sp.factorial(k)*(2*r/m)**k for k in range(m))


def overlap(m, q=lam):
    return 2*(q - 1)*(q - sp.Rational(1, m))**(m - 2)/(q + sp.Rational(1, m))**(m + 2)


ok("phi solves the radial equation with value 1 and slope -1 at r = 0, n <= 6",
   all(zero(-sp.diff(p, r, 2)/2 - sp.diff(p, r)/r - p/r + p/(2*m**2)) and p.subs(r, 0) == 1 and sp.diff(p, r).subs(r, 0) == -1
       for m in range(1, 7) for p in [phi(m)]))
ok("integral of (r phi)^2 = n^3/4, n <= 6",
   all(sp.integrate(sp.expand(r**2*phi(m)**2), (r, 0, sp.oo)) == sp.Rational(m**3, 4) for m in range(1, 7)))
ok("overlap with e^(-lambda r), n <= 6",
   all(zero(sp.integrate(sp.expand(r**2*phi(m)*sp.exp(-lam*r)), (r, 0, sp.oo)) - overlap(m)) for m in range(1, 7)))
# phi_00 = sum (-2r)^k/(k!(k+1)!), integrated term by term against r^2 e^(-lambda r)
lim = 2*(lam - 1)/lam**4*sp.exp(-2/lam)
ser = sum((-2)**j*sp.Integer(j + 2)/sp.factorial(j)/lam**(j + 3) for j in range(60))
ok("limit n -> oo, and the overlap with the solution at E = 0",
   all(abs(sp.N((lim - ser).subs(lam, q), 30)) < 1e-20 for q in (sp.Rational(1, 2), 1, 3))
   and all(abs(2*(q - 1)*(q - h)**(10**6 - 2)/(q + h)**(10**6 + 2)/sp.N(lim.subs(lam, q), 40) - 1) < 1e-4
            for h in [sp.Float("1e-6", 40)] for q in (sp.Float("0.5", 40), sp.Float(3, 40))))

print("4. The bound part after a sudden change of the charge, lambda = 1/2")


def truncated(M):
    """probability, and mean of r^2 times probability, in the levels n <= M"""
    s, w = np.polynomial.legendre.leggauss(2500)
    Rm = 4*M**2 + 60*M
    s = (s + 1)/2
    rr, ww = Rm*s**2, w*Rm*s
    tot = 0
    for m in range(1, M + 1):
        t = 2*rr/m
        p, q = np.ones_like(t), 2 - t                 # Laguerre polynomials L^1_0, L^1_1
        for j in range(1, m):
            p, q = q, ((2*j + 2 - t)*q - (j + 1)*p)/(j + 1)
        tot = tot + float(overlap(m, sp.Rational(1, 2)))*4/m**3*np.exp(-rr/m)*p/m
    return np.sum(ww*rr**2*tot**2)/2, np.sum(ww*rr**4*tot**2)/2


res = {M: truncated(M) for M in (20, 40, 80)}
direct = sum(4/m**3*float(overlap(m, sp.Rational(1, 2)))**2 for m in range(1, 81))/2
for M, (p, q) in res.items():
    print(f"       n <= {M}: probability {p:.5f}, <r^2> part {q:.2f}")
ok("the quadrature gives the sum of the probabilities of the levels", abs(direct - res[80][0]) < 1e-8)
ok("probability 0.974", abs(res[80][0] - 0.974) < 5e-4)
ok("<r^2> part 23, 34, 56: linear in n", [round(q) for _, q in res.values()] == [23, 34, 56]
   and abs((res[80][1] - res[40][1])/(res[40][1] - res[20][1]) - 2) < 0.05)

print("ALL OK" if not failed else f"{failed} FAILED")
raise SystemExit(failed > 0)
