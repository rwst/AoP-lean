# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for Chapter 4 of hydrogen.tex. Exact, except section 5, which is numerical. a = E_h = hbar = m = 1."""
import math

import sympy as sp

failed = 0


def ok(name, cond):
    global failed
    failed += not cond
    print("  ok  " if cond else "  FAIL", name)


def zero(e):
    return sp.simplify(e) == 0


x, y, z = X = sp.symbols("x y z", real=True)
r, e, k, b, B = sp.symbols("r epsilon k b B", positive=True)
R = sp.sqrt(x**2 + y**2 + z**2)
I = sp.I
u = sp.Function("u")(*X)
W = sp.Function("W")(*X)


def grad(g):
    return [sp.diff(g, q) for q in X]


def lap(g):
    return sum(sp.diff(g, q, 2) for q in X)


def dot(p, q):
    return sum(i*j for i, j in zip(p, q))


def ham(g):
    return -lap(g)/2 - g/R


print("1. The operators")
A = [-B*y/2, B*x/2, 0]          # (1/2) B x r for B along z


def pa(j, g):
    return -I*sp.diff(g, X[j]) + A[j]*g


L3 = -I*(x*sp.diff(u, y) - y*sp.diff(u, x))
ok("(P + A)^2/2 = P^2/2 + B L_3/2 + B^2(x^2+y^2)/8",
   zero(sp.expand(sum(pa(j, pa(j, u)) for j in range(3))/2 - (-lap(u)/2 + B*L3/2 + B**2*(x**2 + y**2)*u/8))))
g = R**2
ok("sum P_j r^2 P_j = (r^2 P^2 + P^2 r^2)/2 + 3",
   zero(sp.expand(-sum(sp.diff(g*sp.diff(u, q), q) for q in X) + (g*lap(u) + lap(g*u))/2 - 3*u)))
g4 = sp.expand(R**4)
ok("i[P^2/2, r^4] = 2(r^2 x.P + P.x r^2)",
   zero(sp.expand(I*(-lap(g4*u) + g4*lap(u))/2
                  - 2*(-I)*(R**2*dot(X, grad(u)) + sum(sp.diff(q*R**2*u, q) for q in X)))))
H1 = ham(u) + W*u
ok("(H+W)^2 - H^2 = 2WH + W^2 - (2 grad W.grad + lap W)/2",
   zero(sp.expand(ham(H1) + W*H1 - ham(ham(u)) - 2*W*ham(u) - W**2*u + (2*dot(grad(W), grad(u)) + lap(W)*u)/2)))

print("2. From the finite to the point nucleus")
s = sp.symbols("s", positive=True)      # r = epsilon s
ok("int (1/r - 1/sqrt(r^2+e^2))^2 d^3x = 2 pi (4-pi) e",
   zero(sp.limit(sp.integrate(sp.expand((1 - s/sp.sqrt(s**2 + 1))**2), s), s, sp.oo)
        - sp.integrate(sp.expand((1 - s/sp.sqrt(s**2 + 1))**2), s).subs(s, 0) - (4 - sp.pi)/2))
ok("int |grad W_e|^2 d^3x = 3 pi^2/(4 e)",
   zero(4*sp.pi*sp.integrate(s**4/(1 + s**2)**3, (s, 0, sp.oo)) - 3*sp.pi**2/4))
ok("int (1+b^2k^2)^(-2) d^3k = pi^2/b^3", zero(4*sp.pi*sp.integrate(s**2/(1 + s**2)**2, (s, 0, sp.oo)) - sp.pi**2))
# sup|v| <= (2pi)^(-3/2) (pi^2/b^3)^(1/2) (|v| + b^2|lap v|); b = 1/2 and |lap v| <= 4|Hv| + 16|v|
q0 = sp.sqrt(sp.pi**2/sp.Rational(1, 8))/(2*sp.pi)**sp.Rational(3, 2)
ok("sup |v| <= pi^(-1/2) (5|v| + |Hv|)", zero(q0 - 1/sp.sqrt(sp.pi)) and sp.Rational(16, 4) + 1 == 5)
ok("the constant sqrt(2(4-pi))", zero(sp.sqrt(2*sp.pi*(4 - sp.pi))*q0 - sp.sqrt(2*(4 - sp.pi))))
# with p = |lap v|, q = |v|: 2 sqrt(pq) <= p/4 + 4q; and p <= 2|Hv| + 2(p/4 + 4q) gives p <= 4|Hv| + 16q
p, q, h = sp.symbols("p q h", positive=True)
ok("|a lap v| <= 4|Hv| + 16|v|", zero(p**2/4 + 4*q**2 - 2*p*q - (p/2 - 2*q)**2)
   and zero(sp.solve(sp.Eq(p, 2*h + 2*(p/4 + 4*q)), p)[0] - 4*h - 16*q))
f = 1 - s/sp.sqrt(1 + s**2)             # r(1/r - 1/sqrt(r^2+e^2)) at r = e s
ok("1/r - 1/sqrt(r^2+e^2) <= e^2/2r^3: (1 - 1/2s^2)^2 (1+s^2) <= s^2 where 2s^2 > 1",
   zero(sp.expand(s**2 - (1 - 1/(2*s**2))**2*(1 + s**2)) - (3*s**2 - 1)/(4*s**4)))
c1 = 1/sp.pi
ok("the constants 5/2 and 2 in the shift of the lowest level", zero(2*sp.pi*c1 + sp.Rational(1, 2) - sp.Rational(5, 2)))
ok("coefficient 3 pi^2 |psi_0(0)|^2 = 3 pi", zero(4*3*sp.pi**2/4*c1 - 3*sp.pi))

print("3. Clark's states")
rho = sp.sqrt(r**2 + e**2)
for l in range(4):
    v = r**l*(l + 2 + rho)*sp.exp(-rho/(l + 2))
    hv = -(sp.diff(v, r, 2) + 2*sp.diff(v, r)/r - l*(l + 1)*v/r**2)/2 - v/rho
    res = sp.simplify(((hv + v/(2*sp.Integer(l + 2)**2))/v).subs(e, sp.sqrt(2*sp.Integer(l + 2)**3)))
    ok(f"l = {l}: energy -1/2(l+2)^2 at e^2 = 2(l+2)^3", res == 0)

print("4. Bound states alone")
ok("sum n^2 exp(-b n) = e^b(e^b+1)/(e^b-1)^3",
   all(abs(sum(n*n*math.exp(-t*n) for n in range(1, 400)) - math.exp(t)*(math.exp(t) + 1)/(math.exp(t) - 1)**3) < 1e-9
       for t in (0.5, 1.0, 2.0)))

print("5. Numerics: ground state of H_e, r = e sinh(t), Runge-Kutta")


def ground(eps, n=3000, rmax=20.0):
    """Energy, <P^4> and e<P^6>, from u'' = 2(W-E)u with the variable t."""
    dt = math.asinh(rmax/eps)/n
    rr, jj = [], []
    for i in range(2*n + 1):
        rr.append(eps*math.sinh(i*dt/2))
        jj.append(eps*math.cosh(i*dt/2))        # dr/dt; also sqrt(r^2 + e^2)

    def shoot(E, keep=False):
        a0, a1, out = 0.0, 1.0, [(0.0, 1.0)]    # u, du/dr
        c = [2*(-1/w - E)*w for w in jj]
        for i in range(n):
            j0, jm, j1 = jj[2*i], jj[2*i + 1], jj[2*i + 2]
            c0, cm, cc = c[2*i], c[2*i + 1], c[2*i + 2]
            k1, l1 = j0*a1, c0*a0
            k2, l2 = jm*(a1 + dt*l1/2), cm*(a0 + dt*k1/2)
            k3, l3 = jm*(a1 + dt*l2/2), cm*(a0 + dt*k2/2)
            k4, l4 = j1*(a1 + dt*l3), cc*(a0 + dt*k3)
            a0 += dt*(k1 + 2*k2 + 2*k3 + k4)/6
            a1 += dt*(l1 + 2*l2 + 2*l3 + l4)/6
            if keep:
                out.append((a0, a1))
            elif a0 < 0:
                return -1.0
        return out if keep else a0
    lo, hi = -0.5, -0.1
    for _ in range(48):
        mid = (lo + hi)/2
        lo, hi = (mid, hi) if shoot(mid) > 0 else (lo, mid)
    E = (lo + hi)/2
    norm = p4 = p6 = 0.0
    cut = min(n, int(math.asinh(14/eps)/dt))
    for i, (a0, a1) in enumerate(shoot(E, True)[:cut]):
        ri, w = rr[2*i], jj[2*i]
        if i == 0:
            continue
        fac = (4 if i % 2 else 2)*dt/3*w
        G = 2*(E + 1/w)
        # P^2 phi = G u/r; derivative of G u/r with respect to r, times r
        d = -2*ri/w**3*a0 + G*(a1 - a0/ri)
        norm, p4, p6 = norm + fac*a0**2, p4 + fac*(G*a0)**2, p6 + fac*d**2
    return E, p4/norm, eps*p6/norm


eps = [4.0, 0.1, 0.01, 0.001, 0.0001]
data = [ground(t, 1500 if t > 1 else 3000, 45.0 if t > 1 else 20.0) for t in eps]
for t, (E, p4, p6) in zip(eps, data):
    print(f"       e = {t:<7} E = {E:.8f}  <P^4> = {p4:.4f}  e<P^6> = {p6:.4f}")
ok("e = 4: the energy is -1/8", abs(data[0][0] + 1/8) < 1e-6)
ok("0 <= E_1(e) - E_1 <= e^2 (5/2 + 2 log(1/e)) for e <= 1",
   all(-1e-10 <= E + 0.5 <= t*t*(2.5 + 2*math.log(1/t)) + 1e-10 for t, (E, _, _) in zip(eps[1:], data[1:])))
ok("this bound needs e <= 1: it fails at e = 4", data[0][0] + 0.5 > 16*(2.5 + 2*math.log(1/4)))
gap4 = [5 - v[1] for v in data[1:]]
gap6 = [3*math.pi - v[2] for v in data[1:]]
ok("<P^4> -> 5", all(m < n/3 for n, m in zip(gap4, gap4[1:])) and abs(gap4[-1]) < 0.01)
ok("e<P^6> -> 3 pi = 9.4248", all(m < n/3 for n, m in zip(gap6, gap6[1:])) and abs(gap6[-1]) < 0.02)

print("ALL OK" if not failed else f"{failed} FAILED")
raise SystemExit(failed > 0)
