# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for Chapter 2 of hydrogen.tex. Exact arithmetic throughout.

Sections 1 to 3 carry the units; from section 4 on a = E_h = 1.
"""
from fractions import Fraction as F
from math import factorial

import sympy as sp

failed = 0


def ok(name, cond):
    global failed
    failed += not cond
    print("  ok  " if cond else "  FAIL", name)


print("1. The ground state next to position and momentum")
x, y, z = sp.symbols("x y z", real=True)
r, p, hb, m, ka = sp.symbols("r p hbar m kappa", positive=True)
R = sp.sqrt(x**2 + y**2 + z**2)
a = hb**2/(m*ka)
Eh = ka/a
psi = sp.exp(-R/a)


def H3(g):
    return -hb**2/(2*m)*sum(sp.diff(g, s, 2) for s in (x, y, z)) - ka*g/R


def zero(e):
    return sp.simplify(e) == 0


dpsi = sp.diff(psi, x)
ok("H d_x psi_0 = -(E_h/2) d_x psi_0 - kappa x/r^3 psi_0", zero(H3(dpsi) + Eh/2*dpsi + ka*x/R**3*psi))
ok("H x psi_0 = -(E_h/2) x psi_0 - (hbar^2/m) d_x psi_0", zero(H3(x*psi) + Eh/2*x*psi + hb**2/m*dpsi))
g = sp.Function("g")(x, y, z)
P = -sp.I*hb*sp.diff(g, x)
ok("[H, x] = -(i hbar/m) P_x", zero(sp.expand(H3(x*g) - x*H3(g) + sp.I*hb/m*P)))
ok("[H, P_x] = i hbar kappa x/r^3",
   zero(sp.expand(H3(P) + sp.I*hb*sp.diff(H3(g), x) - sp.I*hb*ka*x/R**3*g)))


def lap(f):
    return sp.diff(f, r, 2) + 2*sp.diff(f, r)/r


w = sp.expand(sp.simplify(sp.sqrt(r)*lap(sp.sqrt(r)*sp.exp(-r))*sp.exp(r)))
ok("sqrt(r) P^2 sqrt(r) psi_0 has a term 1/r at the nucleus", sp.limit(w*r, r, 0) == sp.Rational(3, 4))

print("2. Momentum distribution")
p0 = hb/a
n1 = 8*p0**5/(sp.pi**2*(p**2 + p0**2)**4)
q = sp.symbols("q", positive=True)
phi = 4*sp.pi*hb/p*sp.integrate(r*sp.sin(q*r)*sp.exp(-r), (r, 0, sp.oo)).subs(q, p*a/hb)*a**2
phi = phi/sp.sqrt(sp.pi*a**3)/(2*sp.pi*hb)**sp.Rational(3, 2)
ok("ground state: n(p) = 8 p0^5/(pi^2 (p^2+p0^2)^4)", zero(phi**2 - n1))
al = sp.symbols("alpha")
moment = 8/(3*sp.pi)*sp.gamma((3 + al)/2)*sp.gamma((5 - al)/2)
n1a = 8/(sp.pi**2*(1 + p**2)**4)
ok("mean of |P|^alpha for alpha = -2, ..., 4, and 5 for alpha = 4",
   all(zero(sp.integrate(4*sp.pi*p**(2 + k)*n1a, (p, 0, sp.oo)) - moment.subs(al, k)) for k in range(-2, 5))
   and moment.subs(al, 4) == 5)
good = True
for n, Rn in ((1, 2*sp.exp(-r)), (2, (1 - r/2)*sp.exp(-r/2)/sp.sqrt(2)),
              (3, 2*(1 - 2*r/3 + 2*r**2/27)*sp.exp(-r/3)/sp.sqrt(27))):
    ft = sp.sqrt(2/sp.pi)/p*sp.integrate(sp.expand(Rn*r)*sp.sin(p*r), (r, 0, sp.oo))
    good &= zero(sp.limit(sp.simplify(ft**2/(4*sp.pi)*p**8), p, sp.oo) - 8/sp.pi*Rn.subs(r, 0)**2/(4*sp.pi))
ok("1s, 2s, 3s: p^8 n(p) -> (8/pi) |psi(0)|^2", good)

print("3. Constants")
t, l_ = sp.symbols("t l", real=True)
ok("weight inequality: |s+1/2-l| (s+1/2+l+1) >= 3/4 for s, l >= 0",
   min(abs(F(2*s + 1, 2) - l)*(F(2*s + 1, 2) + l + 1) for s in range(40) for l in range(40)) == F(3, 4))
ok("H + E_h - P^2/4m = atom of mass 2m, raised by its ground state energy",
   zero(sp.Rational(1, 2)*(2*m)*ka**2/hb**2 - Eh))

print("4. The conditions at the nucleus")
# States are polynomials in r times spherical harmonics. c[n] is the coefficient of r^(l+n).


def T(c, l, Z=1, W=None):
    """Coefficients of H v; W = {even power: coefficient} is a radial potential."""
    out = [-F((k + 2)*(2*l + k + 3), 2)*c[k + 2] - Z*c[k + 1] for k in range(len(c) - 2)]
    for i, wi in (W or {}).items():
        for k in range(i, len(out)):
            out[k] += wi*c[k - i]
    return out


def tau(c, l, Z=1):
    return Z*c[0] + (l + 1)*c[1]


def conditions(c, l, K, Z=1, W=None):
    out = []
    for _ in range(K):
        out.append(tau(c, l, Z))
        c = T(c, l, Z, W)
    return out


cs = sp.symbols("c0:8")
good = True
for l in range(4):
    v = sum(ci*r**(l + i) for i, ci in enumerate(cs))
    e = sp.expand(-(lap(v) - l*(l + 1)*v/r**2)/2 - v/r)
    good &= sp.expand(e.coeff(r, l - 1) + tau(cs, l)) == 0
    good &= all(sp.expand(e.coeff(r, l + k) - co) == 0 for k, co in enumerate(T(cs, l)))
ok("the map T and the condition tau, l <= 3", good)
KM, LM = 9, 6


def beta(l, K, Z=1):
    """Rows of coefficients of the first K conditions."""
    N = 2*K
    cols = [conditions([F(i == n) for i in range(N + 1)], l, K, Z) for n in range(N)]
    return [[cols[n][k] for n in range(N)] for k in range(K)]


good = top = scal = True
for l in range(LM):
    B, B3 = beta(l, KM), beta(l, KM, 3)
    for k in range(1, KM + 1):
        row = [(-1)**(k - 1)*b for b in B[k - 1]]
        good &= all((b > 0) if k - 1 <= n <= 2*k - 1 else (b == 0) for n, b in enumerate(row))
        pr = F(l + 1)
        for i in range(1, k):
            pr *= F((2*i + 1)*(2*l + 2*i + 2), 2)
        top &= row[2*k - 1] == pr
        scal &= all((-1)**(k - 1)*B3[k - 1][n] == row[n]*F(3)**(2*k - 1 - n) for n in range(k - 1, 2*k))
ok(f"condition k: positive multiples of c_(k-1), ..., c_(2k-1) only; k <= {KM}, l < {LM}", good)
ok("coefficient of c_(2k-1)", top)
ok("charge Z: factor Z^(2k-1-n)", scal)
good = True
for l in range(LM):
    c0, c2 = F(3), F(7)
    c1 = -c0/(l + 1)
    c3 = -((3*l + 4)*c2 + c1)/(3*(l + 1)*(l + 2))
    good &= conditions([c0, c1, c2, c3, F(0)], l, 2) == [0, 0]
ok("c_1 and c_3 from c_0 and c_2", good)


def bound(n, l, N):
    c = [F(1), F(-1, l + 1)]
    for k in range(N - 2):
        c.append(-2*(c[k + 1] - F(1, 2*n*n)*c[k])/((k + 2)*(2*l + k + 3)))
    return c


ok("bound states n <= 6 satisfy conditions 1 to 8; the series is the known one for 2s",
   all(not any(conditions(bound(n, l, 18), l, 8)) for n in range(1, 7) for l in range(n))
   and bound(2, 0, 4) == [1, -1, F(3, 8), F(-1, 12)])
ok("even coefficients of l+1, ..., l+6 are independent",
   all(sp.Matrix(6, 6, lambda i, j: sp.Rational(*bound(l + 1 + i, l, 12)[2*j].as_integer_ratio())).det() != 0
       for l in range(4)))

print("5. The first infinite mean")
# A function is {(l, s): coefficient of r^s P_l(cos)}.


def Hf(f, cut):
    h = {}
    for (l, s), co in f.items():
        h[l, s - 2] = h.get((l, s - 2), 0) - F((s - l)*(s + l + 1), 2)*co
        h[l, s - 1] = h.get((l, s - 1), 0) - co
    return {k: co for k, co in h.items() if co and k[1] < cut}


def first_infinite(op, f, kmax=9):
    """First k with an infinite mean of op^k. r^s is in L^2 for s >= -1; its gradient for s >= 0."""
    for k in range(kmax):
        s = min((s for _, s in f), default=99)
        if s <= -2:
            return 2*k
        if s == -1:
            return 2*k + 1
        f = op(f)
    return None


N, CUT = 40, 6
ex = {(0, n): F((-1)**n, factorial(n)) for n in range(N)}


def H0(f):
    return Hf(f, CUT + 14)


def timesz(f):
    h = {}
    for (l, s), co in f.items():
        h[l + 1, s + 1] = h.get((l + 1, s + 1), 0) + F(l + 1, 2*l + 1)*co
        if l:
            h[l - 1, s + 1] = h.get((l - 1, s + 1), 0) + F(l, 2*l + 1)*co
    return {k: co for k, co in h.items() if co}


def timesr2(f):
    return {(l, s + 2): co for (l, s), co in f.items()}


def comb(*terms):
    h = {}
    for c, f in terms:
        for k, co in f.items():
            h[k] = h.get(k, 0) + c*co
    return {k: co for k, co in h.items() if co}


good = True
for l in range(5):
    for k in range(1, 4):
        # conditions 1..k-1 hold, condition k fails: random even coefficients, odd ones solved for
        B = beta(l, k)
        c = [F(0)]*(2*k)
        for i in range(k):
            c[2*i] = F(i*i + 2, i + 1)
            c[2*i + 1] = -sum(B[i][n]*c[n] for n in range(2*i + 1))/B[i][2*i + 1]
        c[2*k - 1] += 1
        good &= first_infinite(H0, {(l, l + n): co for n, co in enumerate(c) if co}) == 2*k + l + 1
ok("if condition k is the first to fail, H^(2k+l+1) is the first infinite mean; l <= 4, k <= 3", good)
ok("d_z psi_0: H^2;  r psi_0: H^3;  psi_0: none",
   first_infinite(H0, {(1, n): co for (_, n), co in ex.items()}) == 2
   and first_infinite(H0, {(0, n + 1): co for (_, n), co in ex.items()}) == 3 and first_infinite(H0, ex, 6) is None)


def zz(f):
    return timesz(timesz(f))


fields = {"z": (1, timesz), "z^2": (2, zz), "r^2": (2, timesr2),
          "z^2 - r^2/3": (2, lambda f: comb((1, zz(f)), (F(-1, 3), timesr2(f)))),
          "x^2 + y^2": (2, lambda f: comb((1, timesr2(f)), (-1, zz(f)))),
          "z^3": (3, lambda f: timesz(zz(f))), "z r^2 + z^4": (3, lambda f: comb((1, timesz(timesr2(f))), (1, zz(zz(f))))),
          "r^4": (4, lambda f: timesr2(timesr2(f)))}
ok("g psi_0 for g of lowest degree j: H^(j+3) is the first infinite mean; " + ", ".join(fields),
   all(first_infinite(H0, g(ex)) == j + 3 for j, g in fields.values()))
ok("psi_0 with H + W for W of lowest degree j: (H+W)^(j+5) is the first infinite mean",
   all(first_infinite(lambda f: comb((1, H0(f)), (1, W(f))), ex) == j + 5 for j, W in fields.values()))

print("6. Products with the ground state")


def phi_m(mm, l, rr):
    return ((2*mm + 1)*(2*l + 2*mm + 2)*rr - 2)/F(2*mm*(2*l + 2*mm + 1))


good = True
for l in range(LM):
    for k in range(9):
        c = [F(0)]*(2*k) + [F(1), F(-1)] + [F(0)]*2
        rr = F(1)
        for mm in range(k, 0, -1):
            new = phi_m(mm, l, rr)
            good &= new > rr
            c, rr = T(c, l), new
            good &= not any(c[:2*mm - 2]) and -c[2*mm - 1]/c[2*mm - 2] == rr
        if l + 2*k >= 1:
            good &= tau(c, l) != 0 and (l + 1)*rr > 1
ok("ratios grow from 1 and condition k+1 fails; l < 6, k <= 8", good)

print("7. Another Hamiltonian")


def rank_full(rows):
    return sp.Matrix([[sp.Rational(*v.as_integer_ratio()) for v in row] for row in rows]).rank()


K = 6
ok("two charges: conditions 1 to 6 for both force c_0 = ... = c_11 = 0, l <= 3",
   all(rank_full(beta(l, K) + beta(l, K, 2)) == 2*K for l in range(4)))
good = True
for l in range(4):
    for i in range(1, 4):
        for pp in range(4):
            k = pp + i + 2
            size = 2*k + 1
            c = [F(0)]*size
            c[2*pp] = F(1)                   # lowest coefficient; the others free, odd ones solved for
            B = beta(l, k)
            for n in range(pp, k):
                if n > pp:
                    c[2*n] = F(3 - n, n + 1)
                c[2*n + 1] = -sum(B[n][q_]*c[q_] for q_ in range(2*n + 1))/B[n][2*n + 1]
            W = {2*i: F(1), 2*i + 2: F(5)}
            a0, aW = conditions(c, l, k), conditions(c, l, k, 1, W)
            good &= not any(a0) and not any(aW[:-1]) and aW[-1]*(-1)**k < 0
ok("radial W of lowest degree 2i: a state of H with lowest term r^(l+2p) fails at condition p+i+2 of H+W, "
   "with the sign of the proof; l, i, p <= 3", good)

print("ALL OK" if not failed else f"{failed} FAILED")
raise SystemExit(failed > 0)
