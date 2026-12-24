# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for QF1.tex (the free massive scalar field as a quantum vector space).

Exact arithmetic (integers, fractions, sympy) except where a line says "numerical".
States of the field are finite sums of (a_1^+)^n1 (a_2^+)^n2 ... |0>, stored without the
factor 1/sqrt(n!), so that the ladder operators have integer coefficients:
a_j^+ : n_j -> n_j + 1 with factor 1,  a_j : n_j -> n_j - 1 with factor n_j,
<n|n> = n1! n2! ...   This checks the formulas, not the proofs.

Run:  python3 QF1-check.py
"""
import itertools
import math
import random
from fractions import Fraction

import mpmath as mp
import sympy as sp

random.seed(41)
I = sp.I
hb = sp.symbols('hbar', positive=True)


# ------------------------------------------------------------------ the field on finitely many modes
def add(*vs):
    out = {}
    for v in vs:
        for n, c in v.items():
            out[n] = out.get(n, 0) + c
    return {n: c for n, c in out.items() if sp.expand(c) != 0}


def scale(s, v):
    return {n: s*c for n, c in v.items()}


def shift(n, j, d):
    return n[:j] + (n[j] + d,) + n[j+1:]


def up(j, v):
    return {shift(n, j, 1): c for n, c in v.items()}


def down(j, v):
    return {shift(n, j, -1): n[j]*c for n, c in v.items() if n[j]}


def Phi(j, v):
    return scale(sp.sqrt(hb/2), add(up(j, v), down(j, v)))


def Pi(j, v):
    return scale(-I*sp.sqrt(hb/2), add(down(j, v), scale(-1, up(j, v))))


def dG(w, v):
    """dGamma of the one-particle operator with the values w_j on the modes"""
    return {n: sum(wi*ni for wi, ni in zip(w, n))*c for n, c in v.items()}


def comm(A, B, v):
    return add(A(B(v)), scale(-1, B(A(v))))


def ip(v, w):
    return sp.expand(sum(sp.conjugate(c)*w[n]*sp.prod([sp.factorial(k) for k in n])
                         for n, c in v.items() if n in w))


def same(v, w):
    return not add(v, scale(-1, w))


def rand_state(modes, top=3, terms=4):
    return add(*[{tuple(random.randint(0, top) for _ in range(modes)):
                  sp.Integer(random.randint(-3, 3)) + I*random.randint(-3, 3)} for _ in range(terms)])


hs = sp.symbols('h1:4', positive=True)
for _ in range(6):
    v, w = rand_state(3), rand_state(3)
    for j, k in itertools.product(range(3), repeat=2):
        assert same(comm(lambda u: Phi(j, u), lambda u: Pi(k, u), v), scale(I*hb if j == k else 0, v))
        assert same(comm(lambda u: Phi(j, u), lambda u: Phi(k, u), v), {})
        assert same(comm(lambda u: Pi(j, u), lambda u: Pi(k, u), v), {})
    for j in range(3):
        D = lambda u: dG(hs, u)
        assert same(comm(D, lambda u: Phi(j, u), v), scale(-I*hs[j], Pi(j, v)))
        assert same(comm(D, lambda u: Pi(j, u), v), scale(I*hs[j], Phi(j, v)))
        # symmetric for the inner product, and <a_j v|a_j v> is the mean of n_j
        for X in (Phi, Pi):
            assert sp.expand(ip(v, X(j, w)) - ip(X(j, v), w)) == 0
        assert sp.expand(ip(down(j, v), down(j, v))
                         - ip(v, dG([int(i == j) for i in range(3)], v))) == 0
print('ok   commutators of Phi_j, Pi_j, D; Phi_j and Pi_j are symmetric; ||a_j v||^2 = <n_j>')

# ------------------------------------------------------------------ phase of the Weyl relation
# e^X e^Y = e^[X,Y] e^Y e^X with X = phi(f)/(i hbar), Y = pi(g)/(i hbar), [phi(f), pi(g)] = i hbar (f,g)
fg = sp.symbols('fg', real=True)
assert sp.simplify(I*hb*fg/(I*hb)**2 - fg/(I*hb)) == 0
assert sp.simplify((fg/(I*hb)).subs(fg, hb) + I) == 0
print('ok   phase (f,g)/(i hbar); equal to -i for (f,g) = hbar')

# ------------------------------------------------------------------ fields alone: far modes look like the vacuum
# modes 0, 1 occur in A; modes 2, 3 do not
for _ in range(40):
    words = [[(random.choice((Phi, Pi)), random.randint(0, 1)) for _ in range(random.randint(0, 3))]
             for _ in range(3)]
    coef = [sp.Integer(random.randint(-3, 3)) + I*random.randint(-3, 3) for _ in words]

    def A(v):
        out = []
        for c, word in zip(coef, words):
            u = v
            for X, j in word:
                u = X(j, u)
            out.append(scale(c, u))
        return add(*out)
    vac = {(0, 0, 0, 0): sp.Integer(1)}
    a0 = A(vac)
    for j in (2, 3):
        a1 = A(up(j, vac))
        assert sp.expand(ip(a1, a1) - ip(a0, a0)) == 0
print('ok   ||A v_j|| = ||A Omega|| for polynomials A of the other modes')

x = sp.symbols('x', positive=True)
assert sp.integrate(1/(x*sp.log(x)**2), (x, 3, sp.oo)).is_finite
assert sp.integrate(1/(x*sp.log(x)), (x, 3, sp.oo)) == sp.oo
assert all(math.log(i*math.log(i)**2) >= math.log(i) for i in range(3, 10000))
print('ok   weights 1/(j log^2 j): summable, infinite entropy')

# ------------------------------------------------------------------ the oscillator of one particle
ell = sp.symbols('ell', positive=True)
y, q = sp.symbols('y q', real=True)
for n in range(5):
    e = sp.hermite(n, y/ell)*sp.exp(-y**2/(2*ell**2))
    # position representation: p = -i hbar d/dx
    he = -ell**2*sp.diff(e, y, 2) + y**2/ell**2*e
    assert sp.simplify(he - (2*n + 1)*e) == 0
    # momentum representation: x = i hbar d/dp
    et = sp.hermite(n, ell*q/hb)*sp.exp(-ell**2*q**2/(2*hb**2))
    het = ell**2*q**2/hb**2*et - hb**2/ell**2*sp.diff(et, q, 2)
    assert sp.simplify(het - (2*n + 1)*et) == 0
    # the mode that is real in position is (-i)^n times a real function of the momentum
    if n < 4:
        z = sp.symbols('z', real=True)
        ft = sp.integrate(sp.expand(sp.hermite(n, z))*sp.exp(-z**2/2)*sp.exp(-I*z*q), (z, -sp.oo, sp.oo))
        assert sp.simplify(ft/sp.sqrt(2*sp.pi) - (-I)**n*sp.hermite(n, q)*sp.exp(-q**2/2)) == 0
print('ok   one dimension: values 2n+1 in both representations; modes real in position')


def g(k):
    return (k + 1)*(k + 2)//2


assert all(g(k) == sum(1 for a in range(k + 1) for b in range(k + 1 - a)) for k in range(30))


def n_h(E):
    return sum(g(k) for k in range(E) if 2*k + 3 <= E)


assert all(48*n_h(E) == (E - 1)*(E + 1)*(E + 3) for E in range(3, 201, 2))
print('ok   multiplicity (k+1)(k+2)/2; n_h(E) = (E-1)(E+1)(E+3)/48 for odd E >= 3')

# ------------------------------------------------------------------ bounds of the fields by D
# on the states |n>, which the ladder operators map to orthogonal states: squares of the norms
for _ in range(2000):
    h = [Fraction(random.randint(1, 20), random.randint(1, 5)) for _ in range(4)]
    n = [random.randint(0, 4) for _ in range(4)]
    d = sum(a*b for a, b in zip(h, n))
    for j in range(4):
        for k in range(4):
            # ||(1+D)^k a_j |n>||^2 <= h_j^-1 (1+d)^(2k+1)
            if n[j]:
                assert n[j]*(1 + d - h[j])**(2*k) <= (1 + d)**(2*k + 1)/h[j]
            # ||(1+D)^k a_j^+ |n>||^2 <= h_j^-1 (1+h_j)^(2k+1) (1+d)^(2k+1)
            assert (n[j] + 1)*(1 + d + h[j])**(2*k) <= ((1 + h[j])*(1 + d))**(2*k + 1)/h[j]
print('ok   (1+D)^k a_j and (1+D)^k a_j^+ are bounded by (1+D)^(k+1/2)')

# ------------------------------------------------------------------ V without D
for _ in range(3000):
    c = Fraction(random.randint(1, 4))
    vals = [c + Fraction(random.randint(0, 30), random.randint(1, 4)) for _ in range(random.randint(1, 6))]
    n, d = len(vals), sum(vals)
    for k in (1, 2, 3):
        assert d**(2*k) <= n**(2*k - 1)*sum(z**(2*k) for z in vals)
    for j in range(4):
        for m in (1, 2, 3):
            assert c**j*n**j*sum(z**m for z in vals) <= d**(j + m)
print('ok   D^2k <= N^(2k-1) dGamma(h^2k) and c^j N^j dGamma(h^m) <= D^(j+m)')
# the last step for another h' >= c', also for c' < 1: c'^(2k) N^(2k-1) dGamma(h'^2m) <= D'^(2k+2m)
for _ in range(3000):
    c = Fraction(random.randint(1, 12), 4)
    vals = [c + Fraction(random.randint(0, 9), random.randint(1, 9)) for _ in range(random.randint(1, 6))]
    n, d = len(vals), sum(vals)
    for k in (1, 2, 3):
        for m in (1, 2, 3):
            assert c**(2*k)*n**(2*k - 1)*sum(z**(2*m) for z in vals) <= d**(2*k + 2*m)
print("ok   c^2k N^(2k-1) dGamma(h^2m) <= D^(2k+2m) for h >= c, also for c < 1")

# ------------------------------------------------------------------ partition function of D
u, b = sp.symbols('u beta', positive=True)
# sum_k g_k u^(2k+3) = (u/(1-u^2))^3, and u = e^-beta gives (2 sinh beta)^-3
ser = sp.Poly(sp.series((u/(1 - u**2))**3, u, 0, 42).removeO(), u)
assert all(ser.coeff_monomial(u**(2*k + 3)) == g(k) for k in range(19))
assert sp.simplify(((u/(1 - u**2))**3).subs(u, sp.exp(-b)).rewrite(sp.exp)
                   - (2*sp.sinh(b)).rewrite(sp.exp)**-3) == 0
# log prod (1-u^h)^-g = sum_r r^-1 (u^r/(1-u^2r))^3, coefficient by coefficient
TOP = 60
left, right = [Fraction(0)]*(TOP + 1), [Fraction(0)]*(TOP + 1)
for k in range(TOP):
    for r in range(1, TOP + 1):
        if r*(2*k + 3) <= TOP:
            left[r*(2*k + 3)] += Fraction(g(k), r)
for r in range(1, TOP + 1):
    for k in range(TOP):                       # expansion of (z/(1-z^2))^3 at z = u^r
        if r*(2*k + 3) <= TOP:
            right[r*(2*k + 3)] += Fraction(math.comb(k + 2, 2), r)
assert left == right
assert sp.zeta(4)/8 == sp.pi**4/720
assert all(sp.series(sp.sinh(b) - b, b, 0, 14).removeO().coeff(b, i) >= 0 for i in range(14))


def logZ(beta):                                # numerical, both forms
    beta = mp.mpf(beta)
    s = mp.nsum(lambda r: 1/(8*r*mp.sinh(r*beta)**3), [1, mp.inf])
    p = -mp.fsum(g(k)*mp.log1p(-mp.exp(-beta*(2*k + 3))) for k in range(int(70/beta) + 60))
    assert abs(s - p) < mp.mpf(10)**-14*max(1, abs(p))
    assert 0 < s <= mp.pi**4/(720*beta**3)
    return s


mp.mp.dps = 25
assert mp.nstr(logZ(1), 4) == '0.07837'
for beta in ('0.2', '0.1', '0.05'):
    logZ(beta)
ratio = [logZ(z)*720*mp.mpf(z)**3/mp.pi**4 for z in ('0.2', '0.1', '0.05')]
assert [mp.nstr(z, 3) for z in ratio] == ['0.973', '0.993', '0.998']
print('ok   log Z = sum_r r^-1 (2 sinh r beta)^-3 <= pi^4/(720 beta^3); log Z(1) = 0.0784')

# D^2 >= D - 1/4, so tr e^(-D^2) <= e^(1/4) tr e^-D
s = sp.symbols('s', real=True)
assert sp.expand(s**2 - s + sp.Rational(1, 4) - (s - sp.Rational(1, 2))**2) == 0

# minimum of beta E + a/beta^3
E, a = sp.symbols('E a', positive=True)
b0 = (3*a/E)**sp.Rational(1, 4)
F = b*E + a/b**3
assert sp.simplify(sp.diff(F, b).subs(b, b0)) == 0
assert sp.simplify(sp.diff(F, b, 2)) == 12*a/b**5
assert sp.simplify(F.subs(b, b0) - sp.Rational(4, 3)*(3*a)**sp.Rational(1, 4)*E**sp.Rational(3, 4)) == 0
C = sp.Rational(4, 3)*(sp.pi**4/240)**sp.Rational(1, 4)
C2 = C*2**sp.Rational(3, 4)
# the decimals in the note are upper bounds, so they are rounded up; the same in bits
for exact, dec in ((C, '1.0643'), (C2, '1.7899'), (C/sp.log(2), '1.5354'), (C2/sp.log(2), '2.5822')):
    assert sp.Rational(dec) - sp.Rational(1, 10**4) < exact.evalf(30) < sp.Rational(dec)
# minimum of ell^2 P/hbar^2 + X/ell^2 over the length ell
P, X = sp.symbols('P X', positive=True)
Q = ell**2*P/hb**2 + X/ell**2
l0 = sp.sqrt(hb*sp.sqrt(X/P))
assert sp.simplify(sp.diff(Q, ell).subs(ell, l0)) == 0
assert sp.simplify(Q.subs(ell, l0) - 2*sp.sqrt(P*X)/hb) == 0
# rho' = Gamma(u) rho Gamma(u)^+ with p -> lam p, x -> x/lam: the mean of D, and its minimum over lam
lam = sp.symbols('lambda', positive=True)
assert sp.simplify(Q.subs(ell, lam*ell) - (lam**2*ell**2*P/hb**2 + X/(lam*ell)**2)) == 0
assert sp.simplify(Q.subs(ell, lam*ell).subs(lam, l0/ell) - 2*sp.sqrt(P*X)/hb) == 0
print('ok   S <= 1.0643 <D>^(3/4) and 1.7899 (sqrt(PX)/hbar)^(3/4), 1.5354 and 2.5822 in bits')

# thermal state of D for finitely many levels d_i: S = beta <D> + log Z; other weights have less
for _ in range(20):
    d = [random.randint(0, 30) for _ in range(8)]
    wts = [mp.exp(-mp.mpf(z)/7) for z in d]
    Z = mp.fsum(wts)
    p = [z/Z for z in wts]
    assert abs(-mp.fsum(z*mp.log(z) for z in p) - (mp.fsum(z*t for z, t in zip(p, d))/7 + mp.log(Z))) < 1e-20
    r = [random.random() for _ in d]
    r = [z/sum(r) for z in r]
    assert -sum(z*math.log(z) for z in r) <= sum(z*t for z, t in zip(r, d))/7 + float(mp.log(Z)) + 1e-12
print('ok   S <= beta <D> + log Z, equality for the thermal state (numerical)')

# ------------------------------------------------------------------ number of states of the field with D <= E
TOP = 200
co = [1] + [0]*TOP
for k in range(TOP):
    if 2*k + 3 <= TOP:
        for _ in range(g(k)):
            for i in range(2*k + 3, TOP + 1):
                co[i] += co[i - 2*k - 3]
cum = list(itertools.accumulate(co))
# against a direct enumeration for small E
small = [2*k + 3 for k in range(5) for _ in range(g(k))]


def direct(E, i=0):
    if i == len(small) or small[i] > E:
        return 1
    return sum(direct(E - t*small[i], i + 1) for t in range(E//small[i] + 1))


assert all(cum[E] == direct(E) for E in range(0, 12))
for E in range(3, TOP + 1):
    assert n_h(E) <= cum[E] <= (n_h(E) + 1)**(E//3)
for beta in ('0.1', '0.3', 1, 2):
    lz = logZ(beta)
    assert all(mp.log(cum[E]) <= mp.mpf(beta)*E + lz for E in range(TOP + 1))
assert [round(math.log(cum[E])/math.log(E), 1) for E in (25, 50, 100, 200)] == [2.8, 4.3, 6.6, 10.0]
print('ok   n_h(E) <= n_D(E) <= (n_h(E)+1)^(E/3), n_D(E) <= e^(beta E) Z(beta)')

# ------------------------------------------------------------------ coherent and squeezed states
# coherent state of f: the part with N particles has the mean of D equal to <f|hf> |f|^(2N-2)/(N-1)!
f2 = sp.symbols('f1:4', positive=True)              # |f_j|^2
for N in range(1, 6):
    lhs = sum(sum(hj*nj for hj, nj in zip(hs, n))*sp.prod([z**nj/sp.factorial(nj) for z, nj in zip(f2, n)])
              for n in itertools.product(range(N + 1), repeat=3) if sum(n) == N)
    rhs = sum(hj*z for hj, z in zip(hs, f2))*sum(f2)**(N - 1)/sp.factorial(N - 1)
    assert sp.expand(lhs - rhs) == 0
print('ok   coherent state: <D> = <f|hf>')

t = sp.symbols('t', positive=True)
K = 12
# weights (1-t^2)^(1/2) t^(2n) (2n)!/(4^n n!^2) of the squeezed state
wq = [sp.binomial(2*n, n)*t**(2*n)/4**n for n in range(K)]
assert sp.expand(sp.series((1 - t**2)**sp.Rational(-1, 2), t, 0, 2*K).removeO() - sum(wq)) == 0
assert all(sp.binomial(2*n, n) <= 4**n for n in range(200))
# c_(2n+2) sqrt(2n+2) = t c_2n sqrt(2n+1): the state is annihilated by a - t a^+
assert all(sp.simplify(wq[n + 1]*(2*n + 2) - t**2*wq[n]*(2*n + 1)) == 0 for n in range(K - 1))
# from (a - t a^+) psi = 0: <a^+ a> = t^2/(1-t^2), <a a> = t/(1-t^2)
na, aa = t**2/(1 - t**2), t/(1 - t**2)
assert sp.expand(sp.series(na/sp.sqrt(1 - t**2), t, 0, 2*K).removeO() - sum(2*n*w for n, w in enumerate(wq))) == 0
assert sp.simplify(t*(na + 1) - aa) == 0
varPhi, varPi = hb/2*(2*na + 1 + 2*aa), hb/2*(2*na + 1 - 2*aa)
assert sp.simplify(varPhi - hb/2*(1 + t)/(1 - t)) == 0
assert sp.simplify(varPi - hb/2*(1 - t)/(1 + t)) == 0
print('ok   squeezed state: weights, <Phi^2> = (hbar/2)(1+t)/(1-t), <Pi^2> = (hbar/2)(1-t)/(1+t)')

# ------------------------------------------------------------------ fields at a fixed time
# on three modes that diagonalize omega, with the values w_j, g and g' real coefficients
w = sp.symbols('omega1:4', positive=True)
g1, g2 = sp.symbols('g1:4', real=True), sp.symbols('k1:4', real=True)


def phi(co, v):
    return add(*[scale(co[j]/sp.sqrt(w[j]), Phi(j, v)) for j in range(3)])


def pi_(co, v):
    return add(*[scale(co[j]*sp.sqrt(w[j]), Pi(j, v)) for j in range(3)])


def H(v):
    return dG([hb*z for z in w], v)


for _ in range(3):
    v = rand_state(3, top=2, terms=2)
    assert same(comm(lambda z: phi(g1, z), lambda z: pi_(g2, z), v),
                scale(I*hb*sum(z1*z2 for z1, z2 in zip(g1, g2)), v))
    assert same(comm(lambda z: phi(g1, z), H, v), scale(I*hb, pi_(g1, v)))
    assert same(comm(lambda z: pi_(g1, z), H, v),
                scale(-I*hb, phi([z**2*c for z, c in zip(w, g1)], v)))
    # energy: H = 1/2 (pi^2 + omega^2 phi^2) - zero-point energy, mode by mode
    E0 = sum(hb*z/2 for z in w)
    quad = add(*[scale(sp.Rational(1, 2), add(scale(w[j], Pi(j, Pi(j, v))), scale(w[j], Phi(j, Phi(j, v)))))
                 for j in range(3)], scale(-E0, v))
    assert same(H(v), quad)
c, m = sp.symbols('c m', positive=True)
ps = sp.symbols('p1:4', real=True)
xs = sp.symbols('x1:4', real=True)
wave = sp.exp(-sum(pi*xi for pi, xi in zip(ps, xs))/(I*hb))
KG = c**2*sum(sp.diff(wave, xi, 2) for xi in xs) - m**2*c**4/hb**2*wave
assert sp.simplify(KG/wave + (c**2*sum(z**2 for z in ps) + m**2*c**4)/hb**2) == 0
print('ok   [phi(g), pi(g\')] = i hbar int g g\', d phi/dt = pi, d pi/dt = Klein-Gordon, H as field energy')

# Newton and Wigner, Eq. (11): on phi = sqrt(omega) f, with the measure d^3p/omega, the position is
# -i (d/dp_k + p^k/(2 p0^2)) with the lowered index p_k = -p^k; here p0 = omega, hbar = c = 1
p0 = sp.sqrt(sum(z**2 for z in ps) + m**2)
fh = sp.Function('f')(*ps)
for z in ps:
    lhs = -I*(-sp.diff(sp.sqrt(p0)*fh, z) + z/(2*p0**2)*sp.sqrt(p0)*fh)
    assert sp.simplify(lhs - sp.sqrt(p0)*I*sp.diff(fh, z)) == 0
print('ok   the position of Newton and Wigner is i hbar grad_p on f')

# ------------------------------------------------------------------ no power law for D
modes = [2*k + 3 for k in range(12) for _ in range(g(k))]
for E in range(3, 201):
    for mm in range(1, 13):
        low = Fraction(1)
        for z in modes[:mm]:
            low *= Fraction(E, mm*z)
        assert cum[E] >= low
assert all(math.log(cum[E]) < 1.0643*E**0.75 for E in range(1, 201))
print('ok   n_D(E) >= prod_j<=m E/(m h_j), log n_D(E) < 1.0643 E^(3/4)')

# ------------------------------------------------------------------ G = Gamma(h)
for _ in range(2000):
    vals = [random.randint(2, 12) for _ in range(random.randint(1, 7))]
    assert sum(vals) <= math.prod(vals) <= sum(vals)**len(vals)
assert all(n + 1 <= 3**n for n in range(50))


def Gam(v, k=1):
    return {n: c*sp.prod([z**(k*nj) for z, nj in zip(hs, n)]) for n, c in v.items()}


for _ in range(4):
    v = rand_state(3)
    for j in range(3):
        for k in (1, 2):
            assert same(Gam(up(j, v), k), scale(hs[j]**k, up(j, Gam(v, k))))
            assert same(Gam(down(j, v), k), scale(hs[j]**(-k), down(j, Gam(v, k))))
print('ok   D <= G <= D^n; G^k a_j^+ = h_j^k a_j^+ G^k, G^k a_j = h_j^-k a_j G^k')

k_ = sp.symbols('k', integer=True, nonnegative=True)
assert sp.expand((k_ + 1)*(k_ + 2)/2 - ((2*k_ + 3)**2 - 1)/8) == 0


def oneP(p):                                   # sum_j h_j^-p = ((1-2^(2-p)) zeta(p-2) - (1-2^-p) zeta(p))/8
    return ((1 - mp.mpf(2)**(2 - p))*mp.zeta(p - 2) - (1 - mp.mpf(2)**(-p))*mp.zeta(p))/8


for p in (4, 5, 8):
    direct_sum = mp.nsum(lambda k: (k + 1)*(k + 2)/2/(2*k + 3)**p, [0, mp.inf])
    assert abs(direct_sum - oneP(p)) < mp.mpf(10)**-15
# p = 3: the terms are 1/(8 h) - 1/(8 h^3) for odd h, so the sum is infinite
hh = sp.symbols('hh', positive=True)
assert sp.simplify((hh**2 - 1)/8/hh**3 - (1/(8*hh) - 1/(8*hh**3))) == 0


def logtrG(p):
    return mp.nsum(lambda r: oneP(r*p)/r, [1, 60])


assert mp.nstr(logtrG(4), 3) == '0.0275'
lp = -mp.fsum(g(k)*mp.log1p(-mp.mpf(2*k + 3)**-6) for k in range(20000))
assert abs(logtrG(6) - lp) < mp.mpf(10)**-9      # numerical: product over the levels k < 20000
# number of states with G <= E by enumeration of the products; the sum of G^-4 over them
TOPG = 3000
cg = [0]*(TOPG + 1)
cg[1] = 1
for k in range(TOPG):
    z = 2*k + 3
    if z > TOPG:
        break
    # multiply by (1 - z^-s)^-g(k): binomial(g+n-1, n) ways to put n particles into g modes
    new_ = cg[:]
    zn, n = z, 1
    while zn <= TOPG:
        w_ = math.comb(g(k) + n - 1, n)
        for i in range(1, TOPG//zn + 1):
            if cg[i]:
                new_[i*zn] += w_*cg[i]
        zn, n = zn*z, n + 1
    cg = new_
part = mp.fsum(mp.mpf(z)/mp.mpf(i)**4 for i, z in enumerate(cg) if i)
assert 0 < mp.exp(logtrG(4)) - part < 1e-3      # numerical
nG = list(itertools.accumulate(cg))
assert all(nG[E] <= mp.exp(logtrG(4))*E**4 for E in range(1, TOPG + 1))
print('ok   tr G^-p: one-particle sums, p = 3 diverges, log tr G^-4 = 0.0275; n_G(E) <= tr G^-4 E^4')

# S <= p <log G> + log tr G^-p on random weights over levels of G (numerical)
lev = [i for i in range(1, 40) for _ in range(min(cg[i], 5))]
for _ in range(50):
    r = [random.random()**4 for _ in lev]
    r = [z/sum(r) for z in r]
    S = -sum(z*math.log(z) for z in r if z > 0)
    for p in (4, 5, 6):
        assert S <= p*sum(z*math.log(i) for z, i in zip(r, lev)) + float(logtrG(p)) + 1e-12
print('ok   S <= p <dGamma(log h)> + log tr G^-p (numerical)')

# coherent state: ||G^k psi_f||^2 = exp(||h^k f||^2 - ||f||^2), part with N particles
for N in range(0, 5):
    for k in (1, 2):
        lhs = sum(sp.prod([(hj**(2*k)*z)**nj/sp.factorial(nj) for hj, z, nj in zip(hs, f2, n)])
                  for n in itertools.product(range(N + 1), repeat=3) if sum(n) == N)
        assert sp.expand(lhs - sum(hj**(2*k)*z for hj, z in zip(hs, f2))**N/sp.factorial(N)) == 0
print('ok   coherent state: ||G^k psi_f||^2')

# ------------------------------------------------------------------ eigenstates of the fields
U = sp.symbols('u', real=True)


def He(n, z):
    return sp.expand(2**sp.Rational(-n, 2)*sp.hermite(n, z/sp.sqrt(2)))


chi = [He(n, U)/sp.sqrt(sp.factorial(n)) for n in range(14)]
for n in range(1, 13):
    assert sp.expand(U*chi[n] - sp.sqrt(n + 1)*chi[n + 1] - sp.sqrt(n)*chi[n - 1]) == 0
gauss = sp.exp(-U**2/2)/sp.sqrt(2*sp.pi)
for a_, b_ in itertools.combinations_with_replacement(range(6), 2):
    assert sp.integrate(sp.expand(chi[a_]*chi[b_])*gauss, (U, -sp.oo, sp.oo)) == int(a_ == b_)

# F(Phi_j v) = y_j F(v); states here lack the factor 1/sqrt(n!), so F is the product of the He_n
us = sp.symbols('u1:3', real=True)


def Fy(v):
    return sp.expand(sum(c*sp.prod([He(nj, z) for nj, z in zip(n, us)]) for n, c in v.items()))


for _ in range(5):
    v = rand_state(2)
    for j in range(2):
        assert sp.expand(Fy(Phi(j, v)) - sp.sqrt(hb/2)*us[j]*Fy(v)) == 0
print('ok   chi_n: recursion, orthonormal; F(Phi_j psi) = y_j F(psi)')

# Mehler: coefficients of r^n, exactly
r_ = sp.symbols('r', positive=True)
ser = sp.series((1 - r_**2)**sp.Rational(-1, 2)*sp.exp(U**2*r_/(1 + r_)), r_, 0, 8).removeO()
for n in range(8):
    assert sp.expand(sp.expand(ser).coeff(r_, n) - chi[n]**2) == 0
# chi_n(u)^2 <= 4 sqrt(n) e^(u^2/2): the steps, and values (numerical)
assert all((1 - Fraction(1, n))**n >= Fraction(1, 4) and 1 - (1 - Fraction(1, n))**2 >= Fraction(1, n)
           for n in range(2, 300))
for z in [mp.mpf(i)/4 for i in range(0, 41)]:
    a0, a1 = mp.mpf(1), z
    for n in range(1, 400):
        assert a1**2 <= 4*mp.sqrt(n)*mp.exp(z**2/2)
        a0, a1 = a1, (z*a1 - mp.sqrt(n)*a0)/mp.sqrt(n + 1)
print('ok   Mehler formula, chi_n(u)^2 <= 4 sqrt(n) exp(u^2/2)')

# |chi_1|^2 + |chi_2|^2 >= 1/2 for complex u = a + i b
ra, rb = sp.symbols('ra rb', real=True)
q2 = (ra**2 - rb**2 - 1)**2 + 4*ra**2*rb**2      # |u^2 - 1|^2
s2 = ra**2 + rb**2                              # |u|^2
assert sp.expand(chi[2] - (U**2 - 1)/sp.sqrt(2)) == 0
assert sp.expand(q2 - (s2 - 1)**2 - 4*rb**2) == 0
assert sp.expand(s2 + (s2 - 1)**2/2 - (s2**2 + 1)/2) == 0
print('ok   |chi_1|^2 + |chi_2|^2 >= (|u|^4 + 1)/2 >= 1/2')

# the bound on V_G: norm of F_y over ||G^p psi||, sum over occupation numbers of a few modes (numerical)
for _ in range(10):
    ys = [random.uniform(-3, 3) for _ in range(4)]           # y_j in units of sqrt(hbar)
    lv = [3, 5, 5, 7]
    for p in (1, 2):
        val = mp.mpf(1)
        for yy, hj in zip(ys, lv):
            z, t0, t1, tot = mp.sqrt(2)*yy, mp.mpf(1), mp.sqrt(2)*yy, mp.mpf(1)
            for n in range(1, 120):
                tot += t1**2*mp.mpf(hj)**(-2*p*n)
                t0, t1 = t1, (z*t1 - mp.sqrt(n)*t0)/mp.sqrt(n + 1)
            val *= tot
        form = mp.fprod((1 - mp.mpf(hj)**(-4*p))**-0.5*mp.exp(2*mp.mpf(yy)**2/(hj**(2*p) + 1))
                        for yy, hj in zip(ys, lv))
        assert abs(val/form - 1) < mp.mpf(10)**-12
print('ok   the constant of |F_y(psi)| <= C ||G^p psi|| (numerical)')

# i^N Phi_j i^-N = Pi_j
for _ in range(3):
    v = rand_state(2)
    rot = {n: I**(-sum(n))*c for n, c in v.items()}
    back = {n: sp.expand(I**sum(n)*c) for n, c in Phi(0, rot).items()}
    assert same(back, Pi(0, v))
print('ok   i^N Phi_j i^-N = Pi_j')


# eigenstates of the Pi_j: the additional factor (-i)^(n_1+n_2+...)
def Fpi(v):
    return Fy({n: (-I)**sum(n)*c for n, c in v.items()})


for _ in range(5):
    v = rand_state(2)
    for j in range(2):
        assert sp.expand(Fpi(Pi(j, v)) - sp.sqrt(hb/2)*us[j]*Fpi(v)) == 0
print('ok   F(Pi_j psi) = y_j F(psi) with the factor (-i)^N')

# ------------------------------------------------------------------ R = prod_j (1 + h_j n_j)
# 1 + D <= R <= G^2, N + 1 <= R, and the bounds of a_i^+ and a_j, on the states |n> (exact)
def Rv(h, n):
    return math.prod(1 + z*nj for z, nj in zip(h, n))


for _ in range(2000):
    h = [3 + Fraction(random.randint(0, 40), random.randint(1, 5)) for _ in range(4)]
    n = [random.randint(0, 4) for _ in range(4)]
    R0 = Rv(h, n)
    assert 1 + sum(z*nj for z, nj in zip(h, n)) <= R0 <= math.prod(z**nj for z, nj in zip(h, n))**2
    assert sum(n) + 1 <= R0
    for j in range(4):
        up_, dn = shift(tuple(n), j, 1), shift(tuple(n), j, -1)
        for k in range(3):
            assert (n[j] + 1)*Rv(h, up_)**(2*k) <= (1 + h[j])**(2*k)*R0**(2*k + 2)
            for r in range(3):
                if n[j]:
                    assert h[j]**(2*r)*n[j]*Rv(h, dn)**(2*k) <= R0**(2*k + 2*r + 2)
print('ok   1 + D <= R <= G^2; bounds of R^k a_i^+ and h_j^r R^k a_j by powers of R')

# tr R^-p on a few modes against the product; the sum over n is between (1+h)^-p and zeta(p) h^-p (numerical)
for p in (4, 5):
    for z in (3, 5, 9):
        fac = mp.zeta(p, 1 + mp.mpf(1)/z)/mp.mpf(z)**p      # sum_(n>=1) (1+zn)^-p
        assert abs(fac - mp.nsum(lambda n: (1 + z*n)**(-mp.mpf(p)), [1, mp.inf])) < mp.mpf(10)**-15
        assert mp.mpf(1 + z)**-p <= fac <= mp.zeta(p)*mp.mpf(z)**-p


# the factor A_j of the eigenstates of the fields on V_R, between its two bounds (numerical)
def Afac(z, h, p, K=1500):
    a0, a1, tot = mp.mpf(1), mp.mpf(z), mp.mpf(1)
    for n in range(1, K):
        tot += a1**2*(1 + mp.mpf(h)*n)**(-2*p)
        a0, a1 = a1, (z*a1 - mp.sqrt(n)*a0)/mp.sqrt(n + 1)
    return tot


for p in (1, 2):
    for h in (3, 7, 21):
        for z in (0, 1, 3, 6, 9):
            l_ = mp.mpf(z)**2/4
            mom = mp.fsum(mp.exp(-l_)*l_**n/mp.factorial(n)*(1 + h*n)**(2*p) for n in range(200))
            val = Afac(z, h, p)
            assert mp.exp(mp.mpf(z)**2/2)/mom <= val*(1 + mp.mpf(10)**-15)
            assert val <= 1 + 4*mp.zeta(2*p - mp.mpf(1)/2)*mp.mpf(h)**(-2*p)*mp.exp(mp.mpf(z)**2/2)
# u_j = h_j: the factors grow without limit; u_j^2 = 2 log h_j: A_j - 1 falls off like h_j^(1-2p)
big = [Afac(z, z, 2) for z in (7, 9, 11, 13)]
assert big[0] > 10 and all(z1 > 1000*z0 for z0, z1 in zip(big, big[1:]))
sm = [(Afac(mp.sqrt(2*mp.log(h)), h, 3) - 1)*mp.mpf(h)**5 for h in (9, 81, 729)]
assert max(sm) < 20
print('ok   factors of |ev_y|^2 on V_R: bounds; finite product for u_j^2 = 2 log h_j, not for u_j = h_j (numerical)')

# M particles in a superposition of r modes: the mean of (n_1...n_r)^2 grows like M^(2r) (exact)
for r in (1, 2, 3):
    wt = [Fraction(1, r + 1)]*(r + 1)
    means = []
    for M_ in (6, 12):
        tot = 0
        for n in itertools.product(range(M_ + 1), repeat=r):
            rest = M_ - sum(n)
            if rest >= 0:
                cf = math.factorial(M_)//math.prod(math.factorial(z) for z in n)//math.factorial(rest)
                tot += cf*math.prod(n)**2*wt[0]**M_
        low = (math.prod(M_ - i for i in range(r))*wt[0]**r)**2
        assert tot >= low
        means.append(tot)
    assert means[1] > 2**(2*r - 1)*means[0]
print('ok   particles in a superposition of r modes: E[(n_1...n_r)^2] >= (M(M-1)...(M-r+1) prod |f_j|^2)^2')

# ------------------------------------------------------------------ the field at a point
# ||a^+(f) psi||^2 = ||a(f) psi||^2 + ||f||^2 ||psi||^2 (exact)
def up_f(f, v):
    return add(*[scale(c, up(j, v)) for j, c in enumerate(f)])


def down_f(f, v):
    return add(*[scale(c, down(j, v)) for j, c in enumerate(f)])


def nrm2(v):
    return sum(c**2*math.prod(math.factorial(nj) for nj in n) for n, c in v.items())


def rand_real(m):
    return {tuple(random.randint(0, 3) for _ in range(m)): Fraction(random.randint(-9, 9), 4) for _ in range(6)}


for _ in range(20):
    w = [random.randint(-3, 3) for _ in range(3)]
    v = rand_real(3)
    assert nrm2(up_f(w, v)) == nrm2(down_f(w, v)) + sum(z*z for z in w)*nrm2(v)
    # ||a(zeta) psi||^2 <= ||h^-k zeta||^2 ||D^k psi||^2
    lv = (3, 5, 7)
    for k in (1, 2, 3):
        Dk = {n: c*sum(hj*nj for hj, nj in zip(lv, n))**k for n, c in v.items()}
        assert nrm2(down_f(w, v)) <= sum(Fraction(z*z, hj**(2*k)) for z, hj in zip(w, lv))*nrm2(Dk)
print('ok   ||a^+(f) psi||; ||a(zeta) psi|| <= ||h^-k zeta|| ||D^k psi||')

# the constant of the bound for the mean field at a point: int d^3p/(c^2p^2+m^2c^4)^2 = pi^2/(m c^5)
P_, m_, c_ = sp.symbols('p m c', positive=True)
J4 = sp.integrate(4*sp.pi*sp.Symbol('q', positive=True)**2/(1 + sp.Symbol('q', positive=True)**2)**2,
                  (sp.Symbol('q', positive=True), 0, sp.oo))
J4 = sp.simplify(J4*(m_*c_)**3/(m_*c_**2)**4)          # p = m c q
assert sp.simplify(J4 - sp.pi**2/(m_*c_**5)) == 0
nz = hb/(2*sp.pi*hb)**3*J4                              # ||(hbar w)^(-3/2) zeta_x||^2
assert sp.simplify(nz - 1/(8*sp.pi*hb**2*m_*c_**5)) == 0
assert sp.simplify(2*hb*nz - 1/(4*sp.pi*hb*m_*c_**5)) == 0
# coherent states with f = E^-3 zeta_0, cut off at large p: mean field at 0 and the bound (hbar = m = c = 1).
# The ratio tends to 1, so the constant is the best one (numerical)
for cut in (5, 50, 500):
    A3 = mp.quad(lambda q: 4*mp.pi*q**2/(1 + q**2)**2, [0, 1, 5, cut])/(2*mp.pi)**3
    mean = mp.sqrt(2)*A3                                # sqrt(2 hbar) <zeta, f>,  <f, E^3 f> = A3
    bound = mp.sqrt(A3)/mp.sqrt(4*mp.pi)
    assert mean <= bound
    last = mean/bound
assert 0.99 < last < 1
# a Gaussian one-particle function (numerical)
for wd in (0.3, 1, 3):
    g_ = lambda q: mp.exp(-wd**2*q**2/2)
    mean = mp.sqrt(2)*mp.quad(lambda q: 4*mp.pi*q**2*(1 + q**2)**-0.25*g_(q), [0, 1/wd, 30/wd])/(2*mp.pi)**1.5
    e3 = mp.quad(lambda q: 4*mp.pi*q**2*(1 + q**2)**1.5*g_(q)**2, [0, 1/wd, 30/wd])
    assert mean <= mp.sqrt(e3/(4*mp.pi))
print('ok   |phi_rho(x)| <= (4 pi hbar m c^5)^(-1/2) E[dGamma((hbar w)^3)]^(1/2), sharp constant')

# ||zeta_x|| is infinite: int_{p<L} d^3p/w grows like L^2; vacuum mean square of phi(g_eps) (numerical, hbar=m=c=1)
def cutn(L):
    return mp.quad(lambda q: 4*mp.pi*q**2/mp.sqrt(1 + q**2), [0, 1, L])/(2*mp.pi)**3


assert 3.9 < cutn(200)/cutn(100) < 4.1
rat = []
for eps in (mp.mpf('0.1'), mp.mpf('0.01'), mp.mpf('0.001')):
    val = mp.quad(lambda q: 4*mp.pi*q**2/mp.sqrt(1 + q**2)*mp.exp(-eps**2*q**2), [0, 1, 1/eps, 12/eps])/(2*mp.pi)**3/2
    rat.append(val*8*mp.pi**2*eps**2)
assert abs(rat[2] - 1) < 1e-4 and abs(rat[2] - 1) < abs(rat[1] - 1) < abs(rat[0] - 1)
print('ok   vacuum mean square of phi(g_eps): ratio to hbar/(8 pi^2 c eps^2) =', [mp.nstr(z, 6) for z in rat])

# hot gas in a ball (r = hbar = c = k_B T = 1): entropy, and the bound by X and P
vol = 4*mp.pi/3
bose = [vol/(2*mp.pi**2)*mp.quad(lambda q: q**k/mp.expm1(q), [0, 1, 10, 80]) for k in (2, 3, 4)]   # N, E, P
logZg = -vol/(2*mp.pi**2)*mp.quad(lambda q: q**2*mp.log(-mp.expm1(-q)), [0, 1, 10, 80])
assert abs(bose[1] - 3*logZg) < 1e-12
Sg = (bose[1] + logZg)/bose[1]**0.75
Xg = bose[0]*mp.mpf(3)/5                                # mean square distance 3/5 r^2 in the ball
Bg = mp.mpf(4)/3*(mp.pi**4/240)**0.25*2**0.75*mp.sqrt(Xg*bose[2])**0.75/bose[1]**0.75
assert abs(Sg - 1.4446) < 5e-5 and abs(Bg - 1.6849) < 5e-5 and abs(Bg/Sg - 1.166) < 5e-4
print('ok   hot gas in a ball: S = 1.4446 (rE/hbar c)^(3/4), bound 1.6849, ratio', mp.nstr(Bg/Sg, 5))

print('all checks passed')
