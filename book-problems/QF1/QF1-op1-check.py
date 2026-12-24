# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for QF1-op1.tex (time evolution and changes of frame of the free massive scalar field).

Exact arithmetic (sympy) except where a line says "numerical". Identities between algebraic functions
of the momentum are checked symbolically, or exactly at random rational points with a rational energy.
States of the field are stored as in QF1-check.py: finite sums of (a_1^+)^n1 (a_2^+)^n2 ... |0>,
without the factor 1/sqrt(n!).   This checks the formulas, not the proofs.

Run:  python3 QF1-op1-check.py
"""
import itertools
import math
import random
from fractions import Fraction

import mpmath as mp
import numpy as np
import sympy as sp

random.seed(43)
rng = np.random.default_rng(43)
I = sp.I
hb, c, m, ell = sp.symbols('hbar c m ell', positive=True)
t, eta = sp.symbols('t eta', real=True)
p = sp.symbols('p1:4', real=True)


# ------------------------------------------------------------------ from one particle to the field
# || D^k Gamma(u) psi || <= C || dGamma(h^(m/k))^k psi || <= C || D^m psi ||,  C = || h^k u h^-m ||
def second(d, n, f):
    """sum over the n places of the diagonal one-particle operator f, as a vector of values"""
    return sum(np.array(x) for x in np.meshgrid(*[f]*n, indexing='ij')).ravel()


worst = 0
for _ in range(60):
    d, n = random.choice(((2, 2), (3, 2), (2, 3), (3, 3), (2, 5)))
    h = np.sort(3 + 20*rng.random(d)**2)
    z = rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d))
    u = np.linalg.qr(z)[0]
    un = u
    for _ in range(n - 1):
        un = np.kron(un, u)
    for k, mm in ((0.5, 0.5), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)):
        C = np.linalg.norm(h[:, None]**k*u*h[None, :]**(-mm), 2)
        lhs = second(d, n, h)[:, None]**k*un
        r1 = np.linalg.norm(lhs/second(d, n, h**(mm/k))[None, :]**k, 2)
        assert np.all(second(d, n, h**(mm/k)) <= second(d, n, h)**(mm/k)*(1 + 1e-12))
        assert r1 <= C*(1 + 1e-9)
        worst = max(worst, r1/C)
print('ok   ||D^k Gamma(u) psi|| <= C ||D^m psi|| with the constant of one particle (numerical);',
      'largest ratio %.3f' % worst)

# the interpolation: || h^(ks) u h^(-ms) || <= C^s
for _ in range(100):
    d = random.randint(2, 6)
    h = 3 + 20*rng.random(d)
    u = np.linalg.qr(rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)))[0]
    k, mm, s = random.choice((1, 2, 3)), random.choice((3, 4)), rng.random()
    C = np.linalg.norm(h[:, None]**k*u*h[None, :]**(-mm), 2)
    assert np.linalg.norm(h[:, None]**(k*s)*u*h[None, :]**(-mm*s), 2) <= C**s*(1 + 1e-9)
print('ok   ||h^(ks) u h^(-ms)|| <= ||h^k u h^-m||^s (numerical)')

# ------------------------------------------------------------------ one particle: the evolution
E = sp.sqrt(c**2*sum(q**2 for q in p) + m**2*c**4)
v = [sp.diff(E, q) for q in p]
f = sp.Function('f')(*p)


def X(a, g):
    return I*hb*sp.diff(g, p[a])


phase = sp.exp(-I*E*t/hb)
for a in range(3):
    assert sp.simplify(v[a] - c**2*p[a]/E) == 0
    assert sp.simplify(sp.expand(X(a, phase*f)/phase - X(a, f) - t*v[a]*f)) == 0
assert sp.simplify(1 - sum(w**2 for w in v)/c**2 - m**2*c**4/E**2) == 0
print('ok   x e^(-i omega t) f = e^(-i omega t) (x + t v) f,  1 - v^2/c^2 = (m c^2/E)^2')

# the spread, units hbar = c = m = 1, packets exp(-(s + i r) p^2/2) (numerical)
mp.mp.dps = 20


def radial(F):
    return mp.quad(lambda q: 4*mp.pi*q**2*F(q), [0, 1, 3, 8, 20])


for s, r in ((1, 0), (0.3, 0.8), (2, -3), (0.05, 0.4)):
    n0 = radial(lambda q: mp.exp(-s*q**2))
    for tt in (0, 0.5, 2, -3, 10):
        # x f = i f', so |x f_t| = |(s + i r) q + i t v| |f|
        Xt = radial(lambda q: abs((s + 1j*r)*q + 1j*tt*q/mp.sqrt(q*q + 1))**2*mp.exp(-s*q**2))/n0
        X0 = radial(lambda q: abs((s + 1j*r)*q)**2*mp.exp(-s*q**2))/n0
        P0 = radial(lambda q: q**2*mp.exp(-s*q**2))/n0
        assert mp.sqrt(Xt) <= mp.sqrt(X0) + abs(tt) + mp.mpf(10)**-12
        for L in (0.5, 1, 3):
            assert mp.sqrt(L**2*P0 + Xt/L**2) <= mp.sqrt(L**2*P0 + X0/L**2) + abs(tt)/L + mp.mpf(10)**-12
print('ok   <x^2>_t^(1/2) <= <x^2>_0^(1/2) + c|t|, and the same for h (numerical)')

# ------------------------------------------------------------------ the field at time t
# one mode with frequency w: a -> a e^(-i w t), a^+ -> a^+ e^(i w t); coefficients of (a, a^+)
w = sp.symbols('w', positive=True)
PhiC = sp.Matrix([1, 1])*sp.sqrt(hb/2)
PiC = sp.Matrix([-I, I])*sp.sqrt(hb/2)
Phit = sp.Matrix([sp.exp(-I*w*t), sp.exp(I*w*t)])*sp.sqrt(hb/2)
assert (Phit - sp.cos(w*t)*PhiC - sp.sin(w*t)*PiC).applyfunc(lambda z: sp.simplify(z.rewrite(sp.exp))) \
    == sp.zeros(2, 1)
print('ok   U(t)^+ Phi U(t) = cos(wt) Phi + sin(wt) Pi on a mode of frequency w')

# ------------------------------------------------------------------ one particle: the boosts
# (u f)(p) = (E(q)/E(p))^(1/2) f(q),  q_3 = ch p_3 - sh E(p)/c,  q_1 = p_1, q_2 = p_2
ch, sh = sp.symbols('ch sh', positive=True)
Q = [p[0], p[1], ch*p[2] - sh*E/c]
EQ = ch*E - sh*c*p[2]                                  # the energy at q
J = EQ/E


def rational_points(num):
    """random rational m, c, p, ch, sh with a rational energy and ch^2 - sh^2 = 1"""
    out = []
    while len(out) < num:
        a = [Fraction(random.randint(-9, 9), random.randint(1, 5)) for _ in range(3)]
        s = sum(q*q for q in a)
        if s in (0, 1):
            continue
        # (2a, s - 1)/(s + 1) is on the unit sphere: p = 2ra/(s + 1), mc = r|s - 1|/(s + 1), E/c = r
        r, cc = Fraction(random.randint(1, 9), random.randint(1, 4)), Fraction(random.randint(1, 5), 2)
        pp = [2*r*q/(s + 1) for q in a]
        mc = abs(r*(s - 1)/(s + 1))
        z = Fraction(random.randint(1, 9), random.randint(10, 19))
        cH, sH = (1 + z*z)/(1 - z*z), 2*z/(1 - z*z)
        R = sp.Rational
        out.append({p[0]: R(pp[0]), p[1]: R(pp[1]), p[2]: R(pp[2]), c: R(cc), m: R(mc/cc),
                    ch: R(cH), sh: R(sH)})
    return out


pts = rational_points(12)
M = sp.Matrix(3, 3, lambda b, a: sp.diff(Q[b], p[a]))   # dq_b/dp_a
gradlogJ = [sp.diff(sp.log(J), p[a]) for a in range(3)]
detM = M.det()
for P in pts:
    q = [e.subs(P) for e in Q]
    E0, Eq = E.subs(P), EQ.subs(P)
    assert E0.is_rational
    cc, mm, H, S = P[c], P[m], P[ch], P[sh]
    assert Eq**2 == cc**2*sum(z**2 for z in q) + mm**2*cc**4 and Eq > 0
    back = [q[0], q[1], H*q[2] + S*Eq/cc]
    assert back == [P[z] for z in p]
    assert sp.simplify(detM.subs(P) - Eq/E0) == 0
    # M in the variables q: the particle at x with velocity vq (old frame), cut at the new time zero
    vq = [cc**2*z/Eq for z in q]
    be = S/H
    M0 = M.subs(P)
    for b in range(3):
        assert sp.simplify(M0[2, 2] - 1/(H*(1 + be*vq[2]/cc))) == 0
    for a in range(2):
        assert sp.simplify(M0[2, a] + be*vq[a]/cc/(1 + be*vq[2]/cc)) == 0
        assert M0[a, 2] == 0 and M0[a, a] == 1 and M0[a, 1 - a] == 0
    # gradient of log J
    vp = [cc**2*P[z]/E0 for z in p]
    for a in range(3):
        rhs = S*cc/Eq*(vp[2]*vp[a]/cc**2 - (1 if a == 2 else 0))
        assert sp.simplify(gradlogJ[a].subs(P) - rhs) == 0
    assert sum((vp[2]*vp[a]/cc**2 - (1 if a == 2 else 0))**2 for a in range(3)) <= 1
    assert sum(gradlogJ[a].subs(P)**2 for a in range(3)) <= (S/(mm*cc))**2
    # norms: |M| <= e^eta, |p_new| <= e^eta |p_old| + sh m c
    s1 = np.linalg.norm(np.array(M0.tolist(), dtype=float), 2)
    assert s1 <= float(H + S)*(1 + 1e-12)
    old, new = math.sqrt(sum(float(z)**2 for z in q)), math.sqrt(sum(float(P[z])**2 for z in p))
    assert new <= float(H + S)*old + float(S*mm*cc) + 1e-12
print('ok   boost: energy, inverse, Jacobian E(q)/E(p), dq/dp = classical formula, grad log J, bounds')

# classical: worldline x + v t, cut by t' = 0 with t' = ch t + sh x_3/c, x_3' = ch x_3 + sh c t
xs, vs = sp.symbols('x1:4', real=True), sp.symbols('v1:4', real=True)
ts = sp.solve(ch*t + sh*(xs[2] + vs[2]*t)/c, t)[0]
xn = [xs[0] + vs[0]*ts, xs[1] + vs[1]*ts, ch*(xs[2] + vs[2]*ts) + sh*c*ts]
be = sh/ch
for a in range(2):
    assert sp.simplify(xn[a] - xs[a] + be*vs[a]/c/(1 + be*vs[2]/c)*xs[2]) == 0
d = sp.simplify(xn[2] - xs[2]/(ch*(1 + be*vs[2]/c)))
assert sp.simplify(d.subs(sh, sp.sqrt(ch**2 - 1))) == 0
print('ok   classical worldline cut at the time zero of the new frame')

# x_a (u f) = u-transform of (M^T x f + (i hbar/2) grad log J f), on a test function
g = lambda z: (1 + 2*z[0] - I*z[1]*z[2])*sp.exp(-(z[0]**2 + z[1]**2 + 2*z[2]**2)/7 + I*z[2]/3)
zz = sp.symbols('z1:4', real=True)
gq = g(Q)
dg = [sp.diff(g(zz), z).subs(dict(zip(zz, Q)), simultaneous=True) for z in zz]
mp.mp.dps = 30
for P in pts[:4]:
    val = dict(P)
    for a in range(3):
        lhs = I*sp.diff(sp.sqrt(J)*gq, p[a])
        rhs = sp.sqrt(J)*(sum(M[b, a]*I*dg[b] for b in range(3)) + I/2*gradlogJ[a]*gq)
        assert abs(sp.N((lhs - rhs).subs(val), 25)) < 1e-18
print('ok   position after a boost on a test function (numerical, 25 digits)')

# the bound of the mean square position after a boost, quadrature in the old momenta (numerical)
nodes, wts = np.polynomial.hermite.hermgauss(24)
G3 = np.array(list(itertools.product(nodes, repeat=3)))
W3 = np.array([a*b*e for a, b, e in itertools.product(wts, repeat=3)])
for sc, ch1, k0 in ((1.0, 0.0, (0, 0, 0)), (0.4, 1.5, (0, 0, 1)), (3.0, -0.5, (1, 0, -2)), (0.2, 0, (0, 0, 0))):
    # f = exp(-(1 + i ch1)|q - k0|^2/(2 sc^2)), hbar = c = m = 1; |f|^2 dq -> Gauss-Hermite
    q = np.array(k0) + sc*G3
    ww = W3/W3.sum()
    xf = 1j*(-(1 + 1j*ch1)*(q - np.array(k0))/sc**2)           # (x f)/f
    Eq = np.sqrt(1 + (q**2).sum(1))
    vq = q/Eq[:, None]
    for et in (0.1, 0.7, 2.0):
        H, S = math.cosh(et), math.sinh(et)
        be = S/H
        den = 1 + be*vq[:, 2]
        Mt = np.zeros((len(q), 3, 3))
        Mt[:, 0, 0] = Mt[:, 1, 1] = 1
        Mt[:, 2, 2] = 1/(H*den)
        Mt[:, 2, 0], Mt[:, 2, 1] = -be*vq[:, 0]/den, -be*vq[:, 1]/den
        pn = q.copy()
        pn[:, 2] = H*q[:, 2] + S*Eq
        vp = pn/np.sqrt(1 + (pn**2).sum(1))[:, None]
        gl = S/Eq[:, None]*(vp[:, 2:3]*vp - np.array([0, 0, 1]))
        xn_ = np.einsum('nba,nb->na', Mt, xf) + 0.5j*gl
        Xn = math.sqrt((ww*(abs(xn_)**2).sum(1)).sum())
        Xo = math.sqrt((ww*(abs(xf)**2).sum(1)).sum())
        Pn, Po = (math.sqrt((ww*(z**2).sum(1)).sum()) for z in (pn, q))
        assert Xn <= math.exp(et)*Xo + S/2 + 1e-12
        assert Pn <= math.exp(et)*Po + S + 1e-12
print('ok   bounds of the mean square position and momentum after a boost (numerical)')

# generator: d/d eta at 0 of the boost is -c kappa_3/(i hbar), kappa = (E x + x E)/(2 c^2)
P0 = {p[0]: sp.Rational(1, 3), p[1]: -2, p[2]: sp.Rational(3, 4), c: 2, m: sp.Rational(1, 2), hb: 3}
test = lambda *z: (z[0] + I*z[1]**2 + z[2]**3)*sp.exp(I*z[0]*z[2])
ft = test(*p)
uft = (sp.sqrt(J)*test(*Q)).subs({ch: sp.cosh(eta), sh: sp.sinh(eta)})


def kappa(a, g):
    return (E*X(a, g) + X(a, E*g))/(2*c**2)


lhs = sp.diff(uft, eta).subs(eta, 0)
assert abs(sp.N((lhs - (-c*kappa(2, ft)/(I*hb))).subs(P0), 30)) < 1e-25
# the centre of energy moves uniformly: kappa(x + t v) = kappa + t p;  [kappa_a, E]/(i hbar) = p_a
for a in range(3):
    assert sp.simplify((kappa(a, E*f) - E*kappa(a, f))/(I*hb) - p[a]*f) == 0
print('ok   generator of the boosts, [kappa, E]/(i hbar) = p')


# ------------------------------------------------------------------ field translations
def add(*vs):
    out = {}
    for v_ in vs:
        for n, co in v_.items():
            out[n] = out.get(n, 0) + co
    return {n: co for n, co in out.items() if sp.expand(co) != 0}


def scale(s, v_):
    return {n: sp.expand(s*co) for n, co in v_.items()}


def shift(n, j, d_):
    return n[:j] + (n[j] + d_,) + n[j+1:]


def cr(g_, v_):                                        # a^+(g)
    return add(*[{shift(n, j, 1): g_[j]*co for n, co in v_.items()} for j in range(len(g_))])


def an(g_, v_):                                        # a(g)
    return add(*[{shift(n, j, -1): sp.conjugate(g_[j])*n[j]*co for n, co in v_.items() if n[j]}
                 for j in range(len(g_))])


def ip(v_, w_):
    return sp.expand(sum(sp.conjugate(co)*w_[n]*sp.prod([sp.factorial(k) for k in n])
                         for n, co in v_.items() if n in w_))


def power(F, k, v_):
    for _ in range(k):
        v_ = F(v_)
    return v_


def cint():
    return sp.Integer(random.randint(-2, 2)) + I*random.randint(-2, 2)


for _ in range(4):
    hs = [3, 5]
    ff = [cint(), cint()]
    hf = [a*b for a, b in zip(hs, ff)]
    qf = sum(a*abs(b)**2 for a, b in zip(hs, ff))
    nf = sum(abs(b)**2 for b in ff)
    psi = add(*[{(random.randint(0, 2), random.randint(0, 2)): cint()} for _ in range(3)])
    Xf = lambda v_: add(cr(ff, v_), scale(-1, an(ff, v_)))
    Yf = lambda v_: add(cr(hf, v_), an(hf, v_))
    D = lambda v_: {n: (hs[0]*n[0] + hs[1]*n[1])*co for n, co in v_.items() if sum(n)}
    assert not add(D(Xf(psi)), scale(-1, Xf(D(psi))), scale(-1, Yf(psi)))
    assert not add(Yf(Xf(psi)), scale(-1, Xf(Yf(psi))), scale(-2*qf, psi))
    for k in range(1, 5):
        rhs = add(power(Xf, k, D(psi)), scale(k, power(Xf, k-1, Yf(psi))),
                  scale(k*(k-1)*qf, power(Xf, k-2, psi)) if k > 1 else {})
        assert not add(D(power(Xf, k, psi)), scale(-1, rhs))
    # W^+ a_j W = a_j + f_j to first order and exactly, because [a_j, X] = f_j is a number
    for j in range(2):
        ej = [int(i == j) for i in range(2)]
        assert not add(an(ej, Xf(psi)), scale(-1, Xf(an(ej, psi))), scale(-ff[j], psi))
    # <D> after the translation = sum h_j ||(a_j + f_j) psi||^2
    Df = add(D(psi), Yf(psi), scale(qf, psi))
    tot = 0
    for j in range(2):
        ej = [int(i == j) for i in range(2)]
        w_ = add(an(ej, psi), scale(ff[j], psi))
        tot += hs[j]*ip(w_, w_)
    assert sp.expand(ip(psi, Df) - tot) == 0
print('ok   D X^k, W(f)^+ D W(f) = D + a^+(hf) + a(hf) + <f|hf>, <D>')

# N S_N(chi) = sum_j h_j^(2k) S_(N-1)(a_j chi), with S_N the square of the norm of G^k chi on N particles
for k in range(3):
    chi = add(*[{(random.randint(0, 3), random.randint(0, 3)): cint()} for _ in range(6)])
    G2 = lambda v_: {n: (hs[0]**n[0]*hs[1]**n[1])**(2*k)*co for n, co in v_.items()}
    SN = lambda N_, v_: ip(*[{n: co for n, co in z.items() if sum(n) == N_} for z in (v_, G2(v_))])
    for N_ in range(1, 7):
        assert sp.expand(N_*SN(N_, chi) - sum(hs[j]**(2*k)*SN(N_-1, an([int(i == j) for i in range(2)], chi))
                                              for j in range(2))) == 0
# sum_N b(N,M) x^N = (1 + 2x)^M e^(2 g^2 x)
g_, x_ = sp.symbols('g x', positive=True)
bb = {(0, M): sp.Integer(1) for M in range(5)}
for N_ in range(1, 6):
    for M in range(5):
        bb[N_, M] = sp.expand(((2*M*bb[N_-1, M-1] if M else 0) + 2*g_**2*bb[N_-1, M])/N_)
for M in range(5):
    lhs = sp.series((1 + 2*x_)**M*sp.exp(2*g_**2*x_), x_, 0, 6).removeO()
    assert sp.expand(lhs - sum(bb[N_, M]*x_**N_ for N_ in range(6))) == 0
print('ok   recursion for the norm of G^k on N particles, generating function of b(N,M)')

# ||G^k W(f) psi|| <= e^(|h^k f|^2) ||G^(k+1) psi||, one mode. The amplitudes of W(f) psi are computed from
# W(f) a^+ = (a^+ - conj f) W(f) with 60 digits, because h^(kn) enlarges the errors.
mp.mp.dps = 60
rnd = random.Random(2)
for _ in range(60):
    h1, k = rnd.choice([3, 5, 7]), rnd.choice([0, 1, 2])
    f1 = mp.mpc(rnd.gauss(0, 1), rnd.gauss(0, 1))*rnd.choice([.02, .1, .4, 1])/mp.sqrt(h1**k)
    psi = [mp.mpc(rnd.gauss(0, 1), rnd.gauss(0, 1)) for _ in range(rnd.randint(1, 6))]
    K = 260
    v_ = [mp.exp(-abs(f1)**2/2)*f1**n/mp.sqrt(mp.factorial(n)) for n in range(K)]
    out = [mp.mpc(0)]*K
    for l, co in enumerate(psi):
        out = [o + co*z/mp.sqrt(mp.factorial(l)) for o, z in zip(out, v_)]
        v_ = [(mp.sqrt(n)*v_[n-1] if n else 0) - mp.conj(f1)*v_[n] for n in range(K)]
    assert abs(sum(abs(z)**2 for z in out)/sum(abs(z)**2 for z in psi) - 1) < 1e-20
    lhs = mp.sqrt(sum(h1**(2*k*n)*abs(z)**2 for n, z in enumerate(out)))
    rhs = mp.exp(h1**(2*k)*abs(f1)**2)*mp.sqrt(sum(h1**(2*(k+1)*n)*abs(z)**2 for n, z in enumerate(psi)))
    assert lhs <= rhs
print('ok   bound of G^k W(f) by G^(k+1) (60 digits)')

# the classical field: f = (omega^(1/2) phi_c + i omega^(-1/2) pi_c)/sqrt(2 hbar), one mode
pc, qc, k1 = sp.symbols('phi_c pi_c k', real=True)
fc = (sp.sqrt(w)*pc + I*qc/sp.sqrt(w))/sp.sqrt(2*hb)
assert sp.simplify(sp.sqrt(hb/2)*2*sp.re(fc)*k1/sp.sqrt(w) - k1*pc) == 0
assert sp.simplify(sp.sqrt(hb/2)*2*sp.im(fc)*k1*sp.sqrt(w) - k1*qc) == 0
print('ok   shift of phi and pi by a classical field')

# ------------------------------------------------------------------ the massless field
r, s = sp.symbols('r s', positive=True)
F = sp.Function('F')
lap = lambda g_: sp.diff(g_, r, 2) + 2/r*sp.diff(g_, r)
lhs = lap(sp.exp(-I*s*r)*F(r))*sp.exp(I*s*r)
assert sp.simplify(lhs - ((-s**2 - 2*I*s/r)*F(r) - 2*I*s*sp.diff(F(r), r) + lap(F(r)))) == 0
x = sp.symbols('x', positive=True)
assert sp.integrate(r**-2*r**2, (r, 0, 1)) == 1                       # (1/r)^2 is integrable
assert sp.integrate((1 + r)**-4*r**2, (r, 0, sp.oo)) == sp.Rational(1, 3)   # (1+|x|)^-4 is integrable
# boost: the limit (ch - sh cos)^(1/2) f(0) at p = 0 depends on the direction
gf = lambda ct_: sp.sqrt(ch - sh*ct_)
assert sp.simplify((gf(1)**2 - gf(-1)**2) + 2*sh) == 0
print('ok   m = 0: Laplacian of e^(-is|p|) F, integrability at p = 0')

# tail of the position density for f = e^(-p^2/2), s = 1: |x|^4 f_t(x) -> constant (numerical)
mp.mp.dps = 25


def ft_(R):
    """(2/pi)^(1/2)/R int_0^oo q sin(qR) e^(-iq - q^2/2) dq, on a rotated contour split in e^(+-iqR)"""
    a = lambda b: mp.quad(lambda q: q*mp.exp(1j*b*q - q**2/2), mp.linspace(0, 12, 200))
    return mp.sqrt(2/mp.pi)/R*(a(R - 1) - a(-R - 1))/2j


vals = [abs(ft_(R))*R**4 for R in (15, 30, 60)]
lim = mp.sqrt(2/mp.pi)*2                                              # from -i s |p| f(0) at p = 0
assert abs(vals[2]/lim - 1) < 0.01 and abs(vals[2] - lim) < abs(vals[0] - lim)
print('ok   m = 0: the wave function falls off like |x|^-4 (numerical): |x|^4 |f| =',
      ', '.join(mp.nstr(z, 5) for z in vals), '->', mp.nstr(lim, 5))

# one particle for m = 0, in units of hbar/ell: the lowest eigenfunctions at p = 0 if 1/p^2 or 1/p^4 is added to h
s_ = (sp.sqrt(5) - 1)/2
assert sp.simplify(s_*(s_ + 1) - 1) == 0 and abs(float(s_) - 0.62) < 0.005
assert sp.simplify(lap(r**s_) - r**s_/r**2) == 0                      # -Laplacian + 1/r^2 on r^s
e4 = sp.exp(-1/r)
assert sp.simplify(lap(e4) - e4/r**4) == 0                            # -Laplacian + 1/r^4 on e^(-1/r)
print('ok   m = 0: |p|^0.62 for h + 1/p^2, e^(-1/|p|) for h + 1/p^4')

# ------------------------------------------------------------------ Wightman's domain
# a(w) a^+(f_1)...a^+(f_n) Omega = sum_i <w|f_i> times the product without f_i (exact)
vac = {(0, 0, 0): sp.Integer(1)}
for _ in range(20):
    fs = [[cint() for _ in range(3)] for _ in range(4)]
    wv = [cint() for _ in range(3)]
    prod = vac
    for f_ in fs:
        prod = cr(f_, prod)
    rhs = {}
    for i in range(4):
        q_ = vac
        for i1 in range(4):
            if i1 != i:
                q_ = cr(fs[i1], q_)
        rhs = add(rhs, scale(sum(sp.conjugate(a)*b for a, b in zip(wv, fs[i])), q_))
    assert not add(an(wv, prod), scale(-1, rhs))
print('ok   a(w) on products of creation operators')

print('all checks passed')
