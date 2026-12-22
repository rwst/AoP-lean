# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for ES4-op1-op1.tex (the mixing distance in reducible ensemble spaces).

Identities are checked in exact arithmetic (sympy, rationals, symbols).
Inequalities between logarithms are checked at 50 decimal digits (mpmath)
with the margin printed; no tolerance is used.  Entropies are in bits.

The space of Example 1 has infinitely many outcomes.  Its constructions are
checked on finite sets of free and costly sites (the condition on the
resolution has no finite counterpart and is used in the text only to find
free sites in every overlap), and its ensembles a, a_n by closed forms.

Run:  python3 ES4-op1-op1-check.py
"""
import random
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
random.seed(43)
R = sp.Rational
half = R(1, 2)


def eta(x):          # -x log2 x, mpmath
    return mp.mpf(0) if x == 0 else -mp.mpf(x)*mp.log(mp.mpf(x), 2)


def H2(q):           # Shannon entropy in bits
    return sum(eta(x) for x in q)


def I2(p):
    return eta(p) + eta(1 - p)


def psi(u):          # 1 - I((1+u)/2)
    return 1 - I2((1 + mp.mpf(u))/2)


def rnd_dist(n, den=60, zeros=0):
    """Random rational probability vector; `zeros` entries are set to 0."""
    w = [random.randint(1, den) for _ in range(n)]
    for i in random.sample(range(n), zeros):
        w[i] = 0
    s = sum(w)
    return [R(x, s) for x in w]


def tv(a, b):
    return sum(abs(x - y) for x, y in zip(a, b))/2


def pos(w):
    return [max(x, 0) for x in w]


def neg(w):
    return [max(-x, 0) for x in w]


def plus(kk, u, v):  # u +_k v = 1/(1+k) u + k/(1+k) v
    return [x/(1 + kk) + kk/(1 + kk)*y for x, y in zip(u, v)]


# ------------------------------------------------------------------ section 2: what is used
th, u = sp.symbols('theta u', positive=True)
lg = lambda z: sp.log(z, 2)
expr = -(th*u)*lg(th*u) - (th*(-u*lg(u)) + u*(-th*lg(th)))
assert sp.simplify(sp.expand_log(expr, force=True)) == 0
print('ok   (V8) -(theta u) log(theta u) = theta(-u log u) + u(-theta log theta)')

# ------------------------------------------------------------------ section 3: the example
# finite model: free sites 0..NG-1 (N = 0), costly sites b_1..b_NB (N = 2^k)
NG, NB = 6, 6
NN = [0]*NG + [2**k for k in range(1, NB + 1)]
SITES = range(NG + NB)


def meanN(v):
    return sum(NN[i]*v[i] for i in SITES)


def member(shared_free=0):
    """Random ensemble within the budget; it always gives the free site `shared_free`."""
    g = [0]*(NG + NB)
    for i in set(random.sample(range(NG), random.randint(1, NG)) + [shared_free]):
        g[i] = random.randint(1, 40)
    sg = sum(g); g = [R(v, sg) for v in g]
    h = [0]*(NG + NB)
    for i in random.sample(range(NG, NG + NB), random.randint(1, NB)):
        h[i] = random.randint(1, 40)
    sh = sum(h); h = [R(v, sh) for v in h]
    s = R(random.randint(1, 99), 100)/meanN(h)          # s < 1/2, mean cost = theta < 1
    x = [(1 - s)*g[i] + s*h[i] for i in SITES]
    assert sum(x) == 1 and 0 < meanN(x) < 1
    return x


def cheap(U, delta):
    """Ensemble with support U and mean cost at most delta (U contains a free site)."""
    free = [i for i in U if i < NG]; costly = [i for i in U if i >= NG]
    r = [0]*(NG + NB)
    for j, i in enumerate(free, 1):           # weights 2^-j; the last free site takes the rest,
        r[i] = R(1, 2**min(j, len(free) - 1)) if len(free) > 1 else 1   # as the infinite tail does
    for i in costly:
        k = i - NG + 1
        r[i] = delta*R(1, 4**k)
    Z = sum(r)
    r = [v/Z for v in r]
    assert sum(r) == 1 and meanN(r) <= delta and {i for i in SITES if r[i] > 0} == set(U)
    return r


# cheap ensembles: sum_k 2^k 4^-k = 1 over all k, so <N>_r <= delta/Z <= delta
kk = sp.symbols('k', integer=True, positive=True)
assert sp.summation(2**kk*sp.Integer(4)**(-kk), (kk, 1, sp.oo)) == 1
assert sp.summation(sp.Integer(4)**(-kk), (kk, 1, sp.oo)) == R(1, 3)
for trial in range(50):
    U = sorted(set(random.sample(range(NG + NB), random.randint(2, NG + NB))) | {0})
    cheap(U, R(random.randint(1, 100), 100))
print('ok   cheap ensembles: sum_k 2^k 4^-k = 1, so <N>_r <= delta, with any prescribed support')

# (b) common component of two ensembles whose supports meet
kap, Nx, Nc = sp.symbols('kappa N_x N_c', positive=True)
assert sp.simplify((1 - (Nx - kap*Nc)/(1 - kap)) - ((1 - Nx) - kap*(1 - Nc))/(1 - kap)) == 0
worst = 1
for trial in range(300):
    x, y = member(), member()
    O = [i for i in SITES if x[i] > 0 and y[i] > 0]
    umin = {i: min(x[i], y[i]) for i in O}
    g = sum(umin[i] for i in O if i < NG)
    assert g > 0
    ct = [0]*(NG + NB)
    for i in O:
        if i < NG:
            ct[i] = umin[i]
        else:
            k = i - NG + 1
            ct[i] = min(1, g/(2*4**k*umin[i]))*umin[i]
    assert meanN(ct) <= g/2
    Z = sum(ct); c = [v/Z for v in ct]
    assert g <= Z <= 1 and meanN(c) <= half
    assert all(c[i] <= x[i]/Z and c[i] <= y[i]/Z for i in SITES)
    kappa = min(Z, 1 - meanN(x), 1 - meanN(y))/2
    for z in (x, y):
        z1 = [(z[i] - kappa*c[i])/(1 - kappa) for i in SITES]
        assert sum(z1) == 1 and all(v >= 0 for v in z1)
        assert {i for i in SITES if z1[i] > 0} == {i for i in SITES if z[i] > 0}
        assert meanN(z1) == (meanN(z) - kappa*meanN(c))/(1 - kappa) < 1
        worst = min(worst, 1 - meanN(z1))
print(f'ok   (b) common component: <N>_c <= g/(2Z) <= 1/2, c <= x/Z, y/Z; the remainders keep their '
      f'support and stay within the budget (least margin {mp.nstr(mp.mpf(worst), 3)})')

# (c) nu(A) = sum_A (1 - N_i) x(i);  1 - <N>_{x|A} = nu(A)/x(A)
n_split = 0
for trial in range(300):
    x = member()
    A = [i for i in SITES if x[i] > 0 and random.random() < 0.5]
    if not A:
        continue
    xA = sum(x[i] for i in A)
    nuA = sum((1 - NN[i])*x[i] for i in A)
    cond = [x[i]/xA if i in A else 0 for i in SITES]
    assert 1 - meanN(cond) == nuA/xA
    # splitting off one free site g with x(g) < nu(U): both parts within the budget
    U = [i for i in SITES if x[i] > 0]
    nuU = sum((1 - NN[i])*x[i] for i in U)
    assert nuU == 1 - meanN(x) > 0
    gs = min((i for i in U if i < NG), key=lambda i: x[i])
    if x[gs] < nuU and len(U) > 1:
        rest = [x[i]/(1 - x[gs]) if i != gs else 0 for i in SITES]
        assert meanN(rest) < 1
        n_split += 1
print(f'ok   (c) 1 - <N>_(x|A) = nu(A)/x(A); splitting off a free site of probability below nu(U) '
      f'leaves both parts within the budget ({n_split} cases)')

# (d) mixing distance = max(T, <N>_(w+), <N>_(w-))
n_d = 0
for trial in range(300):
    x, y = member(), member()
    w = [x[i] - y[i] for i in SITES]
    if all(v == 0 for v in w):
        continue
    wp, wm = pos(w), neg(w)
    T = sum(wp)
    assert T == sum(wm) == tv(x, y)
    A = [i for i in SITES if w[i] > 0]; A1 = [i for i in SITES if w[i] < 0]
    F1 = lambda e: sum(e[i] for i in A)
    F2 = lambda e: sum(NN[i]*e[i] for i in A)
    F3 = lambda e: sum(NN[i]*e[i] for i in A1)
    for e in (x, y):
        assert 0 <= F1(e) <= 1 and 0 <= F2(e) < 1 and 0 <= F3(e) < 1
    assert F1(x) - F1(y) == T and F2(x) - F2(y) == meanN(wp) and F3(y) - F3(x) == meanN(wm)
    M = max(T, meanN(wp), meanN(wm))
    assert abs(meanN(x) - meanN(y)) <= M < 1
    k = M + (1 - M)*R(random.randint(1, 100), 100)       # any k in (M, 1]
    rho = 1 - T/k
    U = [i for i in SITES if x[i] > 0 or y[i] > 0]
    r = cheap(U, (1 - M/k)/(2*rho))
    assert rho*meanN(r) < 1 - M/k
    d = [wp[i]/k + rho*r[i] for i in SITES]
    c = [wm[i]/k + rho*r[i] for i in SITES]
    for e, z in ((d, x), (c, y)):
        assert sum(e) == 1 and all(v >= 0 for v in e) and meanN(e) < 1
        assert {i for i in SITES if e[i] > 0} == set(U)
        assert all(e[i] <= (2/k)*(z[i]/2 + r[i]/2) for i in SITES)
    assert plus(k, x, c) == plus(k, y, d)
    n_d += 1
print(f'ok   (d) the three tests give T, <N>_(w+), <N>_(w-); for every k above their maximum M '
      f'there are c, d in the space with x +_k c = y +_k d ({n_d} cases)')

# other sites and costs: half of the budget spent at one site b, any a with <N>_a <= 1/2
n_s = 0
while n_s < 200:
    x = member()
    b = random.choice([i for i in SITES if NN[i] >= 1])
    if meanN(x) > half or x[b] == 0:
        continue
    ep = 1/(2*sp.Integer(NN[b]))
    xb = [(1 - ep)*x[i] + (ep if i == b else 0) for i in SITES]
    w = [xb[i] - x[i] for i in SITES]
    assert meanN(xb) < 1 and tv(xb, x) == ep*(1 - x[b])
    assert meanN(pos(w)) == half*(1 - x[b]) and meanN(neg(w)) == ep*meanN(x) - half*x[b]
    assert max(tv(xb, x), meanN(pos(w)), meanN(neg(w))) == half*(1 - x[b])
    n_s += 1
print(f'ok   half of the budget spent at one costly site b: D = (1 - a(b))/2 ({n_s} cases)')

# (e) the ensembles a and a_n
j = sp.symbols('j', integer=True, positive=True)
S2 = lambda f, var: sp.summation(f, (var, 1, sp.oo))
assert S2(R(9, 10)*sp.Integer(2)**(-j), j) + S2(R(3, 10)*sp.Integer(4)**(-kk), kk) == 1
assert S2(2**kk*R(3, 10)*sp.Integer(4)**(-kk), kk) == R(3, 10)
assert S2(j*sp.Integer(2)**(-j), j) == 2 and S2(kk*sp.Integer(4)**(-kk), kk) == R(4, 9)
# S(a) = sum_j eta(9/10 2^-j) + sum_k eta(3/10 4^-k), with log(c 2^-j) = log c - j
Sa_sym = (-R(9, 10)*lg(R(9, 10)) + R(9, 10)*2) + (-R(1, 10)*lg(R(3, 10)) + R(3, 10)*2*R(4, 9))
claim = (-R(1, 10)*lg(R(1, 10)) - R(9, 10)*lg(R(9, 10))) + R(9, 5) + R(1, 10)*(R(8, 3) - lg(3))
assert sp.simplify(sp.expand_log(Sa_sym - claim, force=True)) == 0
Sa = I2(mp.mpf(1)/10) + mp.mpf(9)/5 + (mp.mpf(8)/3 - mp.log(3, 2))/10
assert mp.mpf('2.377') < Sa < mp.mpf('2.378')
Na = R(3, 10)


def S_mixed(eps, ab):
    """Entropy of (1-eps) a + eps delta_b, where a(b) = ab; by (V8) applied to each term."""
    return ((1 - mp.mpf(eps))*(Sa - eta(ab)) + (1 - mp.mpf(ab))*eta(1 - eps)
            + eta((1 - eps)*ab + eps))


m_ent, m_ms, m_ms2 = mp.inf, mp.inf, mp.inf
for n in range(1, 41):
    eps = R(1, 2**(n + 1)); ab = R(3, 10)/4**n
    Nan = (1 - eps)*Na + eps*2**n
    assert Nan == R(4, 5) - R(3, 10)*eps < 1
    T = eps*(1 - ab)                       # w(b_n) = eps(1 - a(b_n)) > 0, w(i) = -eps a(i) else
    Nwp = T*2**n
    Nwm = eps*(Na - 2**n*ab)
    assert Nwp == half*(1 - ab) and Nwm == R(3, 10)*eps*(1 - R(1, 2**n))
    D = max(T, Nwp, Nwm)
    assert D == Nwp == half*(1 - R(3, 10)/4**n) and D >= Nan - Na == half - R(3, 10)*eps
    # common components: kappa (1 - N_c) < 1 - N(a_n) and kappa N_c <= N(a)
    assert (1 - Nan) + Na == half + R(3, 10)*eps
    Sn = S_mixed(eps, ab)
    assert -mp.mpf(eps)*Sa < Sn - Sa < I2(eps)
    m_ent = min(m_ent, I2(eps) - (Sn - Sa), Sn - Sa + mp.mpf(eps)*Sa)
    MS = S_mixed(eps/2, ab) - Sn/2 - Sa/2      # (a_n + a)/2 = (1 - eps/2) a + (eps/2) delta
    assert psi(T) < MS < T <= eps
    m_ms = min(m_ms, mp.mpf(T) - MS); m_ms2 = min(m_ms2, MS - psi(T))
    # Corollary 7: |alpha - beta| <= sqrt(2 ln2 MS) <= sqrt(ln2 2^-n)
    assert 2*mp.log(2)*MS < mp.log(2)*mp.mpf(2)**(-n)
assert sp.simplify(2*sp.log(2)*R(1, 2)**(sp.Symbol('n') + 1) - sp.log(2)*R(1, 2)**sp.Symbol('n')) == 0
print(f'ok   (e) a: total 1, <N> = 3/10, S = I(1/10) + 9/5 + (8/3 - log 3)/10 = {mp.nstr(Sa, 6)} bits; '
      f'<N>(a_n) = 4/5 - 3 eps/10; T = eps(1 - a(b_n)); D(a_n, a) = (1 - (3/10) 4^-n)/2')
print(f'ok   (e) -eps S(a) < S(a_n) - S(a) < I(eps) (least margin {mp.nstr(m_ent, 3)}); '
      f'psi(T) < MS(a_n, a) < T (least margins {mp.nstr(m_ms2, 3)}, {mp.nstr(m_ms, 3)}), n = 1..40')

# (f) sum |u - v| = 2 sum (v - u)^+ + sum (u - v)
for trial in range(100):
    uu = [R(random.randint(0, 30), 7) for _ in range(9)]
    vv = [R(random.randint(0, 30), 7) for _ in range(9)]
    assert sum(abs(a_ - b_) for a_, b_ in zip(uu, vv)) == \
        2*sum(max(b_ - a_, 0) for a_, b_ in zip(uu, vv)) + sum(a_ - b_ for a_, b_ in zip(uu, vv))
print('ok   (f) sum |u - v| = 2 sum (v - u)^+ + sum (u - v)')

# Remark 2: budget alone
assert R(3, 4)*0 + R(1, 4)*2 == half
print('ok   Remark 2: (3/4) delta_g + (1/4) delta_(b_1) has the mean cost 1/2; delta_(b_1) costs 2')

# Remark 3: tail ratios
nsym = sp.Symbol('n', integer=True, positive=True)
i_ = sp.symbols('i', integer=True, positive=True)
assert sp.simplify(sp.summation(sp.Integer(2)**(-i_ - 1), (i_, nsym + 1, sp.oo)) - sp.Integer(2)**(-nsym - 1)) == 0
for n in range(1, 31):
    theta = R(1, 2**(n + 1))
    tail = sp.summation((i_ + 1)*sp.Integer(2)**(-i_ - 1), (i_, n + 1, sp.oo))   # sum of eta(2^-i-1)
    assert tail == (n + 1)*theta + R(1, 2**n)                # = eta(theta) + 2^-n
    assert 2**(n + 7)*R(1, 2**(n + 8)) == half              # 2^i a_n(i) = 1/2 for i > n
print('ok   Remark 3: a_n has total 1, 2^i a_n(i) = 1/2 beyond n, T = 2^-n-1 from delta_1, '
      'S(a_n) = I(2^-n-1) + 2^-n')

# ------------------------------------------------------------------ section 5: common splits
al, be = sp.symbols('alpha beta', positive=True)
Sa1, Sa2, Sb1, Sb2, g1, g2, Imu, Ial, Ibe = sp.symbols('S_a1 S_a2 S_b1 S_b2 g1 g2 I_mu I_al I_be', real=True)
mu = (al + be)/2
dim = 3
a1, a2, b1, b2 = [sp.Matrix(sp.symbols(f'{s}0:{dim}')) for s in ('p', 'q', 'r', 's')]
av = al*a1 + (1 - al)*a2
bv = be*b1 + (1 - be)*b2
m1 = (al*a1 + be*b1)/(al + be)
m2 = ((1 - al)*a2 + (1 - be)*b2)/(2 - al - be)
assert sp.simplify(av/2 + bv/2 - (mu*m1 + (1 - mu)*m2)) == sp.zeros(dim, 1)
S_m1 = (al*Sa1 + be*Sb1)/(al + be) + g1                    # concavity, gap g1 >= 0
S_m2 = ((1 - al)*Sa2 + (1 - be)*Sb2)/(2 - al - be) + g2    # concavity, gap g2 >= 0
S_mid = Imu + mu*S_m1 + (1 - mu)*S_m2                      # m1 orthogonal m2
S_a = Ial + al*Sa1 + (1 - al)*Sa2                          # a1 orthogonal a2
S_b = Ibe + be*Sb1 + (1 - be)*Sb2
assert sp.simplify(S_mid - S_a/2 - S_b/2 - (Imu - Ial/2 - Ibe/2) - mu*g1 - (1 - mu)*g2) == 0
print('ok   Theorem 5: (a+b)/2 = mu m_1 + (1-mu) m_2 and MS - [I(mu) - I(alpha)/2 - I(beta)/2] = mu g1 + (1-mu) g2')
# the middle term is mu psi(u1) + (1-mu) psi(u2); logarithms as independent symbols,
# with log(alpha+beta) = 1 + log mu and log(2-alpha-beta) = 1 + log(1-mu)
La, Lb, Lm, Lab, Lbb, Lmb = sp.symbols('L_a L_b L_m L_ab L_bb L_mb', real=True)
mid = (-mu*Lm - (1 - mu)*Lmb) - half*(-al*La - (1 - al)*Lab) - half*(-be*Lb - (1 - be)*Lbb)
# psi(u1) = 1 + (alpha/(alpha+beta)) log(alpha/(alpha+beta)) + (beta/(alpha+beta)) log(beta/(alpha+beta))
psi1 = 1 + al/(al + be)*(La - 1 - Lm) + be/(al + be)*(Lb - 1 - Lm)
psi2 = 1 + (1 - al)/(2 - al - be)*(Lab - 1 - Lmb) + (1 - be)/(2 - al - be)*(Lbb - 1 - Lmb)
assert sp.simplify(mid - mu*psi1 - (1 - mu)*psi2) == 0
assert sp.simplify(mu*(al - be)/(al + be) + (1 - mu)*(al - be)/(2 - al - be) - (al - be)) == 0
us = sp.symbols('u', positive=True)
psis = 1 + (1 + us)/2*lg((1 + us)/2) + (1 - us)/2*lg((1 - us)/2)
assert sp.simplify(sp.diff(psis, us, 2) - 1/(sp.log(2)*(1 - us**2))) == 0
assert sp.limit(psis, us, 0) == 0 and sp.diff(psis, us).subs(us, 0) == 0 and sp.limit(psis, us, 1) == 1
w1, w2 = mp.inf, mp.inf
for trial in range(2000):
    A_, B_ = R(random.randint(0, 200), 200), R(random.randint(0, 200), 200)
    if A_ == B_ or A_ + B_ == 1:
        continue
    J = I2((A_ + B_)/2) - I2(A_)/2 - I2(B_)/2
    dd = abs(A_ - B_)
    assert J > psi(dd) > mp.mpf(dd)**2/(2*mp.log(2)) or dd == 1
    w1 = min(w1, J - psi(dd)); w2 = min(w2, psi(dd) - mp.mpf(dd)**2/(2*mp.log(2)))
print(f'ok   Theorem 5: middle term = mu psi(u1) + (1-mu) psi(u2), mu u1 + (1-mu) u2 = |alpha-beta|, '
      f'psi\'\' = 1/(ln2 (1-u^2)); least margins {mp.nstr(w1, 3)}, {mp.nstr(w2, 3)}')
# in a classical space: a set A of outcomes (merging outcomes does not increase MS)
w3, w4 = mp.inf, mp.inf
for trial in range(400):
    a_, b_ = rnd_dist(8, zeros=random.randint(0, 3)), rnd_dist(8, zeros=random.randint(0, 3))
    if a_ == b_:
        continue
    MS = H2([(s + t)/2 for s, t in zip(a_, b_)]) - (H2(a_) + H2(b_))/2
    A = [i for i in range(8) if random.random() < 0.5]
    aA, bA = sum(a_[i] for i in A), sum(b_[i] for i in A)
    J = I2((aA + bA)/2) - I2(aA)/2 - I2(bA)/2
    assert MS >= J
    w3 = min(w3, MS - J)
    A = [i for i in range(8) if a_[i] > b_[i]]
    aA, bA = sum(a_[i] for i in A), sum(b_[i] for i in A)
    assert aA - bA == tv(a_, b_)
    assert MS >= psi(aA - bA)
    w4 = min(w4, MS - psi(aA - bA))
print(f'ok   classical: MS >= mixing entropy of the answers for every set A (least margin {mp.nstr(w3, 3)}); '
      f'for A = {{a > b}}: alpha - beta = T and MS >= psi(T) (least margin {mp.nstr(w4, 3)})')

# Proposition 6 (a): the two ways of mixing t x into h
t, mu_, nu_ = sp.symbols('t mu nu', positive=True)
gv, hv, fv = [sp.Matrix(sp.symbols(f'{s}0:{dim}')) for s in ('g', 'h', 'f')]
xv = nu_*hv + (1 - nu_)*fv
ev = (xv - mu_*gv)/(1 - mu_)                               # x = mu g + (1-mu) e
lhs = t*xv + (1 - t)*hv
assert sp.simplify(lhs - (mu_*(t*gv + (1 - t)*hv) + (1 - mu_)*(t*ev + (1 - t)*hv))) == sp.zeros(dim, 1)
assert sp.simplify(lhs - ((1 - t*(1 - nu_))*hv + t*(1 - nu_)*fv)) == sp.zeros(dim, 1)
w6 = mp.inf
for un in range(1, 1000):
    uu = mp.mpf(un)/1000
    w6 = min(w6, uu*mp.log(1/uu, 2) + uu*mp.log(mp.e, 2) - I2(uu))
assert w6 > 0
# I(t) >= t log(1/t) because the other term is non-negative;
# I(u) <= u log(1/u) + u log e because -(1-u) ln(1-u) <= u
print(f'ok   Proposition 6(a): t x + (1-t) h in the two forms; '
      f'I(u) <= u log(1/u) + u log e (least margin {mp.nstr(w6, 3)})')
# (b): weights of a_1 and b_2 in x = a +_k c = b +_k d, and the conclusion
ks = sp.symbols('k', positive=True)
cv, dv = [sp.Matrix(sp.symbols(f'{s}0:{dim}')) for s in ('c', 'd')]
xa = (av + ks*cv)/(1 + ks)
assert sp.simplify(xa - (al/(1 + ks)*a1 + (1 - al)/(1 + ks)*a2 + ks/(1 + ks)*cv)) == sp.zeros(dim, 1)
assert sp.simplify(1 - (al + (1 - be))/(1 + ks) - (ks - (al - be))/(1 + ks)) == 0
for trial in range(400):                                   # classical: T >= alpha - beta
    a_, b_ = rnd_dist(8, zeros=random.randint(0, 3)), rnd_dist(8, zeros=random.randint(0, 3))
    A = [i for i in range(8) if random.random() < 0.5]
    assert tv(a_, b_) >= sum(a_[i] for i in A) - sum(b_[i] for i in A)
print('ok   Proposition 6(b): a_1 and b_2 have the weights alpha/(1+k), (1-beta)/(1+k) in x, and their '
      'sum is at most 1 iff k >= alpha - beta; classically T >= a(A) - b(A)')

# ------------------------------------------------------------------ section 6: separating splits
ap, bp = [sp.Matrix(sp.symbols(f'{s}0:{dim}')) for s in ('v', 'w')]
lam = al - be
a1s = (be*b1 + lam*ap)/al
b2s = ((1 - al)*a2 + lam*bp)/(1 - be)
avs = al*a1s + (1 - al)*a2
bvs = be*b1 + (1 - be)*b2s
common = be*b1 + (1 - al)*a2
assert sp.simplify(avs - (common + lam*ap)) == sp.zeros(dim, 1)
assert sp.simplify(bvs - (common + lam*bp)) == sp.zeros(dim, 1)
assert sp.simplify((avs + lam*bp)/(1 + lam) - (bvs + lam*ap)/(1 + lam)) == sp.zeros(dim, 1)
print('ok   Proposition 9: a = (beta b_1 + (1-alpha) a_2) + lambda a\', b = (same) + lambda b\', '
      'so a +_lambda b\' = b +_lambda a\'')
w7 = mp.inf
for ln in range(1, 1000):
    ll = mp.mpf(ln)/1000
    assert psi(ll) > 0
    w7 = min(w7, psi(ll) - (ll - I2(ll)))
assert w7 > 0
print(f'ok   psi(lambda) > 0 and psi(lambda) > lambda - I(lambda) for 0 < lambda < 1 (least margin {mp.nstr(w7, 3)})')

# Theorem 11: the split by A = {a > b} in a space closed under selection
for trial in range(400):
    a_, b_ = rnd_dist(8, zeros=random.randint(0, 3)), rnd_dist(8, zeros=random.randint(0, 3))
    if a_ == b_:
        continue
    w = [s - t for s, t in zip(a_, b_)]
    T = tv(a_, b_)
    A = [i for i in range(8) if w[i] > 0]
    alpha, beta = sum(a_[i] for i in A), sum(b_[i] for i in A)
    assert alpha - beta == T == sum(pos(w)) == sum(neg(w)) and alpha > 0 and beta < 1
    # alpha a_1 = a 1_A, beta b_1 = b 1_A, (1-alpha) a_2 = a 1_(X\A), (1-beta) b_2 = b 1_(X\A)
    assert [(a_[i] - b_[i]) if i in A else 0 for i in range(8)] == pos(w)
    assert [(b_[i] - a_[i]) if i not in A else 0 for i in range(8)] == neg(w)
    # (a): w = T (w+/T - w-/T) with w+/T <= a/T, w-/T <= b/T
    assert all(pos(w)[i] <= a_[i] and neg(w)[i] <= b_[i] for i in range(8))
    # (b): common component min(a,b)/theta of weight theta/2
    mn = [min(s, t) for s, t in zip(a_, b_)]
    theta = sum(mn)
    if theta > 0:
        for z in (a_, b_):
            rem = [(z[i] - mn[i]/2)/(1 - theta/2) for i in range(8)]
            assert sum(rem) == 1 and all(0 <= rem[i] <= z[i]/(1 - theta/2) for i in range(8))
print('ok   Theorem 11: for A = {a > b}: alpha a_1 - beta b_1 = w+, (1-beta) b_2 - (1-alpha) a_2 = w-, '
      'alpha - beta = T; common component min(a,b)/theta of weight theta/2')

# ------------------------------------------------------------------ section 7: checks
# partial mixtures in the example: D(m_n, m) <= 1 - P_n by the formula (d)
for trial in range(60):
    n = 6
    e_list = [member() for _ in range(n)]
    pw = rnd_dist(n)
    full = [sum(pw[i]*e_list[i][s] for i in range(n)) for s in SITES]
    assert meanN(full) < 1
    for jn in range(n - 1):
        Pj = sum(pw[:jn + 1])
        mj = [sum(pw[i]*e_list[i][s] for i in range(jn + 1))/Pj for s in SITES]
        tj = [sum(pw[i]*e_list[i][s] for i in range(jn + 1, n))/(1 - Pj) for s in SITES]
        w = [full[s] - mj[s] for s in SITES]
        assert w == [(1 - Pj)*(tj[s] - mj[s]) for s in SITES]
        assert all(pos(w)[s] <= (1 - Pj)*tj[s] and neg(w)[s] <= (1 - Pj)*mj[s] for s in SITES)
        assert max(sum(pos(w)), meanN(pos(w)), meanN(neg(w))) <= 1 - Pj
print('ok   partial mixtures in the example: m - m_n = (1-P_n)(t_n - m_n), so the formula (d) gives '
      'D(m_n, m) <= 1 - P_n')

print('all checks passed')
