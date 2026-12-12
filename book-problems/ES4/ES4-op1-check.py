# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for ES4-op1.tex (is the mixing distance continuous?).

Identities are checked in exact arithmetic (sympy, rationals, symbols).
Inequalities between logarithms are checked at 50 decimal digits (mpmath)
with the margin printed; no tolerance is used.  Entropies are in bits.

Run:  python3 ES4-op1-check.py
"""
import random
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
random.seed(41)
R = sp.Rational
half = R(1, 2)


def rnd_dist(n, den=60):
    """Random rational probability vector with all entries > 0."""
    w = [random.randint(1, den) for _ in range(n)]
    s = sum(w)
    return [R(x, s) for x in w]


def tv(a, b):
    return sum(abs(x - y) for x, y in zip(a, b))/2


def H2(q):           # Shannon entropy in bits, mpmath
    return -sum(mp.mpf(x)*mp.log(x, 2) for x in q if x != 0)


def I2(p):
    return H2([p, 1 - p])


def mix(w, u, v):    # w u + (1-w) v
    return w*u + (1 - w)*v


def plus(kk, u, v):  # u +_k v = 1/(1+k) u + k/(1+k) v
    return u/(1 + kk) + kk/(1 + kk)*v


# ------------------------------------------------------------------ section 2: what is used
k, p = sp.symbols('k p', positive=True)
dim = 3
a, c, d, e, x, y = [sp.Matrix(sp.symbols(f'{s}0:{dim}')) for s in 'acdexy']
# (U2) c +_k x = d +_k y  =>  (pe+(1-p)c) +_((1-p)k) x = (pe+(1-p)d) +_((1-p)k) y
dd = c + k*(x - y)
assert sp.simplify(plus((1 - p)*k, mix(p, e, c), x) - plus((1 - p)*k, mix(p, e, dd), y)) == sp.zeros(dim, 1)
print('ok   (U2) common component: D(pe+(1-p)c, pe+(1-p)d) <= (1-p) D(c,d)')
# (U3) a +_k c = b +_k d  =>  F(a) - F(b) = k (F(d) - F(c)) for affine F
b = a + k*(c - d)
Fv = sp.Matrix(sp.symbols('F0:3')).T
assert sp.simplify(plus(k, a, c) - plus(k, b, d)) == sp.zeros(dim, 1)
assert sp.simplify((Fv*(a - b))[0] - k*(Fv*(d - c))[0]) == 0
print('ok   (U3) affine maps: F(a)-F(b) = k(F(d)-F(c)), so |F(a)-F(b)| <= (F_+ - F_-) D(a,b)')

# ------------------------------------------------------------------ section 4: infinite mixtures
# partial mixtures and the limit: m = P_n m_n + (1-P_n) t_n gives D(m_n, m) <= 1 - P_n
for trial in range(30):
    n = 8
    e_list = [rnd_dist(5) for _ in range(n)]
    pw = rnd_dist(n)
    full = [sum(pw[i]*e_list[i][t] for i in range(n)) for t in range(5)]
    for j in range(n - 1):
        Pj = sum(pw[:j + 1])
        mj = [sum(pw[i]*e_list[i][t] for i in range(j + 1))/Pj for t in range(5)]
        tj = [sum(pw[i]*e_list[i][t] for i in range(j + 1, n))/(1 - Pj) for t in range(5)]
        assert all(Pj*mj[t] + (1 - Pj)*tj[t] == full[t] for t in range(5))
        assert tv(mj, full) == (1 - Pj)*tv(mj, tj) <= 1 - Pj
print('ok   m = P_n m_n + (1-P_n) t_n, so D(m_n, m) = (1-P_n) D(m_n, t_n) <= 1 - P_n')
# two partial mixtures, n < n': D(m_n, m_n') <= 1 - P_n/P_n' <= 1 - P_n
for trial in range(30):
    n = 8
    e_list = [rnd_dist(5) for _ in range(n)]
    pw = rnd_dist(n + 1)                     # the last weight stands for the cases beyond n
    P_ = [sum(pw[:j + 1]) for j in range(n)]
    m_ = [[sum(pw[i]*e_list[i][t] for i in range(j + 1))/P_[j] for t in range(5)] for j in range(n)]
    for j in range(n):
        for l in range(j + 1, n):
            assert tv(m_[j], m_[l]) <= 1 - P_[j]/P_[l] <= 1 - P_[j]
print("ok   two partial mixtures, n < n': D(m_n, m_n') <= 1 - P_n/P_n' <= 1 - P_n")


# ------------------------------------------------------------------ section 5: the two examples
# --- example: unreliable channels.  X = {0,1,2,...}, eps_1 = 1, eps_i = 2^(1-i),
#     e_0 = delta_0, e_i = (1-eps_i) delta_0 + eps_i delta_i,  x = sum q_i e_i
xs = sp.symbols('x', positive=True)
eta = -xs*sp.log(xs, 2)
assert sp.solve(sp.diff(eta, xs), xs) == [sp.exp(-1)]
assert sp.simplify(eta.subs(xs, sp.exp(-1)) - 1/(sp.E*sp.log(2))) == 0
assert sp.diff(eta, xs, 2).subs(xs, sp.exp(-1)) < 0
def eta_(t):
    return -t*sp.log(t, 2)
qs, es, lam = sp.symbols('q epsilon lambda', positive=True)
assert sp.simplify(sp.expand_log(eta_(qs*es) - (es*eta_(qs) + qs*eta_(es)), force=True)) == 0
print('ok   -x log x <= 1/(e ln 2) = 0.5307.. bit;  -(q eps) log(q eps) = eps(-q log q) + q(-eps log eps)')

NF = 9
EPS = [None] + [R(1, 2**(t - 1)) for t in range(1, NF + 1)]            # EPS[1] = 1
def Phi(qv):                                                           # q on {0..NF}  ->  x on {0..NF}
    return [1 - sum(EPS[t]*qv[t] for t in range(1, NF + 1))] + [EPS[t]*qv[t] for t in range(1, NF + 1)]
def vertex(t):
    return Phi([1 if u == t else 0 for u in range(NF + 1)])
def F0(xv):                                                            # the test q_0 = 1 - sum_{i>=1} x_i/eps_i
    return 1 - sum(xv[t]/EPS[t] for t in range(1, NF + 1))
assert vertex(0) == [1] + [0]*NF and vertex(1) == [0, 1] + [0]*(NF - 1)     # e_0 = delta_0, e_1 = delta_1: orthogonal
for trial in range(100):
    qa, qb = rnd_dist(NF + 1), rnd_dist(NF + 1)
    if trial % 4 == 0:                                                 # some coefficients zero
        qa = rnd_dist(4) + [0]*(NF - 3)
    xa, xb = Phi(qa), Phi(qb)
    assert sum(xa) == 1 and min(xa) >= 0 and sum(xa[t]/EPS[t] for t in range(1, NF + 1)) <= 1
    assert [xa[t]/EPS[t] for t in range(1, NF + 1)] == qa[1:] and F0(xa) == qa[0]       # q is determined by x
    lam_ = R(random.randint(1, 9), 10)
    assert Phi([lam_*u + (1 - lam_)*v for u, v in zip(qa, qb)]) == [lam_*u + (1 - lam_)*v for u, v in zip(xa, xb)]
    assert tv(xa, xb) <= sum(EPS[t]*abs(qa[t] - qb[t]) for t in range(1, NF + 1))
    T_ = tv(qa, qb)                                                    # dilution T realised inside the space
    cq = [max(v - u, 0)/T_ for u, v in zip(qa, qb)]
    dq = [max(u - v, 0)/T_ for u, v in zip(qa, qb)]
    assert sum(cq) == 1 and sum(dq) == 1
    assert all(u + T_*s_ == v + T_*t_ for u, v, s_, t_ in zip(xa, xb, Phi(cq), Phi(dq)))
    assert F0(xa) - F0(xb) <= T_ and tv(xa, xb) <= T_
print('ok   unreliable channels: q <-> x affine bijection, TV(x,x\') <= sum eps_i|q_i-q_i\'|, D(x,x\') = TV(q,q\') realised by (q\'-q)^+-/T')
worst = mp.inf
prev = mp.inf
for n in range(2, NF + 1):
    en, e0 = vertex(n), vertex(0)
    assert tv(en, e0) == EPS[n] and F0(e0) - F0(en) == 1               # close for the outcome, test q_0 separates
    Sn = H2(en); ms = H2([(u + v)/2 for u, v in zip(en, e0)]) - Sn/2
    assert Sn == I2(EPS[n]) and ms == I2(EPS[n]/2) - I2(EPS[n])/2
    assert 0 < ms < prev and Sn < 2*n*mp.mpf(EPS[n])                   # both tend to zero
    worst = min(worst, mp.mpf(EPS[n]) - ms); prev = ms
assert worst > 0
kk_, qc, qd, en_ = sp.symbols('k q_c q_d epsilon_n', positive=True)
sol = sp.solve(sp.Eq(en_*(1 + kk_*qc), kk_*en_*qd), kk_)               # outcome n in  e_n +_k c = e_0 +_k d
assert len(sol) == 1 and sp.simplify(sol[0] - 1/(qd - qc)) == 0          # q_d - q_c <= 1, so k >= 1
assert all(vertex(t)[0] > 0 and vertex(u)[0] > 0 for t in range(2, NF) for u in range(t + 1, NF + 1))   # e_i, e_j share outcome 0
assert all(vertex(1)[u]*vertex(t)[u] == 0 for t in range(NF + 1) if t != 1 for u in range(NF + 1))       # e_1 orthogonal to the others
assert all(vertex(0)[0]*vertex(t)[0] > 0 for t in range(2, NF + 1))                                    # e_0 shares outcome 0 too
print(f'ok   e_n -> e_0: TV = eps_n, S(e_n) = I(eps_n) < 2n eps_n, MS = I(eps_n/2) - I(eps_n)/2 < eps_n (margin {mp.nstr(worst, 3)}); '
      'D(e_n, e_0) = 1: outcome n forces k = 1/(q_d - q_c) >= 1')
# Scheffe: sum |q^n - q| = 2 sum (q - q^n)^+ for probability vectors
for trial in range(100):
    qa, qb = rnd_dist(NF + 1), rnd_dist(NF + 1)
    assert sum(abs(u - v) for u, v in zip(qa, qb)) == 2*sum(max(u - v, 0) for u, v in zip(qa, qb))
print('ok   Scheffe: sum |q_i - q_i^n| = 2 sum (q_i - q_i^n)^+, dominated by q')

# --- example: a missing tail.  p_i = 2^-i, E' = finite mixtures of m and the delta_i
nsym = sp.symbols('n', integer=True, positive=True)
isym = sp.symbols('i', integer=True, positive=True)
Pn = sp.summation(R(1, 2)**isym, (isym, 1, nsym))
assert sp.simplify(Pn - (1 - R(1, 2)**nsym)) == 0
tv_n = (sp.summation(R(1, 2)**isym*(1/Pn - 1), (isym, 1, nsym)) + (1 - Pn))/2
assert sp.simplify(tv_n - (1 - Pn)) == 0
for n in range(1, 40):
    Pn_ = 1 - R(1, 2**n)
    Sn_ = sum(R(1, 2**t)*t for t in range(1, n + 1))/Pn_ + sp.log(Pn_, 2)      # H(p^(n))
    assert sp.simplify(Sn_ - ((2 - R(n + 2, 2**n))/Pn_ + sp.log(Pn_, 2))) == 0
assert sp.limit((2 - (nsym + 2)/2**nsym)/(1 - 2**(-nsym)) + sp.log(1 - 2**(-nsym), 2), nsym, sp.oo) == 2
kk_, ac, ad, pj = sp.symbols('k alpha_c alpha_d p_j', positive=True)
sol = sp.solve(sp.Eq(kk_*ac*pj, pj + kk_*ad*pj), kk_)               # coordinate j beyond n and all finite supports
assert sol == [1/(ac - ad)]                                         # alpha_c - alpha_d <= 1, so k >= 1
p1 = sp.symbols('p_1', positive=True)
assert sp.simplify((pj/(1 - p1))/pj - 1/(1 - p1)) == 0              # tail coefficient of (m - p_1 delta_1)/(1-p_1)
print('ok   missing tail: TV(m_n, m) = 1 - P_n, S(m_n) -> H(p) = 2, but m_n +_k c = m +_k d forces k = 1/(alpha_c - alpha_d) >= 1; '
      'the tail submixture has alpha = 1/(1-p_1) > 1')

# lower semicontinuity fails in E': D'(m_n, delta_1) = TV = 1 - p_1/P_n -> 1 - p_1 = 1/2, but D'(m, delta_1) = 1
for n in range(2, 14):
    Pn_ = 1 - R(1, 2**n)
    mn_ = [R(1, 2**t)/Pn_ for t in range(1, n + 1)]
    d1_ = [1] + [0]*(n - 1)
    T_ = tv(mn_, d1_)
    assert T_ == 1 - half/Pn_ < half                       # increases to 1 - p_1 = 1/2
    cc_ = [max(u - v, 0)/T_ for u, v in zip(d1_, mn_)]      # (delta_1 - m_n)^+/T = delta_1
    dd_ = [max(v - u, 0)/T_ for u, v in zip(d1_, mn_)]      # finitely supported, in E'
    assert cc_ == d1_ and sum(dd_) == 1
    assert all(u + T_*s == v + T_*t for u, v, s, t in zip(mn_, d1_, cc_, dd_))
assert sp.limit(1 - half/(1 - 2**(-nsym)), nsym, sp.oo) == half
print("ok   missing tail: D'(m_n, delta_1) = 1 - p_1/P_n -> 1/2 < 1 = D'(m, delta_1): not lower semicontinuous")


# ------------------------------------------------------------------ section 6: what continuity means
# tests: D = max_F (F(a) - F(b)) over affine F with values in [0,1]; classically F = indicator of {a > b}
for trial in range(50):
    av_, bv_ = rnd_dist(6), rnd_dist(6)
    Fv = [1 if s1 > s2 else 0 for s1, s2 in zip(av_, bv_)]
    assert sum(f_*(s1 - s2) for f_, s1, s2 in zip(Fv, av_, bv_)) == tv(av_, bv_)
print('ok   tests: F = indicator of {a > b} has F(a) - F(b) = D(a,b) (classical case of the Hahn-Banach statement)')

# --- remark: ball of radius 1/2 in l^2 with the weak topology, S(x) = -sum x_i^2/i
aa = sp.Matrix(sp.symbols('a1:5')); bb = sp.Matrix(sp.symbols('b1:5'))
wq = [R(1, t) for t in range(1, 5)]
Sq = lambda v: -sum(wq[t]*v[t]**2 for t in range(4))
gapq = Sq(p*aa + (1 - p)*bb) - p*Sq(aa) - (1 - p)*Sq(bb)
assert sp.expand(gapq - p*(1 - p)*sum(wq[t]*(aa[t] - bb[t])**2 for t in range(4))) == 0
worst = mp.inf
for t in range(1, 2000):
    pv = mp.mpf(t)/2000
    assert I2(pv) >= 2*min(pv, 1 - pv)                             # concavity of I, equality at 1/2
    worst = min(worst, I2(pv) - pv*(1 - pv))
assert worst > 0 and all(2*min(R(t, 2000), 1 - R(t, 2000)) > R(t, 2000)*(1 - R(t, 2000)) for t in range(1, 2000))
for av_, bv_ in [([R(3, 10), 0, R(1, 5), 0], [0, R(2, 5), R(1, 5), 0]), ([R(1, 4), R(1, 4), 0, 0], [R(-1, 20), R(-3, 20), 0, 0])]:
    av_, bv_ = sp.Matrix(av_), sp.Matrix(bv_)
    assert av_.norm() <= half and bv_.norm() <= half
    nrm = (av_ - bv_).norm()
    assert nrm.is_rational
    dd_ = (av_ - bv_)/(2*nrm); cc_ = -dd_                       # both of norm 1/2
    assert sp.simplify(plus(nrm, av_, cc_) - plus(nrm, bv_, dd_)) == sp.zeros(4, 1)
    uu = (av_ - bv_)/nrm                                        # test F(x) = <u,x> + 1/2 in [0,1] on the ball
    assert (uu.T*av_)[0] - (uu.T*bv_)[0] == nrm
print(f'ok   l^2 ball: gap = p(1-p) sum (a_i-b_i)^2/i <= p(1-p) < 2 min(p,1-p) <= I(p) (margin of I - p(1-p): {mp.nstr(worst, 3)}); '
      'D(a,b) = ||a-b||, reached by the test <u,x> + 1/2')

# finite dimension: if the ball of radius r/2 around x0 lies in E, then a - b = k(d - c) with k = |a-b|/r
x0 = sp.Matrix(sp.symbols('z0:3')); rsym, tsym = sp.symbols('r t', positive=True)
uvec = sp.Matrix([R(2, 7), R(3, 7), R(6, 7)])                  # unit vector
assert uvec.norm() == 1
av3 = sp.Matrix(sp.symbols('s0:3')); bv3 = av3 - tsym*uvec      # |a - b| = t
dv3, cv3 = x0 + rsym/2*uvec, x0 - rsym/2*uvec
assert sp.simplify(plus(tsym/rsym, av3, cv3) - plus(tsym/rsym, bv3, dv3)) == sp.zeros(3, 1)
print('ok   finite dimension, usual topology: D(a,b) <= |a-b|/r if E contains a ball of radius r/2')

# ------------------------------------------------------------------ section 7: reducible spaces
# a = (1-lam) c + lam a', b = (1-lam) c + lam b', a' orthogonal b'
Sc, Sa1, Sb1, g1, g2, g3 = sp.symbols('S_c S_a1 S_b1 g1 g2 g3', real=True)
Ilam = eta_(lam) + eta_(1 - lam)
S_mid1 = 1 + Sa1/2 + Sb1/2                                   # orthogonal equal mixture of a', b'
S_mid = (1 - lam)*Sc + lam*S_mid1 + g1                       # concavity, gap g1 >= 0
S_a = Ilam + (1 - lam)*Sc + lam*Sa1 - g2                     # upper bound, gap g2 >= 0
S_b = Ilam + (1 - lam)*Sc + lam*Sb1 - g3
assert sp.simplify(S_mid - S_a/2 - S_b/2 - (lam - Ilam) - g1 - (g2 + g3)/2) == 0
ls = sp.symbols('l', positive=True)
fl = ls + ls*sp.log(ls, 2) + (1 - ls)*sp.log(1 - ls, 2)      # lam - I(lam)
assert sp.simplify(sp.expand_log(sp.diff(fl, ls) - (1 + sp.log(ls/(1 - ls), 2)), force=True)) == 0   # > 0 iff lam > 1/3
assert sp.solve(sp.Eq(ls/(1 - ls), half), ls) == [R(1, 3)]
lo_, hi_ = mp.mpf('0.7729'), mp.mpf('0.7730')              # sign change; unique zero since increasing
assert lo_ - I2(lo_) < 0 < hi_ - I2(hi_)
worst = mp.inf
for trial in range(300):
    a1 = rnd_dist(2) + [0, 0, 0, 0]
    b1 = [0, 0] + rnd_dist(2) + [0, 0]
    cv = rnd_dist(6)
    lv = R(random.randint(1, 99), 100)
    av_ = [(1 - lv)*s + lv*t for s, t in zip(cv, a1)]
    bv_ = [(1 - lv)*s + lv*t for s, t in zip(cv, b1)]
    assert tv(av_, bv_) == lv
    ms = H2([(s + t)/2 for s, t in zip(av_, bv_)]) - (H2(av_) + H2(bv_))/2
    worst = min(worst, ms - (mp.mpf(lv) - I2(lv)))
assert worst > 0
print(f'ok   reducible: MS = lam - I(lam) + gaps; lam - I(lam) increasing for lam > 1/3, zero between 0.7729 and 0.7730 (values {mp.nstr(lo_ - I2(lo_), 3)}, {mp.nstr(hi_ - I2(hi_), 3)}); '
      f'classical margin {mp.nstr(worst, 3)}')

print('all checks passed')
