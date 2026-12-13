# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for ES4.tex (completeness of ensemble spaces).

Identities are checked in exact arithmetic (sympy, rationals, symbols).
Inequalities between logarithms are checked at 50 decimal digits (mpmath)
with the margin printed; no tolerance is used.  Entropies are in bits.

Run:  python3 ES4-check.py
"""
import random
import itertools
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
random.seed(4)
R = sp.Rational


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


def h2(x):
    return I2(x)


# ------------------------------------------------------------------ section 3: the mixing distance
k, l, p, q = sp.symbols('k l p q', positive=True)
dim = 3
a, c, d, e, f, x, y, z = [sp.Matrix(sp.symbols(f'{s}0:{dim}')) for s in 'acdefxyz']

def mix(w, u, v):    # w u + (1-w) v
    return w*u + (1 - w)*v

def plus(kk, u, v):  # u +_k v = 1/(1+k) u + k/(1+k) v
    return u/(1 + kk) + kk/(1 + kk)*v

# (D-tri) a +_k c = b +_k d and b +_l e = x +_l f  imply  a +_(k+l) g = x +_(k+l) h
b = a + k*(c - d)                       # solves a +_k c = b +_k d
assert sp.simplify(plus(k, a, c) - plus(k, b, d)) == sp.zeros(dim, 1)
xx = b + l*(e - f)                      # solves b +_l e = x +_l f
g = (k*c + l*e)/(k + l)
h = (k*d + l*f)/(k + l)
assert sp.simplify(plus(k + l, a, g) - plus(k + l, xx, h)) == sp.zeros(dim, 1)
print('ok   triangle inequality: a +_(k+l) (kc+le)/(k+l) = x +_(k+l) (kd+lf)/(k+l)')

# (D-sym, D<=1): (a +_1 b) = (b +_1 a)
assert plus(sp.Integer(1), a, c) == plus(sp.Integer(1), c, a)
print('ok   D(a,b) <= 1 with k = 1, c = b, d = a')

# (D-common) a = p e + (1-p) c, b = p e + (1-p) d, c +_k x = d +_k y  =>  a +_((1-p)k) x = b +_((1-p)k) y
dd = c + k*(x - y)                      # solves c +_k x = d +_k y
aa = mix(p, e, c)
bb = mix(p, e, dd)
assert sp.simplify(plus((1 - p)*k, aa, x) - plus((1 - p)*k, bb, y)) == sp.zeros(dim, 1)
print('ok   common component: D(pe+(1-p)c, pe+(1-p)d) <= (1-p) D(c,d)')

# (D-line) p > q: z = (q a + (1-p) b)/(1-(p-q));  pa+(1-p)b and qa+(1-q)b share z with weight 1-(p-q)
bvec = d
zz = (q*a + (1 - p)*bvec)/(1 - (p - q))
assert sp.simplify(mix(1 - (p - q), zz, a) - mix(p, a, bvec)) == sp.zeros(dim, 1)
assert sp.simplify(mix(1 - (p - q), zz, bvec) - mix(q, a, bvec)) == sp.zeros(dim, 1)
print('ok   collinear: D(pa+(1-p)b, qa+(1-q)b) <= |p-q| D(a,b)')

# (D-quant) a +_k c = b +_k d  =>  F(a) - F(b) = k (F(d) - F(c)) for affine F
Fv = sp.Matrix(sp.symbols('F0:3')).T
assert sp.simplify((Fv*(a - b))[0] - k*(Fv*(d - c))[0]) == 0
print('ok   statistical quantities: F(a)-F(b) = k(F(d)-F(c))')

# ------------------------------------------------------------------ section 4: entropy bounds D
lam = sp.symbols('lambda', positive=True)
bL = a + lam/(1 - lam)*(c - d)          # (1-lam) a + lam c = (1-lam) b + lam d
xL = (1 - lam)*a + lam*c
assert sp.simplify((1 - lam)*bL + lam*d - xL) == sp.zeros(dim, 1)
assert sp.simplify((1 - lam)*(a + bL)/2 + lam*(c + d)/2 - xL) == sp.zeros(dim, 1)
print('ok   x = (1-lam)(a+b)/2 + lam (c+d)/2')
Sa, Sb, Sc, Sd, Sx, Sm, Sn, Il = sp.symbols('S_a S_b S_c S_d S_x S_m S_n I_lam')
MSab = Sm - (Sa + Sb)/2
MScd = Sn - (Sc + Sd)/2
conc = Sx - (1 - lam)*Sm - lam*Sn                       # >= 0
up1 = Il + (1 - lam)*Sa + lam*Sc - Sx                    # >= 0
up2 = Il + (1 - lam)*Sb + lam*Sd - Sx                    # >= 0
assert sp.expand(Il - (1 - lam)*MSab - lam*MScd - (conc + (up1 + up2)/2)) == 0
print('ok   I(lam) - (1-lam) MS(a,b) - lam MS(c,d) = concavity gap + upper-bound gaps')

kk = sp.symbols('k', positive=True)
Ish = lambda w: -w*sp.log(w, 2) - (1 - w)*sp.log(1 - w, 2)
phi = (1 + kk)*Ish(kk/(1 + kk))
phi_closed = (1 + kk)*sp.log(1 + kk, 2) - kk*sp.log(kk, 2)
assert sp.simplify(sp.expand_log(phi - phi_closed, force=True)) == 0
assert sp.simplify(sp.diff(phi_closed, kk) - sp.log((1 + kk)/kk, 2)) == 0
assert sp.simplify(phi_closed.subs(kk, 1) - 2) == 0
assert sp.limit(phi_closed, kk, 0, '+') == 0
kstar = mp.findroot(lambda t: (1 + t)*mp.log(1 + t, 2) - t*mp.log(t, 2) - 1, 0.2)
print(f'ok   phi(k) = (1+k)log(1+k) - k log k, phi\' = log((1+k)/k), phi(1) = 2, phi(0+) = 0, phi = 1 at k = {mp.nstr(kstar, 6)}')

# comparison with the book's collinear bound MS(a, pa+(1-p)c) <= I((1+p)/2)/(1+p)
for pp in [R(i, 20) for i in range(1, 20)]:
    book = I2(mp.mpf((1 + pp)/2))/(1 + pp)
    ours = (2 - pp)*mp.log(2 - pp, 2) - (1 - pp)*mp.log(1 - pp, 2)
    assert book < ours
print('ok   book collinear bound I((1+p)/2)/(1+p) < phi(1-p) for p in (0,1): book sharper there')

# the real line and rays: D = 0
av, bv, cv, kv = sp.symbols('a b c k', real=True)
dv = cv + (av - bv)/kv
assert sp.simplify(plus(kv, av, cv) - plus(kv, bv, dv)) == 0
print('ok   R: a +_k c = b +_k (c + (a-b)/k) for every k > 0, so D = 0')

# ------------------------------------------------------------------ section 5: norm on differences
r, s = sp.symbols('r s', positive=True)
# k(d-c) + l(f-e) = (k+l) ( (kd+lf)/(k+l) - (kc+le)/(k+l) )
assert sp.simplify(k*(d - c) + l*(f - e) - (k + l)*((k*d + l*f)/(k + l) - (k*c + l*e)/(k + l))) == sp.zeros(dim, 1)
print('ok   subadditivity of ||.||: k(d-c) + l(f-e) = (k+l)(h - g)')
# book example: a^(n) = x1 + (1/n) sum (x_{2i} - x_{2i-1}); ||a^(n) - x1|| = (1/2)||.||_1 = 1
for n in range(1, 8):
    vec = [0]*(2*n)
    for i in range(n):
        vec[2*i + 1] += R(1, n); vec[2*i] -= R(1, n)
    assert sum(abs(t) for t in vec)/2 == 1 and max(abs(t) for t in vec) == R(1, n)
print('ok   book l1/l_inf example: ||a^(n)-x1|| = 1 while l_inf distance = 1/n')

# ------------------------------------------------------------------ section 6: infinite mixtures
for trial in range(30):
    n = 8
    e_list = [rnd_dist(5) for _ in range(n)]
    pw = rnd_dist(n)
    P = [sum(pw[:j + 1]) for j in range(n)]
    m = [[sum(pw[i]*e_list[i][t] for i in range(j + 1))/P[j] for t in range(5)] for j in range(n)]
    for j, jj in itertools.combinations(range(n), 2):
        F = P[j]/P[jj]
        tail = [(P[jj]*m[jj][t] - P[j]*m[j][t])/(P[jj] - P[j]) for t in range(5)]
        assert all(F*m[j][t] + (1 - F)*tail[t] == m[jj][t] for t in range(5))
        assert min(tail) >= 0 and sum(tail) == 1
        assert tv(m[j], m[jj]) <= 1 - F
print('ok   partial mixtures: m_n\' = (P_n/P_n\') m_n + (1-P_n/P_n\') t,  D(m_n, m_n\') <= 1 - P_n/P_n\'')

# grouping property of I
q1, q2, q3, q4 = sp.symbols('q1:5', positive=True)
def Hs(*qs):
    return -sum(t*sp.log(t, 2) for t in qs)
qq = [q1, q2, q3, 1 - q1 - q2 - q3]
lhs = Hs(q1, 1 - q1) + (1 - q1)*Hs(*[t/(1 - q1) for t in qq[1:]])
assert sp.simplify(sp.expand_log(lhs - Hs(*qq), force=True)) == 0
print('ok   grouping: I(q1) + (1-q1) H(q_rest/(1-q1)) = H(q)')

# orthogonal (disjoint support) mixtures: S(sum q_i e_i) = H(q) + sum q_i S(e_i), exactly
def Sexact(v):
    return -sum(t*sp.log(t, 2) for t in v if t != 0)
for trial in range(10):
    blocks = [rnd_dist(random.randint(1, 3), 9) for _ in range(3)]
    qv = rnd_dist(3, 9)
    full = sum(([qv[i]*t for t in blocks[i]] for i in range(3)), [])
    rhs = Sexact(qv) + sum(qv[i]*Sexact(blocks[i]) for i in range(3))
    assert sp.simplify(sp.expand_log(Sexact(full) - rhs, force=True)) == 0
print('ok   orthogonal mixture: S(sum q_i e_i) = H(q) + sum q_i S(e_i)')

# finite-mixture bounds sum q S(e) <= S(sum q e) <= H(q) + sum q S(e), random overlapping cases
worst_lo, worst_hi = mp.inf, mp.inf
for trial in range(200):
    nn = random.randint(2, 5)
    es = [rnd_dist(6, 9) for _ in range(nn)]
    qv = rnd_dist(nn, 9)
    mm = [sum(qv[i]*es[i][t] for i in range(nn)) for t in range(6)]
    avg = sum(qv[i]*H2(es[i]) for i in range(nn))
    worst_lo = min(worst_lo, H2(mm) - avg)
    worst_hi = min(worst_hi, H2(qv) + avg - H2(mm))
assert worst_lo > 0 and worst_hi > 0
print(f'ok   finite mixtures: margins {mp.nstr(worst_lo, 3)}, {mp.nstr(worst_hi, 3)} (> 0)')

# infinite entropy: p_i = c/(i ln^2 i); integral tests
X = sp.symbols('X', positive=True)
assert sp.simplify(sp.diff(-1/sp.log(X), X) - 1/(X*sp.log(X)**2)) == 0
assert sp.simplify(sp.diff(sp.log(sp.log(X)), X) - 1/(X*sp.log(X))) == 0
print('ok   sum 1/(i ln^2 i) < oo (antiderivative -1/ln x), sum 1/(i ln i) = oo (ln ln x)')

# book particle example p_i = 6/(pi^2 i^2): finite entropy, infinite mean
i = sp.symbols('i', integer=True, positive=True)
assert sp.summation(6/(sp.pi**2*i**2), (i, 1, sp.oo)) == 1
assert sp.summation(6/(sp.pi**2*i**2)*i, (i, 1, sp.oo)) == sp.oo
Hp = mp.nsum(lambda t: -6/(mp.pi**2*t**2)*mp.log(6/(mp.pi**2*t**2), 2), [1, mp.inf])
print(f'ok   p_i = 6/(pi^2 i^2): sum = 1, mean = oo, H(p) = {mp.nstr(Hp, 6)} bits (finite)')

# 2^k particles with probability 2^-k: partial mixtures have S <= 2 bits and mean >= n
assert sp.summation(i*R(1, 2)**i, (i, 1, sp.oo)) == 2            # H = sum_k k 2^-k bits
for n in range(1, 60):
    q = [R(1, 2**k) for k in range(1, n + 1)]
    P = sum(q)
    assert sum(x/P*2**k for k, x in enumerate(q, 1)) == n/P and n/P >= n
    assert P < 1 and sum(k*x for k, x in enumerate(q, 1)) <= 2*P    # S(m_n) = sum_k k q_k/P + log P
    assert abs(H2([x/P for x in q]) - (mp.mpf(sum(k*x for k, x in enumerate(q, 1))/P) + mp.log(P, 2))) < mp.mpf(10)**-45
print('ok   2^k particles with probability 2^-k: S(m_n) <= 2 bits, mean n/P_n >= n')

# ------------------------------------------------------------------ section 7: standard cases
# classical: D = TV, with c = (a-b)^-/k, d = (a-b)^+/k at k = TV; no k < TV works (mass)
for trial in range(50):
    av_ = rnd_dist(6); bv_ = rnd_dist(6)
    T = tv(av_, bv_)
    cc = [max(bt - at, 0)/T for at, bt in zip(av_, bv_)]
    dd_ = [max(at - bt, 0)/T for at, bt in zip(av_, bv_)]
    assert sum(cc) == 1 and sum(dd_) == 1
    lhs = [at/(1 + T) + T/(1 + T)*ct for at, ct in zip(av_, cc)]
    rhs = [bt/(1 + T) + T/(1 + T)*dt for bt, dt in zip(bv_, dd_)]
    assert lhs == rhs
    assert all(max(bt - at, 0) <= bt for at, bt in zip(av_, bv_))   # (a-b)^- <= b: finite entropy
print('ok   classical: D(a,b) = TV(a,b), attained by c = (b-a)^+/T, d = (a-b)^+/T')

# quantum: D = trace distance, 2x2 exact
def rnd_rho2():
    while True:
        x_, y_, z_ = [R(random.randint(-9, 9), 10) for _ in range(3)]
        if x_**2 + y_**2 + z_**2 < 1:
            return sp.Matrix([[1 + z_, x_ - sp.I*y_], [x_ + sp.I*y_, 1 - z_]])/2
for trial in range(6):
    rho, sig = rnd_rho2(), rnd_rho2()
    Dm = rho - sig
    P_, Dg = Dm.diagonalize(normalize=True)
    pos = P_*sp.diag(*[sp.Max(Dg[j, j], 0) for j in range(2)])*P_.H
    neg = P_*sp.diag(*[sp.Max(-Dg[j, j], 0) for j in range(2)])*P_.H
    T = sp.simplify(pos.trace())
    assert sp.simplify(T - sp.simplify(neg.trace())) == 0
    assert sp.simplify(pos - neg - Dm) == sp.zeros(2, 2)
    cq, dq = neg/T, pos/T
    assert sp.simplify(rho/(1 + T) + T/(1 + T)*cq - sig/(1 + T) - T/(1 + T)*dq) == sp.zeros(2, 2)
print('ok   quantum (2x2, exact): D = trace distance, c = (rho-sigma)^-/T, d = (rho-sigma)^+/T')

def rnd_rho(nd):
    A = mp.matrix(nd, nd)
    for u in range(nd):
        for v in range(nd):
            A[u, v] = mp.mpc(random.gauss(0, 1), random.gauss(0, 1))
    M = A*A.H
    return M/sum(M[j, j] for j in range(nd))

def eigh(M):
    E, Q = mp.eigh(M)
    return [mp.re(t) for t in E], Q

def S_q(M):
    E, _ = eigh(M)
    return -sum(t*mp.log(t, 2) for t in E if t > 0)

worst = mp.inf
for trial in range(40):
    nd = 4
    rho, sig = rnd_rho(nd), rnd_rho(nd)
    E, Q = eigh(rho - sig)
    negv = sorted([max(-t, 0) for t in E], reverse=True)
    sv, _ = eigh(sig)
    sv = sorted(sv, reverse=True)
    worst = min(worst, min(sv[j] - negv[j] for j in range(nd)))
assert worst >= 0
print(f'ok   Weyl: eigenvalues of (rho-sigma)^- <= those of sigma (margin {mp.nstr(worst, 3)})')

# Briet-Harremoes: 1 - h((1+D)/2) <= MS <= D; and 1 - h((1+D)/2) >= D^2/(2 ln 2)
Dsym = sp.symbols('D', positive=True)
psi = 1 - Ish((1 + Dsym)/2)
assert sp.simplify(sp.diff(psi, Dsym, 2) - 1/(sp.log(2)*(1 - Dsym**2))) == 0
assert sp.simplify(psi.subs(Dsym, 0)) == 0 and sp.simplify(sp.diff(psi, Dsym).subs(Dsym, 0)) == 0
# classical proof: with a, b = m(1 +- u) the integrand of MS is m psi(u), psi(u) = 1 - I((1+u)/2)
ms_, us_ = sp.symbols('m u', positive=True)
v_ = sp.symbols('v', positive=True)                           # v = 1 - u > 0
eta2 = lambda t: -t*sp.log(t)/sp.log(2)
diff_ = (eta2(ms_) - (eta2(ms_*(2 - v_)) + eta2(ms_*v_))/2
         - ms_*(1 - eta2((2 - v_)/2) - eta2(v_/2)))
diff_ = diff_.subs(sp.log(ms_*(2 - v_)), sp.log(ms_) + sp.log(2 - v_))
diff_ = diff_.subs(sp.log((2 - v_)/2), sp.log(2 - v_) - sp.log(2)).subs(sp.log(1 - v_/2), sp.log(2 - v_) - sp.log(2))
assert sp.simplify(sp.expand(sp.expand_log(diff_))) == 0
for trial in range(40):
    av_, bv_ = rnd_dist(5), rnd_dist(5)
    ml = [(s1 + s2)/2 for s1, s2 in zip(av_, bv_)]
    ul = [abs(s1 - s2)/(s1 + s2) for s1, s2 in zip(av_, bv_)]
    assert sum(ml) == 1 and sum(m1*u1 for m1, u1 in zip(ml, ul)) == tv(av_, bv_)
    assert all(1 - h2((1 + u1)/2) <= mp.mpf(u1) for u1 in ul if 0 < u1 < 1)
for Dq in [R(1, 7), R(1, 2), R(9, 10)]:                       # the two cases of equality
    MSof = lambda a1, b1: H2([(s1 + s2)/2 for s1, s2 in zip(a1, b1)]) - (H2(a1) + H2(b1))/2
    a1, b1 = [(1 + Dq)/2, (1 - Dq)/2], [(1 - Dq)/2, (1 + Dq)/2]
    assert tv(a1, b1) == Dq and abs(MSof(a1, b1) - (1 - h2((1 + Dq)/2))) < mp.mpf(10)**-45
    a1, b1 = [Dq, 0, 1 - Dq], [0, Dq, 1 - Dq]
    assert tv(a1, b1) == Dq and abs(MSof(a1, b1) - mp.mpf(Dq.p)/Dq.q) < mp.mpf(10)**-45
print('ok   classical proof: integrand of MS = m psi(u), mean of u = D, psi(u) <= u; equality on two and on three outcomes')
lo_m, hi_m = mp.inf, mp.inf
for trial in range(100):
    av_, bv_ = rnd_dist(5), rnd_dist(5)
    Dv = mp.mpf(tv(av_, bv_))
    MS = H2([(s1 + s2)/2 for s1, s2 in zip(av_, bv_)]) - (H2(av_) + H2(bv_))/2
    lo_m = min(lo_m, MS - (1 - h2((1 + Dv)/2))); hi_m = min(hi_m, Dv - MS)
for trial in range(30):
    rho, sig = rnd_rho(3), rnd_rho(3)
    E, _ = eigh(rho - sig)
    Dv = sum(abs(t) for t in E)/2
    MS = S_q((rho + sig)/2) - (S_q(rho) + S_q(sig))/2
    lo_m = min(lo_m, MS - (1 - h2((1 + Dv)/2))); hi_m = min(hi_m, Dv - MS)
assert lo_m > 0 and hi_m > 0
print(f'ok   1 - h((1+D)/2) <= MS <= D classical and quantum (margins {mp.nstr(lo_m, 3)}, {mp.nstr(hi_m, 3)}); psi\'\' = 1/(ln2 (1-D^2))')

# direct proof of the quantum case: rho_p = p rho + (1-p) sigma, G(p) = -tr (rho-sigma) log rho_p
def log_q(M):
    E, Q = eigh(M)
    return Q*mp.diag([mp.log(t, 2) for t in E])*Q.H

def tr(M):
    return mp.re(sum(M[j, j] for j in range(M.rows)))

rs, ss = sp.MatrixSymbol('rho', 2, 2), sp.MatrixSymbol('sigma', 2, 2)
ps, qs = sp.symbols('p q', positive=True)
seg = lambda w: w*rs.as_explicit() + (1 - w)*ss.as_explicit()
assert sp.simplify(qs/ps*seg(ps) - seg(qs) - (qs - ps)/ps*ss.as_explicit()) == sp.zeros(2, 2)
assert sp.simplify((1 - ps)/(1 - qs)*seg(qs) - seg(ps) - (qs - ps)/(1 - qs)*rs.as_explicit()) == sp.zeros(2, 2)
m_up, m_seg, m_cs, m_G, m_test, m_cl, m_two = [mp.inf]*7
for trial in range(60):
    rho, sig = rnd_rho(3), rnd_rho(3)
    E, Q = eigh(rho - sig)
    Dv = sum(abs(t) for t in E)/2
    p1, p2 = sorted([mp.mpf(random.uniform(0.02, 0.98)) for _ in range(2)])
    rp, rq = p1*rho + (1 - p1)*sig, p2*rho + (1 - p2)*sig
    dL = log_q(rq) - log_q(rp)
    dG = tr((rho - sig)*dL)                                   # G(p) - G(q)
    m_up = min(m_up, Dv*(mp.log(p2/p1, 2) + mp.log((1 - p1)/(1 - p2), 2)) - dG)
    gp = S_q(rp) - p1*S_q(rho) - (1 - p1)*S_q(sig)
    m_seg = min(m_seg, Dv*I2(p1) - gp)
    _, Qr = eigh(rnd_rho(3))                                  # a random projector of rank 1
    Pi = Qr[:, 0]*Qr[:, 0].H
    x1, x0 = tr(Pi*rho), tr(Pi*sig)
    dl = x1 - x0
    xm = (tr(Pi*rp) + tr(Pi*rq))/2
    X = Pi - xm*mp.eye(3)
    assert abs(tr(X*X*(rq + rp))/2 - xm*(1 - xm)) < mp.mpf(10)**-40
    Y = rnd_rho(3) - rnd_rho(3)                               # a random self-adjoint operator
    m_cs = min(m_cs, mp.log(2)/2*tr(Y*Y*(rq + rp))*tr((rq - rp)*dL) - tr(Y*(rq - rp))**2)
    m_G = min(m_G, dG - (p2 - p1)*dl**2/(mp.log(2)*xm*(1 - xm)))
    MS = S_q((rho + sig)/2) - (S_q(rho) + S_q(sig))/2
    m_test = min(m_test, MS - (I2((x0 + x1)/2) - (I2(x0) + I2(x1))/2))
    av_, bv_ = rnd_dist(5), rnd_dist(5)                       # the bound D I(p), classical case
    gc = H2([p1*s1 + (1 - p1)*s2 for s1, s2 in zip(av_, bv_)]) - p1*H2(av_) - (1 - p1)*H2(bv_)
    m_cl = min(m_cl, mp.mpf(tv(av_, bv_))*I2(p1) - gc)
    y0, y1 = [mp.mpf(random.uniform(0.01, 0.99)) for _ in range(2)]
    m_two = min(m_two, I2((y0 + y1)/2) - (I2(y0) + I2(y1))/2 - (1 - I2((1 + abs(y1 - y0))/2)))
assert min(m_up, m_seg, m_cs, m_G, m_test, m_cl, m_two) > 0
print('ok   quantum, segment: rho_q <= (q/p) rho_p, rho_p <= ((1-p)/(1-q)) rho_q exact; '
      f'G(p)-G(q) <= D (I\'(p)-I\'(q)) (margin {mp.nstr(m_up, 3)}); gap_p <= D I(p) (margins {mp.nstr(m_seg, 3)}, classical {mp.nstr(m_cl, 3)})')
print(f'ok   quantum, test: Cauchy-Schwarz (margin {mp.nstr(m_cs, 3)}), G(p)-G(q) >= (q-p) delta^2/(ln2 x(1-x)) (margin {mp.nstr(m_G, 3)}), '
      f'MS >= MS of the answers (margin {mp.nstr(m_test, 3)}), two outcomes (margin {mp.nstr(m_two, 3)})')
t_ = sp.symbols('t', positive=True)                           # 2 (t-1)/(t+1) <= ln t for t >= 1
assert sp.simplify(sp.diff(sp.log(t_) - 2*(t_ - 1)/(t_ + 1), t_) - (t_ - 1)**2/(t_*(t_ + 1)**2)) == 0
print('ok   logarithmic mean <= arithmetic mean')

# the mixing gap MS_p(a,b) = S(pa+(1-p)b) - pS(a) - (1-p)S(b) in D and p, from the entropy inequalities:
# (dil)  |MS_p((1-l)a+lc, b) - (1-l)MS_p(a,b) - l MS_p(c,b)| <= I(l)
# (D)    a +_k c = a' +_k d, l = k/(1+k)  =>  |MS_p(a,b) - MS_p(a',b)| <= 2(l + I(l))
# (p)    |S(pa+(1-p)b) - S(qa+(1-q)b)| <= |p-q| |S(a)-S(b)| + I(|p-q|)
def gap(pv, A, B, S_):
    return S_(pv*A + (1 - pv)*B) - pv*S_(A) - (1 - pv)*S_(B)
def mixv(w, u, v):
    return [w*x + (1 - w)*y for x, y in zip(u, v)]
def gapc(pv, u, v):
    return H2(mixv(pv, u, v)) - pv*H2(u) - (1 - pv)*H2(v)
m_dil = m_D = m_p = mp.inf
for trial in range(40):
    A, B, C = rnd_rho(3), rnd_rho(3), rnd_rho(3)
    p1, p2, l = [mp.mpf(random.uniform(0.01, 0.99)) for _ in range(3)]
    l = l**3                                                  # small dilutions are the critical ones
    d_ = gap(p1, (1 - l)*A + l*C, B, S_q) - (1 - l)*gap(p1, A, B, S_q) - l*gap(p1, C, B, S_q)
    m_dil = min(m_dil, I2(l) - abs(d_))
    A2 = (1 - l)*A + l*C
    Ea, Qa = eigh(A - A2)
    k = sum(abs(t) for t in Ea)/2                             # k = D(a,a'), attained
    ll = k/(1 + k)
    m_D = min(m_D, 2*(ll + I2(ll)) - abs(gap(p1, A, B, S_q) - gap(p1, A2, B, S_q)))
    m_p = min(m_p, abs(p1 - p2)*abs(S_q(A) - S_q(B)) + I2(abs(p1 - p2))
              - abs(S_q(p1*A + (1 - p1)*B) - S_q(p2*A + (1 - p2)*B)))
    u, v, w = [[mp.mpf(x.p)/x.q for x in rnd_dist(5)] for _ in range(3)]
    u2 = mixv(1 - l, u, w)
    m_dil = min(m_dil, I2(l) - abs(gapc(p1, u2, v) - (1 - l)*gapc(p1, u, v) - l*gapc(p1, w, v)))
    ll = tv(u, u2)/(1 + tv(u, u2))
    m_D = min(m_D, 2*(ll + I2(ll)) - abs(gapc(p1, u, v) - gapc(p1, u2, v)))
    m_p = min(m_p, abs(p1 - p2)*abs(H2(u) - H2(v)) + I2(abs(p1 - p2)) - abs(H2(mixv(p1, u, v)) - H2(mixv(p2, u, v))))
assert min(m_dil, m_D, m_p) > 0
print(f'ok   continuity of the mixing gap, quantum and classical: dilution (margin {mp.nstr(m_dil, 3)}), '
      f'in D (margin {mp.nstr(m_D, 3)}), in p (margin {mp.nstr(m_p, 3)})')

# finer topology for a qubit: g(rho) = |rho_01|^2/(1 - rho_00), in Bloch coordinates |x_perp|^2/(2(1 - x.z))
X, Y, Z, th, ep = sp.symbols('x y z theta epsilon', real=True)
def g_q(r00, r01):
    return sp.Integer(0) if r00 == 1 else r01*sp.conjugate(r01)/(1 - r00)
rho_b = sp.Matrix([[1 + Z, X - sp.I*Y], [X + sp.I*Y, 1 - Z]])/2
assert sp.simplify(g_q(rho_b[0, 0], rho_b[0, 1]) - (X**2 + Y**2)/(2*(1 - Z))) == 0
vec = sp.Matrix([sp.cos(th), sp.sin(th)])
pure = vec*vec.T
assert sp.simplify(g_q(pure[0, 0], pure[0, 1]) - sp.cos(th)**2) == 0
mixd = (1 - ep)*sp.Matrix([[1, 0], [0, 0]]) + ep*rho_b
assert sp.simplify(g_q(mixd[0, 0], mixd[0, 1]) - ep*g_q(rho_b[0, 0], rho_b[0, 1])) == 0
assert sp.simplify((1 - mixd[0, 0]) - ep*(1 - rho_b[0, 0])) == 0
def rnd_bloch():     # rational Bloch vector in the closed ball; pure (stereographic) half of the time
    s_, t_ = R(random.randint(-40, 40), 10), R(random.randint(-40, 40), 10)
    q_ = 1 + s_**2 + t_**2
    r_ = sp.Integer(1) if random.random() < 0.5 else R(random.randint(0, 99), 100)
    return [r_*2*s_/q_, r_*2*t_/q_, r_*(1 - 2/q_)]
def g_b(v):
    return sp.Integer(0) if v[2] == 1 else (v[0]**2 + v[1]**2)/(2*(1 - v[2]))
for trial in range(400):
    u_, v_ = rnd_bloch(), rnd_bloch()
    pv = R(random.randint(0, 20), 20)
    if trial % 10 == 0:
        u_ = [sp.Integer(0), sp.Integer(0), sp.Integer(1)]
    w_ = [pv*s1 + (1 - pv)*s2 for s1, s2 in zip(u_, v_)]
    assert 0 <= g_b(u_) <= 1 and 0 <= g_b(v_) <= 1
    assert g_b(w_) <= pv*g_b(u_) + (1 - pv)*g_b(v_)
print('ok   finer qubit topology: g = |x_perp|^2/(2(1-x.z)), 0 <= g <= 1, convex; cos^2 on rotated pure states, eps g(sigma) on admixtures')

# book entropy-discontinuity example p^(n) -> delta_1
nn_ = sp.symbols('n', integer=True, positive=True)
for n in range(2, 7):
    pn = [1 - R(1, n)] + [R(1, n*2**n)]*(2**n)
    assert sum(pn) == 1 and tv(pn, [1] + [0]*(2**n)) == R(1, n)
    Sn = Sexact(pn)
    assert sp.simplify(sp.expand_log(Sn - (Sexact([R(1, n), 1 - R(1, n)]) + 1), force=True)) == 0
    pn1 = [1 - R(1, n + 1)] + [R(1, (n + 1)*2**(n + 1))]*(2**(n + 1))
    frac = min(pn1[t]/pn[t] for t in range(len(pn)))
    assert frac == R(n, 2*(n + 1))
print('ok   book example: D(p^(n), delta_1) = 1/n, S = I(1/n) + 1, fraction of p^(n) in p^(n+1) = n/(2(n+1)) < 1/2')

# bounded energy: S = S_K + R_K; head: |tr rho^m - tr sigma^m| <= 2 m D; tail:
# lam (log 1/lam - K) <= (beta E lam + 2^-K e^(-1-beta E)) log e, and averaged
# R_K(rho) <= (beta <H> + 2^-K/e Z(beta)) log e for H that does not commute with rho
loge = 1/mp.log(2)
m_pow, m_scal, m_tail = mp.inf, mp.inf, mp.inf
for trial in range(60):
    nd = random.randint(2, 4)
    A, B = rnd_rho(nd), rnd_rho(nd)
    Dq = sum(abs(x) for x in eigh(A - B)[0])/2
    for m in range(1, 7):
        m_pow = min(m_pow, 2*m*Dq - abs(tr(A**m) - tr(B**m)) if m > 1 else mp.inf)
    En = [mp.mpf(random.randint(0, 30))/10 for _ in range(nd)]     # H = diag(En)
    lam = [x for x in eigh(A)[0]]
    U_ = sum(mp.re(A[k, k])*En[k] for k in range(nd))
    for K in range(0, 5):
        be = mp.mpf(random.randint(1, 30))/10
        Z = sum(mp.exp(-be*x) for x in En)
        head = sum(x*min(mp.log(1/x, 2), K) for x in lam)
        tail = sum(x*max(mp.log(1/x, 2) - K, 0) for x in lam)
        assert abs(head + tail - S_q(A)) < mp.mpf(10)**-40
        m_tail = min(m_tail, (be*U_ + mp.mpf(2)**-K/mp.e*Z)*loge - tail)
for trial in range(2000):
    x, K = mp.mpf(random.random()), mp.mpf(random.randint(0, 8))
    x = x**random.randint(1, 12)
    be = mp.mpf(random.random())*3
    m_scal = min(m_scal, (be*x + mp.mpf(2)**-K*mp.exp(-1 - be))*loge - x*(mp.log(1/x, 2) - K))
assert m_pow > 0 and m_tail > 0 and m_scal > 0
# equality of the scalar inequality at lam = b, symbolically
bE, Ks = sp.symbols('b_E K', nonnegative=True)
bb = 2**(-Ks)*sp.exp(-1 - bE)
assert sp.simplify(sp.expand_log(bb*(-sp.log(bb)/sp.log(2) - Ks) - (bE*bb + bb)/sp.log(2), force=True)) == 0
# 2^j states of energy j eps: p^(n) has mean energy eps for every n
eps = sp.symbols('epsilon', positive=True)
for n in range(1, 8):
    assert sum(R(1, n*2**n)*n*eps for _ in range(2**n)) == eps
print(f'ok   bounded energy: power traces (margin {mp.nstr(m_pow, 3)}), scalar tail bound (margin {mp.nstr(m_scal, 3)}, equality at lam = b), '
      f'R_K <= (beta <H> + 2^-K Z/e) log e (margin {mp.nstr(m_tail, 3)}); p^(n) on 2^n states of energy n eps has mean energy eps')

# the conditions for bounded energy
Es, E0s, bs = sp.symbols('E E_0 beta', positive=True)
# fraction E_0/E of the uniform distribution on e^(beta E/2) states has entropy beta E_0/2 log e
assert sp.simplify(E0s/Es*sp.log(sp.exp(bs*Es/2))/sp.log(2) - bs*E0s/2/sp.log(2)) == 0
# 2^j states of energy j eps: terms 2^j e^(-beta j eps) = q^j with q = 2 e^(-beta eps) < 1 iff beta eps > ln 2
xs = sp.symbols('x', real=True)
assert sp.solveset(2*sp.exp(-xs) < 1, xs, sp.S.Reals) == sp.Interval.open(sp.log(2), sp.oo)
# the component on a volume 2^-n V takes one bit: exact entropy of the mixture with a disjoint component
ns, Vs, Ss = sp.symbols('n V S', positive=True)
Smix = (1 - 1/ns)*Ss + (-(1/ns)*sp.log(1/ns) - (1 - 1/ns)*sp.log(1 - 1/ns))/sp.log(2) + (sp.log(Vs)/sp.log(2) - ns)/ns
assert sp.simplify(sp.limit(Smix, ns, sp.oo) - (Ss - 1)) == 0
# numerically: the component lies inside the support of rho = uniform on volume 1
for n in (10, 100, 1000):
    f_, v_ = mp.mpf(1)/n, mp.mpf(2)**-n
    h_, g_ = (1 - f_) + f_/v_, 1 - f_
    S_ = -v_*h_*mp.log(h_, 2) - (1 - v_)*g_*mp.log(g_, 2)
    assert abs(S_ + 1) < 3*mp.log(n, 2)/n
# beta <H> + Z/e - S/log e as a series of non-negative terms
m_free = mp.inf
for trial in range(300):
    nd = random.randint(2, 8)
    pk, En = [mp.mpf(x) for x in rnd_dist(nd)], [mp.mpf(random.randint(0, 50))/10 for _ in range(nd)]
    be = mp.mpf(random.randint(1, 30))/10
    terms = [be*e*x + mp.exp(-1 - be*e) - (x*mp.log(1/x) if x > 0 else 0) for e, x in zip(En, pk)]
    m_free = min(m_free, min(terms))
    S_bits = sum(x*mp.log(1/x, 2) for x in pk if x > 0)
    assert abs(sum(terms) - (be*sum(e*x for e, x in zip(En, pk)) + sum(mp.exp(-be*e) for e in En)/mp.e
                             - S_bits/loge)) < mp.mpf(10)**-30
assert m_free >= 0
print(f'ok   conditions for bounded energy: dilution by E_0/E keeps beta E_0/2 log e; 2^j levels need beta eps > ln 2; '
      f'a component on volume 2^-n V takes one bit; free-energy series non-negative (margin {mp.nstr(m_free, 3)})')

# weighted entropy S_w = -sum w_i p_i log p_i: axioms hold, MS(delta_i, delta_j) = (w_i + w_j)/2, D = 1
wi, wj = sp.symbols('w_i w_j', positive=True)
half = R(1, 2)
MSw = -(wi*half*sp.log(half, 2) + wj*half*sp.log(half, 2))
assert sp.simplify(MSw - (wi + wj)/2) == 0
W = [mp.mpf(1), mp.mpf(1)] + [mp.mpf(1)/t for t in range(3, 9)]
def Sw(v):
    return -sum(W[t]*mp.mpf(v[t])*mp.log(v[t], 2) for t in range(len(v)) if v[t] != 0)
conc_m, up_m = mp.inf, mp.inf
for trial in range(300):
    av_, bv_ = rnd_dist(8), rnd_dist(8)
    pv = mp.mpf(random.random())
    m_ = [pv*mp.mpf(s1) + (1 - pv)*mp.mpf(s2) for s1, s2 in zip(av_, bv_)]
    g_ = Sw(m_) - pv*Sw(av_) - (1 - pv)*Sw(bv_)
    conc_m = min(conc_m, g_); up_m = min(up_m, I2(pv) - g_)
assert conc_m > 0 and up_m > 0
# saturation exactly for disjoint supports inside {w = 1}: delta_1, delta_2
assert sp.simplify(-(half*sp.log(half, 2))*2 - 1) == 0
print(f'ok   weighted entropy: strictly concave, below I(p) (margins {mp.nstr(conc_m, 3)}, {mp.nstr(up_m, 3)}); MS_w(delta_i,delta_j) = (w_i+w_j)/2, D = 1')

# continuous example: e_i = 1/2 U(A) + 1/2 U(1/A), disjoint supports
Asym = sp.symbols('A', positive=True)
S_e = -(half*sp.log(half/Asym, 2) + half*sp.log(half*Asym, 2))
abs_e = half*sp.log(2*Asym, 2) + half*sp.log(Asym/2, 2)
assert sp.simplify(sp.expand_log(S_e - 1, force=True)) == 0
assert sp.simplify(sp.expand_log(abs_e - sp.log(Asym, 2), force=True)) == 0
# with A_i = 2^(2^i), p_i = 2^-i: p_i log A_i = 1 for all i; spike contribution of m -> 1/2
for ii in range(1, 8):
    pi_, Ai = R(1, 2**ii), sp.Integer(2)**(2**ii)
    assert pi_*sp.log(Ai, 2) == 1
    spike = pi_*half*sp.log(pi_*Ai/2, 2)
    broad = pi_*half*sp.log(pi_/(2*Ai), 2)
    assert sp.simplify(spike - half*(1 - R(ii + 1, 2**ii))) == 0
    assert sp.simplify(broad + half*(1 + R(ii + 1, 2**ii))) == 0
print('ok   continuous example: S(e_i) = 1, int e_i|log e_i| = log A_i, narrow and broad parts of m contribute +-(1 -+ (i+1)/2^i)/2 to int m log m')

print('all checks passed')
