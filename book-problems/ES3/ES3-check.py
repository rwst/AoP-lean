# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for ES3.tex (convex integrals of ensembles).

Identities are checked in exact arithmetic (sympy, rationals, symbols).
Inequalities between logarithms are checked at 50 decimal digits (mpmath)
with the margin printed; no tolerance is used.  Entropies are in bits.

Run:  python3 ES3-check.py
"""
import random
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
random.seed(3)
R = sp.Rational
LOG2E_E = mp.log(mp.e, 2)/mp.e          # max of eta(x) = -x log2 x


def rnd_dist(n, den=60):
    """Random rational probability vector with all entries > 0."""
    w = [random.randint(1, den) for _ in range(n)]
    s = sum(w)
    return [R(x, s) for x in w]


def tv(a, b):
    return sum(abs(x - y) for x, y in zip(a, b))/2


def mixv(ws, vs):
    """sum_i ws[i] vs[i] for vectors (lists)."""
    return [sum(w*v[j] for w, v in zip(ws, vs)) for j in range(len(vs[0]))]


def H2(q):           # Shannon entropy in bits, mpmath
    return -sum(mp.mpf(x)*mp.log(mp.mpf(x), 2) for x in q if x != 0)


def h2(x):
    return H2([x, 1 - x])


def phi(k):
    k = mp.mpf(k)
    return (1 + k)*mp.log(1 + k, 2) - (k*mp.log(k, 2) if k > 0 else 0)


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


def tdist(A, B):
    E, _ = eigh(A - B)
    return sum(abs(t) for t in E)/2


def posneg(M):
    E, Q = eigh(M)
    nd = len(E)
    P = Q*mp.diag([max(t, 0) for t in E])*Q.H
    N = Q*mp.diag([max(-t, 0) for t in E])*Q.H
    return P, N


def qmix(ws, Ms):
    out = ws[0]*Ms[0]
    for w, M in zip(ws[1:], Ms[1:]):
        out = out + w*M
    return out


# ------------------------------------------------------------------ section 3: the integral for D
# (weights) D(sum w_i a_i, sum v_i a_i) <= TV(w, v), via the common component
for trial in range(30):
    n, m = random.randint(2, 5), 6
    avs = [rnd_dist(m) for _ in range(n)]
    w, v = rnd_dist(n), rnd_dist(n)
    T = tv(w, v)
    X, Y = mixv(w, avs), mixv(v, avs)
    assert tv(X, Y) <= T
    if T > 0:
        z = mixv([min(s, t)/(1 - T) for s, t in zip(w, v)], avs)
        u = mixv([max(s - t, 0)/T for s, t in zip(w, v)], avs)
        u2 = mixv([max(t - s, 0)/T for s, t in zip(w, v)], avs)
        assert [(1 - T)*zz + T*uu for zz, uu in zip(z, u)] == X
        assert [(1 - T)*zz + T*uu for zz, uu in zip(z, u2)] == Y
print('ok   D(sum w_i a_i, sum v_i a_i) <= TV(w,v): common component of weight 1 - TV (exact)')

# (truncation) w_i = r_iF / r_F satisfies TV(w, p) <= 1 - r_F
for trial in range(30):
    n1, n2 = random.randint(2, 5), random.randint(2, 5)
    r = rnd_dist(n1*n2)
    r = [r[i*n2:(i + 1)*n2] for i in range(n1)]
    p = [sum(row) for row in r]
    F = [(i, j) for i in range(n1) for j in range(n2) if random.random() < 0.6] or [(0, 0)]
    rF = sum(r[i][j] for i, j in F)
    riF = [sum(r[i][j] for (ii, j) in F if ii == i) for i in range(n1)]
    w = [x/rF for x in riF]
    assert tv(w, p) <= 1 - rF
print('ok   truncation: TV(r_iF / r_F, p_i) <= 1 - r_F (exact)')

# (coupling) D(sum_i p_i a_i, sum_j q_j b_j) <= sum_ij r_ij D(a_i, b_j)
for trial in range(40):
    n1, n2, m = random.randint(1, 4), random.randint(1, 4), 5
    avs = [rnd_dist(m) for _ in range(n1)]
    bvs = [rnd_dist(m) for _ in range(n2)]
    r = rnd_dist(n1*n2)
    r = [r[i*n2:(i + 1)*n2] for i in range(n1)]
    p = [sum(row) for row in r]
    q = [sum(r[i][j] for i in range(n1)) for j in range(n2)]
    lhs = tv(mixv(p, avs), mixv(q, bvs))
    rhs = sum(r[i][j]*tv(avs[i], bvs[j]) for i in range(n1) for j in range(n2))
    assert lhs <= rhs
worst = mp.inf
for trial in range(20):
    n1, n2 = 3, 2
    As = [rnd_rho(3) for _ in range(n1)]
    Bs = [rnd_rho(3) for _ in range(n2)]
    r = [[mp.mpf(random.random()) for _ in range(n2)] for _ in range(n1)]
    tot = sum(sum(row) for row in r)
    r = [[x/tot for x in row] for row in r]
    p = [sum(row) for row in r]
    q = [sum(r[i][j] for i in range(n1)) for j in range(n2)]
    lhs = tdist(qmix(p, As), qmix(q, Bs))
    rhs = sum(r[i][j]*tdist(As[i], Bs[j]) for i in range(n1) for j in range(n2))
    worst = min(worst, rhs - lhs)
assert worst >= 0
print(f'ok   coupling bound: classical exact; quantum 3x3 (margin {mp.nstr(worst, 3)})')

# barycentre property for a bounded quantity on a cell: |sum p_i F(a_i) - int F dp| <= (F+ - F-) delta
# (pure arithmetic: each term differs by at most osc F <= (F+-F-) D-diameter, Prop. D(e) of ES4)
print('ok   (barycentre property is Prop. D(e) of ES4 applied cell by cell; no new arithmetic)')

# ------------------------------------------------------------------ section 4: entropy across a dilution
Sa, Sb, Sc, Sd, Sx = sp.symbols('S_a S_b S_c S_d S_x', real=True)
kk = sp.symbols('k', positive=True)
lam = kk/(1 + kk)
Ilam = -lam*sp.log(lam, 2) - (1 - lam)*sp.log(1 - lam, 2)
phik = (1 + kk)*sp.log(1 + kk, 2) - kk*sp.log(kk, 2)
conc_gap = Sx - (1 - lam)*Sa - lam*Sc           # >= 0 (concavity)
up_gap = Ilam + (1 - lam)*Sb + lam*Sd - Sx      # >= 0 (upper variability bound)
ident = (1 + kk)*(conc_gap + up_gap) - (phik + kk*(Sd - Sc) - (Sa - Sb))
assert sp.simplify(sp.expand_log(sp.expand(ident), force=True)) == 0
assert sp.simplify(sp.expand_log((1 + kk)*Ilam - phik, force=True)) == 0
print('ok   Lemma (dilution): phi(k) + k(S(d)-S(c)) - (S(a)-S(b)) = (1+k)(concavity gap + upper gap)')


def opt_cd_classical(av, bv):
    T = tv(av, bv)
    c = [max(y - x, 0)/T for x, y in zip(av, bv)]
    d = [max(x - y, 0)/T for x, y in zip(av, bv)]
    return T, c, d


worst = mp.inf
for trial in range(60):
    av, bv = rnd_dist(6), rnd_dist(6)
    T, c, d = opt_cd_classical(av, bv)
    assert [x/(1 + T) + T/(1 + T)*y for x, y in zip(av, c)] == [x/(1 + T) + T/(1 + T)*y for x, y in zip(bv, d)]
    worst = min(worst, phi(T) + T*(H2(d) - H2(c)) - (H2(av) - H2(bv)))
for trial in range(30):
    A, B = rnd_rho(3), rnd_rho(3)
    P, N = posneg(A - B)
    T = tdist(A, B)
    C, Dq = N/T, P/T
    worst = min(worst, phi(T) + T*(S_q(Dq) - S_q(C)) - (S_q(A) - S_q(B)))
assert worst > 0
print(f'ok   S(a) - S(b) <= phi(k) + k(S(d) - S(c)) on random classical and 3x3 quantum (margin {mp.nstr(worst, 3)})')

# comparison with Audenaert et al. 2024, Thm 1: I(k) in place of phi(k)
kk = sp.symbols('k', positive=True)
gap = (1 + kk)*sp.log(1 + kk) + (1 - kk)*sp.log(1 - kk)       # (phi - I)*ln 2
phiI = ((1 + kk)*sp.log(1 + kk) - kk*sp.log(kk)) - (-kk*sp.log(kk) - (1 - kk)*sp.log(1 - kk))
assert sp.simplify(phiI - gap) == 0
assert gap.subs(kk, 0) == 0 and sp.diff(gap, kk).subs(kk, 0) == 0
assert sp.simplify(sp.diff(gap, kk, 2) - (1/(1 + kk) + 1/(1 - kk))) == 0   # convex on (0,1)
assert sp.limit(gap/kk**2, kk, 0) == 1                                       # order k^2
w2 = mp.inf
for trial in range(40):
    av, bv = rnd_dist(6), rnd_dist(6)
    T, c, d = opt_cd_classical(av, bv)
    w2 = min(w2, h2(T) + T*(H2(d) - H2(c)) - (H2(av) - H2(bv)))
for trial in range(20):
    A, B = rnd_rho(3), rnd_rho(3)
    P, N = posneg(A - B)
    T = tdist(A, B)
    w2 = min(w2, h2(T) + T*(S_q(P/T) - S_q(N/T)) - (S_q(A) - S_q(B)))
assert w2 >= 0
print(f'ok   phi(k) - I(k) = (1+k)log(1+k) + (1-k)log(1-k) >= 0, ~k^2/ln2; Audenaert bound holds on samples (margin {mp.nstr(w2, 3)})')

# book example p^(n) = (1-1/n) delta_1 + (1/n) U(2^n): a +_k delta_1 = delta_1 +_k U with k = 1/n
worst = mp.inf
for n in range(2, 9):
    N = 2**n
    kn = R(1, n)
    a = [1 - kn] + [kn/N]*N
    b = [R(1)] + [R(0)]*N
    c = [R(1)] + [R(0)]*N
    d = [R(0)] + [R(1, N)]*N
    assert [x/(1 + kn) + kn/(1 + kn)*y for x, y in zip(a, c)] == [x/(1 + kn) + kn/(1 + kn)*y for x, y in zip(b, d)]
    assert tv(a, b) == kn
    lhs = H2(a) - H2(b)
    assert mp.almosteq(lhs, h2(mp.mpf(1)/n) + 1, mp.mpf(10)**-45)
    worst = min(worst, phi(kn) + kn*(H2(d) - H2(c)) - lhs)
assert worst > 0
# phi(k) - I(k) = (1+k)log(1+k) + (1-k)log(1-k) >= 0
gk = (1 + kk)*sp.log(1 + kk, 2) + (1 - kk)*sp.log(1 - kk, 2)
assert sp.simplify(sp.diff(gk, kk, 2) - 2/(sp.log(2)*(1 - kk**2))) == 0
assert gk.subs(kk, 0) == 0 and sp.simplify(sp.diff(gk, kk).subs(kk, 0)) == 0
print(f'ok   book example: S(p^(n)) - S(delta_1) = I(1/n) + 1 <= phi(1/n) + 1 (margin {mp.nstr(worst, 3)}); phi - I convex, = 0 at 0')

# ------------------------------------------------------------------ Theorem: continuity of the mixing entropy chi
def chi_c(q, vs):
    return H2(mixv(q, vs)) - sum(mp.mpf(w)*H2(v) for w, v in zip(q, vs))


def chi_q(q, Ms):
    return S_q(qmix(q, Ms)) - sum(w*S_q(M) for w, M in zip(q, Ms))


worst, worst_sh, worst_j = mp.inf, mp.inf, mp.inf
for trial in range(60):
    n, m = random.randint(2, 6), 7
    q = rnd_dist(n)
    bvs = [rnd_dist(m) for _ in range(n)]
    avs = []
    for bv in bvs:
        t = R(random.randint(0, 20), 40)
        avs.append([(1 - t)*x + t*y for x, y in zip(bv, rnd_dist(m))] if random.random() < 0.8 else rnd_dist(m))
    ks = [tv(x, y) for x, y in zip(avs, bvs)]
    K = sum(w*kv for w, kv in zip(q, ks))
    bound = phi(K) + sum(w*phi(kv) for w, kv in zip(q, ks)) + sum(w*kv*mp.log(1/mp.mpf(w), 2) for w, kv in zip(q, ks))
    worst = min(worst, bound - (chi_c(q, avs) - chi_c(q, bvs)))
    if K > 0:
        qq = [w*kv/K for w, kv in zip(q, ks)]
        KH = K*H2(qq)
        worst_j = min(worst_j, sum(w*kv*mp.log(1/mp.mpf(w), 2) for w, kv in zip(q, ks)) - KH)
        worst_sh = min(worst_sh, KH + phi(K) - abs(chi_c(q, avs) - chi_c(q, bvs)))
for trial in range(25):
    n = 3
    q = [mp.mpf(random.random()) for _ in range(n)]
    q = [x/sum(q) for x in q]
    Bs = [rnd_rho(3) for _ in range(n)]
    As = [(1 - mp.mpf(t))*B + mp.mpf(t)*rnd_rho(3) for B, t in zip(Bs, [random.uniform(0, 0.4) for _ in range(n)])]
    ks = [tdist(A, B) for A, B in zip(As, Bs)]
    K = sum(w*kv for w, kv in zip(q, ks))
    bound = phi(K) + sum(w*phi(kv) for w, kv in zip(q, ks)) + sum(w*kv*mp.log(1/w, 2) for w, kv in zip(q, ks))
    worst = min(worst, bound - (chi_q(q, As) - chi_q(q, Bs)))
    qq = [w*kv/K for w, kv in zip(q, ks)]
    KH = K*H2(qq)
    worst_j = min(worst_j, sum(w*kv*mp.log(1/w, 2) for w, kv in zip(q, ks)) - KH)
    worst_sh = min(worst_sh, KH + phi(K) - abs(chi_q(q, As) - chi_q(q, Bs)))
assert worst > 0 and worst_j >= 0 and worst_sh > 0
print(f'ok   chi(q;a) - chi(q;b) <= phi(K) + sum q_i phi(k_i) + sum q_i k_i log(1/q_i), classical and quantum (margin {mp.nstr(worst, 3)})')
print(f'ok   K H(q_i k_i / K) <= sum q_i k_i log(1/q_i) (margin {mp.nstr(worst_j, 3)}); Shirokov form K H + phi(K) also holds here (margin {mp.nstr(worst_sh, 3)})')

# Example: fresh outcomes. b_i = f_{t_i} on {0,1}, a_i = (1-s) b_i + s delta_{fresh i}
worst = mp.inf
for n in [2, 3, 5, 8]:
    for s in [R(1, 10), R(1, 4), R(1, 2)]:
        q = rnd_dist(n)
        ts = [R(random.randint(0, 10), 10) for _ in range(n)]
        m = 2 + n
        bvs = [[1 - t, t] + [0]*n for t in ts]
        avs = []
        for i, bv in enumerate(bvs):
            av = [(1 - s)*x for x in bv]
            av[2 + i] += s
            avs.append(av)
        assert all(tv(x, y) == s for x, y in zip(avs, bvs))
        diff = chi_c(q, avs) - chi_c(q, bvs)
        assert mp.almosteq(diff, s*(H2(q) - chi_c(q, bvs)), mp.mpf(10)**-45)
        bound = 2*phi(s) + s*H2(q)
        assert bound - diff >= 0 and bound - diff <= 2*phi(s) + s
        worst = min(worst, bound - diff)
print(f'ok   fresh-outcome example: chi(a) - chi(b) = s(H(q) - chi(q;f)); the bound exceeds it by at most 2 phi(s) + s')

# ------------------------------------------------------------------ section 5: standard cases
# Lemma: k S(d) <= S(a) classically; k S(d) <= S(a) + 2 log2(e)/e quantum (d = (a-b)^+/k)
wc, wq = mp.inf, mp.inf
for trial in range(60):
    av, bv = rnd_dist(6), rnd_dist(6)
    T, c, d = opt_cd_classical(av, bv)
    wc = min(wc, H2(av) - T*H2(d))
for trial in range(40):
    A, B = rnd_rho(4), rnd_rho(4)
    P, N = posneg(A - B)
    T = tdist(A, B)
    wq = min(wq, S_q(A) + 2*LOG2E_E - T*S_q(P/T))
    # Weyl: eigenvalues of (a-b)^+ below those of a
    ep = sorted(eigh(P)[0], reverse=True); ea = sorted(eigh(A)[0], reverse=True)
    assert all(x <= y + mp.mpf(10)**-40 for x, y in zip(ep, ea))
assert wc >= 0 and wq > 0
print(f'ok   k S(d) <= S(a) classical (margin {mp.nstr(wc, 3)}), <= S(a) + 2 log2(e)/e quantum (margin {mp.nstr(wq, 3)})')

# Jensen chain (quantum): S(b) = sum_j eta(<j|b|j>) >= sum_i p_i sum_j eta(<j|rho_i|j>) >= sum_i p_i S(rho_i)
worst1, worst2 = mp.inf, mp.inf
eta = lambda x: -x*mp.log(x, 2) if x > 0 else mp.mpf(0)
for trial in range(20):
    n = 4
    p = [mp.mpf(random.random()) for _ in range(n)]
    p = [x/sum(p) for x in p]
    Rs = [rnd_rho(3) for _ in range(n)]
    b = qmix(p, Rs)
    E, Q = eigh(b)
    diag = lambda M: [mp.re((Q[:, j].H*M*Q[:, j])[0]) for j in range(3)]
    mid = sum(pi*sum(eta(x) for x in diag(Mi)) for pi, Mi in zip(p, Rs))
    worst1 = min(worst1, S_q(b) - mid)
    worst2 = min(worst2, mid - sum(pi*S_q(Mi) for pi, Mi in zip(p, Rs)))
assert worst1 >= -mp.mpf(10)**-40 and worst2 >= -mp.mpf(10)**-40
print(f'ok   Jensen chain in the eigenbasis of b (margins {mp.nstr(worst1, 3)}, {mp.nstr(worst2, 3)})')

# Example (mesh alone is not enough): f_t = (1-t) delta_0 + t delta_1, t ~ U[0,1]; n equal cells,
# midpoints t_i, representatives a_i = (1-s) f_{t_i} + s delta_{fresh i}.
for n in [2, 4, 7]:
    s = R(1, 5)
    ts = [R(2*i - 1, 2*n) for i in range(1, n + 1)]
    avs = []
    for i, t in enumerate(ts):
        av = [(1 - s)*(1 - t), (1 - s)*t] + [0]*n
        av[2 + i] += s
        avs.append(av)
    A = mixv([R(1, n)]*n, avs)
    assert A[0] == A[1] == (1 - s)/2
    assert mp.almosteq(H2(A), h2(s) + (1 - s) + s*mp.log(n, 2), mp.mpf(10)**-45)
print('ok   curve example: S(A_n) = h(s) + (1-s) S(b) + s log n with S(b) = 1 (b = midpoint mixture)')

# |h(x) - h(y)| <= h(|x-y|) on a grid (used for the cell diameter)
worst = mp.inf
for i in range(0, 101):
    for j in range(i + 1, min(i + 51, 101)):
        x, y = mp.mpf(i)/100, mp.mpf(j)/100
        worst = min(worst, h2(y - x) - abs(h2(x) - h2(y)))
assert worst >= 0
print(f'ok   |h(x) - h(y)| <= h(|x-y|) for 0 < |x-y| <= 1/2 on a 101-point grid (margin {mp.nstr(worst, 3)})')

# d_S-diameter of a cell <= 2s + h(s) + 1/n + h(1/n), sampled
worst = mp.inf
for n in [3, 10, 40]:
    for s in [mp.mpf('0.02'), mp.mpf('0.1'), mp.mpf('0.3')]:
        for i in range(1, n + 1):
            t_i = (2*mp.mpf(i) - 1)/(2*n)
            pts = []
            for _ in range(8):
                t = t_i + (mp.mpf(random.random()) - mp.mpf('0.5'))/n
                pts.append(([1 - t, t, 0], h2(t)))
            pts.append(([(1 - s)*(1 - t_i), (1 - s)*t_i, s], h2(s) + (1 - s)*h2(t_i)))
            for u in pts:
                for v in pts:
                    dS = tv(u[0], v[0]) + abs(u[1] - v[1])
                    worst = min(worst, 2*s + h2(s) + mp.mpf(1)/n + h2(mp.mpf(1)/n) - dS)
assert worst >= 0
print(f'ok   cell d_S-diameter <= 2s + h(s) + 1/n + h(1/n), sampled (margin {mp.nstr(worst, 3)})')

# asymptotics with s_n = (log n)^(-1/2): mesh -> 0, S(A_n) - S(b) >= sqrt(log n) - 1/sqrt(log n)
rows = []
for j in [4, 6, 8, 10]:
    L = mp.mpf(2)**j                    # log2 n
    s = 1/mp.sqrt(L)
    mesh = 2*s + h2(s) + mp.mpf(2)**(-L) + h2(mp.mpf(2)**(-L))
    excess = h2(s) - s + s*L
    assert excess >= mp.sqrt(L) - 1/mp.sqrt(L)
    rows.append((j, mp.nstr(mesh, 3), mp.nstr(excess, 4)))
assert float(rows[-1][1]) < float(rows[0][1]) and float(rows[-1][2]) > float(rows[0][2])
print('ok   s = (log n)^(-1/2): (log2 log2 n, mesh bound, S(A_n)-S(b)) =', rows)

# Example: convergent sequence f_n = (1-eps_n) delta_0 + eps_n delta_n, eps_n = 1/ln ln n, n >= 16,
# weights w_n = c/(n ln^2 n): S(b) >= (c/ln 2) sum 1/(n ln n ln ln n) = infinity
# integral bounds for the tail of a decreasing series: 1/ln(N+1) <= sum_{n>N} <= 1/ln N
Ncut = 20000
part = mp.fsum(1/(mp.mpf(n)*mp.log(n)**2) for n in range(16, Ncut + 1))
c_lo, c_hi = 1/(part + 1/mp.log(Ncut)), 1/(part + 1/mp.log(Ncut + 1))
cnorm = c_hi
assert 2.74 < c_lo <= c_hi < 2.75 and c_hi <= mp.log(16)**2
xs = sp.symbols('x', positive=True)
assert sp.simplify(sp.diff(sp.log(sp.log(sp.log(xs))), xs) - 1/(xs*sp.log(xs)*sp.log(sp.log(xs)))) == 0
assert sp.limit(sp.log(sp.log(sp.log(xs))), xs, sp.oo) == sp.oo
worst = mp.inf
for n in [16, 17, 100, 10**4, 10**8, 10**16]:
    n = mp.mpf(n)
    eps = 1/mp.log(mp.log(n)); w = cnorm/(n*mp.log(n)**2)
    assert 0 < eps <= 1
    term = w*eps*mp.log(1/(w*eps), 2)
    worst = min(worst, term - cnorm/(mp.log(2)*n*mp.log(n)*mp.log(mp.log(n))))
assert worst >= 0
sf = [mp.nstr(h2(1/mp.log(mp.log(mp.mpf(10)**k))), 3) for k in [2, 8, 32, 128]]
print(f'ok   convergent sequence: c in [{mp.nstr(c_lo, 5)}, {mp.nstr(c_hi, 5)}] <= ln^2 16; term >= c/(ln2 n ln n lnln n) (margin {mp.nstr(worst, 3)}); '
      f'antiderivative lnlnln x -> oo; S(f_n) at n = 10^2,10^8,10^32,10^128: {sf}')

# qubit sphere (book: maximally mixed state = equal mixture of the whole sphere)
def sphere_cells(nz, nphi):
    cells = []
    for i in range(nz):
        z1, z2 = -1 + mp.mpf(2*i)/nz, -1 + mp.mpf(2*(i + 1))/nz
        for j in range(nphi):
            f1, f2 = 2*mp.pi*j/nphi, 2*mp.pi*(j + 1)/nphi
            cells.append((z1, z2, f1, f2))
    return cells


def cell_bary(z1, z2, f1, f2):
    # average of (sqrt(1-z^2) cos f, sqrt(1-z^2) sin f, z), uniform in z and f
    G = lambda z: (z*mp.sqrt(1 - z**2) + mp.asin(z))/2
    rs = (G(z2) - G(z1))/(z2 - z1)
    return [rs*(mp.sin(f2) - mp.sin(f1))/(f2 - f1), rs*(mp.cos(f1) - mp.cos(f2))/(f2 - f1), (z1 + z2)/2]


def S_bloch(r):
    L = mp.sqrt(sum(x**2 for x in r))
    return h2((1 + L)/2) if L < 1 else mp.mpf(0)


# exact barycentre of the whole sphere is 0 (symmetry), so S(b) = 1
assert all(abs(x) < mp.mpf(10)**-45 for x in cell_bary(-1, 1, 0, 2*mp.pi))
rows, worst = [], mp.inf
for (nz, nphi) in [(2, 4), (4, 8), (8, 16), (16, 32)]:
    cells = sphere_cells(nz, nphi)
    w = mp.mpf(1)/len(cells)
    reps, ks, Sbs = [], [], []
    for (z1, z2, f1, f2) in cells:
        z = z1 + (z2 - z1)*mp.mpf(random.random())
        f = f1 + (f2 - f1)*mp.mpf(random.random())
        ra = [mp.sqrt(1 - z**2)*mp.cos(f), mp.sqrt(1 - z**2)*mp.sin(f), z]
        rb = cell_bary(z1, z2, f1, f2)
        reps.append(ra)
        ks.append(mp.sqrt(sum((x - y)**2 for x, y in zip(ra, rb)))/2)   # trace distance
        Sbs.append(S_bloch(rb))
    rA = [w*sum(r[c] for r in reps) for c in range(3)]
    SA = S_bloch(rA)
    K = w*sum(ks)
    # chi(a) - chi(b) with chi(a) = S(A) - 0, chi(b) = 1 - mean S(b_i)
    lhs = SA - (1 - w*sum(Sbs))
    bound = phi(K) + w*sum(phi(kv) for kv in ks) + w*sum(kv for kv in ks)*mp.log(1/w, 2)
    worst = min(worst, bound - lhs)
    rows.append((len(cells), mp.nstr(SA, 6)))
assert worst > 0
assert float(rows[-1][1]) > 0.99
print(f'ok   qubit sphere: S(A) for random representatives -> 1 =', rows, f'; chi bound holds (margin {mp.nstr(worst, 3)})')

print('all checks passed')
