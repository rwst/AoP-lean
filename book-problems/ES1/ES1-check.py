# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for ES1.tex (affine and linear extensions of ensemble spaces).

Identities are checked in exact arithmetic (sympy, rationals, symbols).
Inequalities between logarithms and eigenvalue statements are checked at
50 decimal digits (mpmath) with the margin printed, without tolerance.
Numerical instances of identities already proved symbolically are compared
to 1e-45 at 50 digits.
Entropies are in bits.  The classical model of an ensemble space is the set
of probability vectors; weighted ensembles r.b are the vectors r*b.

Run:  python3 ES1-check.py
"""
import random
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
random.seed(1)
R = sp.Rational
LOG2 = mp.log(2)


def ok(name):
    print("ok   ", name)


def rnd_dist(n, den=40, zeros=False):
    w = [random.randint(0 if zeros else 1, den) for _ in range(n)]
    if sum(w) == 0:
        w[0] = 1
    s = sum(w)
    return [R(x, s) for x in w]


def lin(*pairs):
    """sum of c*v for (c, v) pairs, vectors as lists."""
    n = len(pairs[0][1])
    return [sum(c*v[j] for c, v in pairs) for j in range(n)]


def mix(p, a, b):
    return lin((p, a), (1 - p, b))


def eta(t):
    t = mp.mpf(t)
    return mp.mpf(0) if t == 0 else -t*mp.log(t)/LOG2


def H(q):
    return sum(eta(x) for x in q)


# ---------------------------------------------------------------- notation
t = sp.symbols('t', positive=True)
eta_s = -t*sp.log(t)/sp.log(2)
d1 = sp.diff(eta_s, t)
assert sp.simplify(d1 - (-sp.log(t) - 1)/sp.log(2)) == 0
assert sp.simplify(d1.subs(t, sp.exp(-1))) == 0          # stationary at 1/e
assert sp.simplify(sp.diff(eta_s, t, 2) + 1/(t*sp.log(2))) == 0  # concave
for x in [R(1, 1000), R(1, 10), R(1, 3)]:
    assert d1.subs(t, x).evalf(50) > 0                    # increasing below 1/e
ok("eta concave, increasing on [0,1/e]")

# ---------------------------------------------------------------- Theorem V
n = 4
for _ in range(200):
    b, c, d, e = (rnd_dist(n) for _ in range(4))
    r, s = R(random.randint(1, 9), random.randint(1, 9)), R(random.randint(1, 9), random.randint(1, 9))
    cone_eq = lin((r, b), (s, e)) == lin((s, d), (r, c))
    book_eq = lin((r/(r+s), b), (s/(r+s), e)) == lin((s/(r+s), d), (r/(r+s), c))
    vec_eq = lin((r, b), (-r, c)) == lin((s, d), (-s, e))
    assert cone_eq == book_eq == vec_eq
    # force an equivalent pair: choose d, solve for e when possible
    # s(d-e) = r(b-c) with e = d - r/s (b-c); keep if e is a distribution
    e2 = lin((1, d), (-r/s, b), (r/s, c))
    if all(x >= 0 for x in e2):
        assert lin((r/(r+s), b), (s/(r+s), e2)) == lin((s/(r+s), d), (r/(r+s), c))
    # addition: book formula == vector sum
    lhs = lin((r, b), (-r, c), (s, d), (-s, e))
    bp = lin((r/(r+s), b), (s/(r+s), d))
    cp = lin((r/(r+s), c), (s/(r+s), e))
    assert lhs == lin((r+s, bp), (-(r+s), cp))
    # inverse and negative scalar: r(b-c) + r(c-b) = 0
    assert lin((r, b), (-r, c), (r, c), (-r, b)) == [0]*n
# a forced equivalent example
b, c, d = [R(1, 2), R(1, 4), R(1, 4), 0], [R(1, 4), R(1, 4), R(1, 4), R(1, 4)], [R(1, 4), R(1, 4), R(1, 4), R(1, 4)]
r, s = R(1, 2), R(1)
e = lin((1, d), (-r/s, b), (r/s, c))
assert all(x >= 0 for x in e)
assert lin((r/(r+s), b), (s/(r+s), e)) == lin((s/(r+s), d), (r/(r+s), c))
ok("book relation <=> pooled equality <=> vector equality; book addition; inverse")

# ---------------------------------------------------------------- normal form
for _ in range(100):
    k = 5
    es = [rnd_dist(n) for _ in range(k)]
    rs = [R(random.randint(-5, 9), random.randint(1, 5)) for _ in range(k - 1)]
    rs.append(1 - sum(rs))
    pos = [(ri, ei) for ri, ei in zip(rs, es) if ri > 0]
    neg = [(-ri, ei) for ri, ei in zip(rs, es) if ri < 0]
    s_ = sum(x for x, _ in neg)
    bb = lin(*[(ri/(1+s_), ei) for ri, ei in pos])
    combo = lin(*[(ri, ei) for ri, ei in zip(rs, es)])
    if neg:
        cc = lin(*[(ri/s_, ei) for ri, ei in neg])
        assert combo == lin((1+s_, bb), (-s_, cc))
        # existence criterion: combo is a distribution iff
        # bb = 1/(1+s) a + s/(1+s) cc with a = combo
        a = combo
        assert lin((1/(1+s_), a), (s_/(1+s_), cc)) == bb
        assert all(x >= 0 for x in a) == all(x >= 0 for x in lin((1+s_, bb), (-s_, cc)))
    else:
        assert combo == bb
ok("normal form (1+s)b - s c of affine combinations; existence criterion")

# ---------------------------------------------------------------- change of origin
for _ in range(50):
    a, b, x, y = (rnd_dist(n) for _ in range(4))
    r, s = R(random.randint(0, 7), 3), R(random.randint(0, 7), 5)
    w = lin((r, x), (-s, y))                 # element of W, mass r - s
    m = r - s
    theta_a = (lin((1, w), (-m, a)), m)
    v, tt = theta_a
    # inverse
    assert lin((1, v), (tt, a)) == w
    theta_b = (lin((1, w), (-m, b)), m)
    assert theta_b[0] == lin((1, v), (tt, a), (-tt, b))  # v + t*iota_b(a)
    assert sum(v) == 0
ok("change of origin theta_b o theta_a^{-1}(v,t) = (v + t iota_b(a), t)")

# ---------------------------------------------------------------- rooted differences
for _ in range(100):
    c, d = rnd_dist(n), rnd_dist(n)
    p = R(random.randint(1, 9), 10)
    a = mix(p, c, d)
    lhs = lin((-1, c), (1, a))
    rhs = lin(((1-p)/p, d), (-(1-p)/p, a))
    assert lhs == rhs
# boundary point: a(j)=0, direction a - delta_j leaves the simplex
a = [R(1, 2), R(1, 2), 0, 0]
dj = [0, 0, 1, 0]
for epsn in [R(1, 10), R(1, 1000)]:
    pt = lin((1, a), (epsn, a), (-epsn, dj))
    assert pt[2] < 0
ok("-(c-a) = (pbar/p)(d-a) for internal a; boundary direction not rooted")

# ---------------------------------------------------------------- Prop Wstd
mm, bi = sp.symbols('m b', positive=True)
lhs = -mm*bi*sp.log(mm*bi)
rhs = mm*(-bi*sp.log(bi)) + bi*(-mm*sp.log(mm))
assert sp.simplify(sp.expand_log(lhs - rhs, force=True)) == 0
ok("eta(m b_i) = m eta(b_i) + b_i eta(m)  (sum: m S(b) + eta(m))")


def rnd_state(dim, rank=None):
    """random real density matrix (mpmath)."""
    rank = rank or dim
    G = mp.matrix(dim, rank)
    for i in range(dim):
        for j in range(rank):
            G[i, j] = mp.mpf(random.gauss(0, 1))
    rho = G*G.T
    return rho/sum(rho[i, i] for i in range(dim))


def eig(A):
    E, _ = mp.eigsy(A)
    return sorted([E[i] for i in range(A.rows)], reverse=True)


def pos_part(ev):
    return sorted([max(x, 0) for x in ev], reverse=True)


worst = mp.mpf(1)
for _ in range(40):
    dim = 4
    rb, rc = rnd_state(dim), rnd_state(dim)
    r, s = mp.mpf(random.randint(1, 9))/7, mp.mpf(random.randint(1, 9))/7
    w = r*rb - s*rc
    ew = eig(w)
    wp = pos_part(ew)
    wm = pos_part([-x for x in ew])
    erb, erc = eig(r*rb), eig(s*rc)
    for k in range(dim):
        worst = min(worst, erb[k] - wp[k], erc[k] - wm[k])
    # base norm: trace norm <= r + s, attained by w+ / w-
    assert sum(abs(x) for x in ew) <= r + s
assert worst >= 0
print("      min-max domination margin %.3e" % worst)
ok("eigenvalues of w+ (w-) dominated by r rho_b (s rho_c)")

# classical beta = l1
for _ in range(100):
    b, c = rnd_dist(n), rnd_dist(n)
    r, s = R(random.randint(1, 9), 4), R(random.randint(1, 9), 4)
    w = lin((r, b), (-s, c))
    l1 = sum(abs(x) for x in w)
    assert l1 <= r + s
    wp = [max(x, 0) for x in w]
    wm = [max(-x, 0) for x in w]
    assert sum(wp) + sum(wm) == l1 and lin((1, wp), (-1, wm)) == w
ok("base norm = l1 / trace norm, attained at w+-, w-")

# ---------------------------------------------------------------- Sh = tr eta, subadditivity
r_, s_ = sp.symbols('r s', positive=True)
p_ = r_/(r_+s_)
I_ = -p_*sp.log(p_) - (1-p_)*sp.log(1-p_)
ide = (r_+s_)*I_ - (-r_*sp.log(r_) - s_*sp.log(s_) + (r_+s_)*sp.log(r_+s_))
assert sp.simplify(sp.expand_log(sp.simplify(ide), force=True)) == 0
ok("(r+s) I(r/(r+s)) = eta(r) + eta(s) - eta(r+s)")

margin = mp.mpf(10)
for _ in range(100):
    b = [mp.mpf(x) for x in rnd_dist(6, zeros=True)]
    r = mp.mpf(random.randint(1, 30))/100
    lhs = sum(eta(r*x) for x in b)
    rhs = r*H(b) + eta(r)
    assert abs(lhs - rhs) < mp.mpf(10)**-45
    # subadditivity tr eta(x+y) <= tr eta(x) + tr eta(y) for portions
    c = [mp.mpf(x) for x in rnd_dist(6, zeros=True)]
    s = mp.mpf(random.randint(1, 30))/100
    x = [r*u for u in b]
    y = [s*u for u in c]
    gap = sum(eta(u) for u in x) + sum(eta(u) for u in y) - sum(eta(u+v) for u, v in zip(x, y))
    margin = min(margin, gap)
    assert gap >= 0
# orthogonal: equality
x = [mp.mpf(1)/10, mp.mpf(2)/10, 0, 0]
y = [0, 0, mp.mpf(1)/20, mp.mpf(1)/20]
assert abs(sum(eta(u) for u in x) + sum(eta(u) for u in y) - sum(eta(u+v) for u, v in zip(x, y))) < mp.mpf(10)**-45
print("      classical subadditivity min margin %.3e" % margin)
margin = mp.mpf(10)
for _ in range(30):
    X = mp.mpf(random.randint(1, 30))/100*rnd_state(3)
    Y = mp.mpf(random.randint(1, 30))/100*rnd_state(3)
    gap = sum(eta(max(u, 0)) for u in eig(X)) + sum(eta(max(u, 0)) for u in eig(Y)) \
        - sum(eta(max(u, 0)) for u in eig(X + Y))
    margin = min(margin, gap)
    assert gap >= 0
print("      quantum subadditivity min margin %.3e" % margin)
ok("Sh(r.b) = tr eta(r rho_b) = r S(b) + eta(r); Sh subadditive, = for orthogonal")

# ---------------------------------------------------------------- Thm TS(d): optimal decomposition
worst = mp.mpf(1)
for _ in range(40):
    dim = 3
    W = mp.mpf(1)/20*(rnd_state(dim) - rnd_state(dim))
    Z = mp.mpf(random.randint(1, 10))/200*rnd_state(dim)
    Xp, Yp = None, None
    ew = eig(W)
    wp = pos_part(ew)
    wm = pos_part([-u for u in ew])
    # x = W + Z >= W, y = Z >= -W? use x = W+ + Z' form via operators:
    # general decomposition W = X - Y with Y = Z + W^- (operator), X = W + Y
    E, Q = mp.eigsy(W)
    Wm = Q*mp.diag([max(-E[i], 0) for i in range(dim)])*Q.T
    Y = Z + Wm
    X = W + Y
    ex, ey = eig(X), eig(Y)
    for k in range(dim):
        worst = min(worst, ex[k] - wp[k], ey[k] - wm[k])
    if sum(ex) < 1/mp.e:
        assert sum(ex) + sum(eta(max(u, 0)) for u in ex) >= sum(wp) + sum(eta(u) for u in wp)
assert worst >= 0
print("      domination margin %.3e" % worst)
ok("any W = X - Y: eig(X) >= eig(W+), eig(Y) >= eig(W-); nu minimal at W+-")

# ---------------------------------------------------------------- Thm nolc
tn, Nn = sp.symbols('t N', positive=True)
# average of (1-t) delta_1 + t delta_k, k=2..N+1: entropy I(t) + t log N
ent = -(1-tn)*sp.log(1-tn) + Nn*(-(tn/Nn)*sp.log(tn/Nn))
target = (-(1-tn)*sp.log(1-tn) - tn*sp.log(tn)) + tn*sp.log(Nn)
assert sp.simplify(sp.expand_log(ent - target, force=True)) == 0
ok("S((1-t)a + t*avg of N orthogonal) = I(t) + t log N (a, e_k pure)")
# general lower bound (1-t)S(a) + t log n, random a orthogonal-free test
for _ in range(30):
    a = [mp.mpf(x) for x in rnd_dist(3)] + [0]*20
    tt = mp.mpf(random.randint(1, 20))/100
    nn = random.randint(2, 20)
    e_avg = [0]*3 + [mp.mpf(1)/nn]*nn + [0]*(20 - nn)
    m_ = [(1-tt)*u + tt*v for u, v in zip(a, e_avg)]
    assert H(m_) >= (1-tt)*H(a) + tt*mp.log(nn, 2)
ok("entropy of the average >= (1-t) S(a) + t log n")
# N(t(e_k - a)) <= nu(t.e_k) + nu(t.a) = 2t + 2 eta(t) + t(S(e_k)+S(a))
for _ in range(30):
    a = [mp.mpf(x) for x in rnd_dist(4)]
    ek = [mp.mpf(x) for x in rnd_dist(4)]
    tt = mp.mpf(random.randint(1, 36))/100
    nu = lambda vec: sum(vec) + sum(eta(u) for u in vec)
    val = nu([tt*u for u in ek]) + nu([tt*u for u in a])
    assert abs(val - (2*tt + 2*eta(tt) + tt*(H(ek) + H(a)))) < mp.mpf(10)**-45
ok("nu(t.e_k) + nu(t.a) = 2t + 2eta(t) + t(S(e_k) + S(a))")

# ---------------------------------------------------------------- literature comparisons
# Ribe's function F0(x) = sum x_i ln x_i - (sum x_i) ln(sum x_i) equals -m S_nats(b) on x = m b
mm = sp.symbols('m', positive=True)
bs = sp.symbols('b1:4', positive=True)
F0 = sum(mm*b*sp.log(mm*b) for b in bs) - (mm*sum(bs))*sp.log(mm*sum(bs))
target = mm*sum(b*sp.log(b) for b in bs)       # = -m S_nats(b) when sum b = 1
expr = sp.expand_log(F0 - target, force=True).subs(bs[2], 1 - bs[0] - bs[1])
assert sp.simplify(expr) == 0
ok("Ribe F0(m b) = -m S(b) (nats) for a probability vector b")
# quasilinearity: 0 <= Sigma(x+y) - Sigma(x) - Sigma(y) <= m(x)+m(y) bits
gmax = mp.mpf(0)
for _ in range(100):
    b, c = [mp.mpf(x) for x in rnd_dist(5)], [mp.mpf(x) for x in rnd_dist(5)]
    r, s = mp.mpf(random.randint(1, 50))/10, mp.mpf(random.randint(1, 50))/10
    mixd = [(r*u + s*v)/(r+s) for u, v in zip(b, c)]
    gap = (r+s)*H(mixd) - r*H(b) - s*H(c)
    assert gap >= 0 and gap <= r + s
    gmax = max(gmax, gap/(r+s))
print("      max quasilinearity gap / mass = %.4f bit" % gmax)
ok("extensive entropy quasilinear with constant 1 bit")
# phi(eps) >= I(eps) on (0,1]
e_ = sp.symbols('e', positive=True)
diff = (1+e_)*sp.log(1+e_) + (1-e_)*sp.log(1-e_)   # (phi - I)*ln2
assert sp.simplify(sp.diff(diff, e_, 2) - (1/(1+e_) + 1/(1-e_))) == 0   # convex on (0,1)
assert diff.subs(e_, 0) == 0 and sp.diff(diff, e_).subs(e_, 0) == 0
worst = min(mp.mpf((1+x)*mp.log(1+x) - x*mp.log(x)) - (-x*mp.log(x) - (1-x)*mp.log(1-x))
            for x in [mp.mpf(k)/1000 for k in range(1, 1000)])
assert worst > 0
print("      min (phi - I)*ln2 on grid %.3e" % worst)
ok("phi(eps) >= I(eps): phi - I = [(1+e)ln(1+e) + (1-e)ln(1-e)]/ln2 >= 0")
# N(tP) for a pure state = t + eta(t); convex minorant of F(t) = t + eta(t) on [0,1] is t
for k in range(1, 37):
    tt = mp.mpf(k)/100
    assert abs(sum(eta(x) for x in [tt, 0, 0]) + tt - (tt + eta(tt))) == 0
    assert tt + eta(tt) >= tt                       # F >= t
assert 1 + eta(1) == 1                              # F(1) = 1, so t is the largest convex minorant
ok("nu(t.P) = t + eta(t); F(t) >= t with F(1) = 1")

print("all checks passed")
