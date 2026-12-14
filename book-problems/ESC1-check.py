# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for ESC1.tex (are convex open sets of ensembles sigma-convex?).

Everything is checked in exact arithmetic (sympy symbols and rationals).
Random rational test data come from a fixed seed. Decimals are only printed,
never compared with a tolerance. Entropies are in bits.

Run:  python3 ESC1-check.py
"""
import random
import sympy as sp

random.seed(1110)
R = sp.Rational


def log2(x):
    return sp.log(x)/sp.log(2)


def zero(x):
    return sp.simplify(sp.expand_log(x, force=True)) == 0


def rnd_dist(n, den=60):
    """Random rational probability vector with all entries > 0."""
    w = [random.randint(1, den) for _ in range(n)]
    return [R(x, sum(w)) for x in w]


# ------------------------------------------------------------------ section 3: the space E'
# p_i = 2^-i. An ensemble is (alpha, {i: beta_i}); its probabilities are x_i = alpha p_i + beta_i.
def p(i):
    return R(1, 2**i)


i_, n_ = sp.symbols('i n', integer=True, positive=True)
assert sp.summation(R(1, 2)**i_, (i_, 1, sp.oo)) == 1
assert sp.summation(i_*R(1, 2)**i_, (i_, 1, sp.oo)) == 2          # -log p_i = i
print('ok   p_i = 2^-i is a distribution with H(p) = 2 bit')


def rnd_ens():
    J = random.sample(range(1, 12), random.randint(1, 6))
    w = rnd_dist(len(J) + 1)
    if random.random() < 0.2:                                     # no share of m
        w = [R(0)] + rnd_dist(len(J))
    return w[0], dict(zip(J, w[1:]))


def prob(x, j):
    return x[0]*p(j) + x[1].get(j, 0)


def mix(lam, x, y):
    keys = set(x[1]) | set(y[1])
    return (lam*x[0] + (1 - lam)*y[0], {j: lam*x[1].get(j, 0) + (1 - lam)*y[1].get(j, 0) for j in keys})


def share(x):
    """min_j x_j/p_j. All j outside the finite set J give the same ratio, so J and one more j are enough."""
    top = max(x[1]) + 1
    assert prob(x, top)/p(top) == prob(x, top + 7)/p(top + 7) == x[0]
    return min(prob(x, j)/p(j) for j in range(1, top + 1))


for trial in range(200):
    x, y = rnd_ens(), rnd_ens()
    lam = R(random.randint(0, 20), 20)
    assert share(x) == x[0] and share(y) == y[0]
    xy = mix(lam, x, y)
    assert all(prob(xy, j) == lam*prob(x, j) + (1 - lam)*prob(y, j) for j in range(1, 15))
    assert share(xy) == lam*share(x) + (1 - lam)*share(y)
    r = R(random.randint(1, 20), 20)
    assert (x[0] < r) == any(prob(x, j) < r*p(j) for j in range(1, 14))      # J is inside 1..11
print('ok   alpha(x) = min_j x_j/p_j; it respects mixing; alpha < r iff x_j < r p_j for some j')

# partial mixtures m_n: total variation distance and entropy
Pn = sp.summation(R(1, 2)**i_, (i_, 1, n_))
assert sp.simplify(Pn - (1 - R(1, 2)**n_)) == 0
tv = (sp.summation(R(1, 2)**i_, (i_, 1, n_))*(1/Pn - 1) + (1 - Pn))/2
assert sp.simplify(tv - (1 - Pn)) == 0
print('ok   total variation distance of m_n and m is 1 - P_n')


def P(n):
    return 1 - R(1, 2**n)


def S_closed(n):
    return (2 - R(n + 2, 2**n))/P(n) + log2(P(n))


for n in range(1, 25):
    direct = -sum(p(i)/P(n)*log2(p(i)/P(n)) for i in range(1, n + 1))
    formula = sum(p(i)*i for i in range(1, n + 1))/P(n) + log2(P(n))
    assert zero(direct - formula) and zero(formula - S_closed(n))
q_, a_ = sp.symbols('q a', positive=True)                        # one term of the general formula
assert zero(-(q_/a_)*log2(q_/a_) - (q_*log2(1/q_)/a_ + q_/a_*log2(a_)))
# q = 2^-n -> 0:  2^-n (n+2) -> 0 and P_n -> 1, so S(m_n) -> 2
assert sp.limit((n_ + 2)*R(1, 2)**n_, n_, sp.oo) == 0 and sp.limit(Pn, n_, sp.oo) == 1
print('ok   S(m_n) = sum p_i log(1/p_i)/P_n + log P_n -> 2 bit = S(m)')
table = {1: '0', 2: '0.9183', 5: '1.7929', 10: '1.9888', 20: '1.9999796'}
for n, text in table.items():
    s = S_closed(n)
    if text == '0':
        assert zero(s)
    else:                                                         # the printed value is the correct rounding
        digits = len(text.split('.')[1])
        v, half = R(text), R(1, 2*10**digits)
        assert bool(v - half < s) and bool(s < v + half)
    print(f'     n={n:2d}  1-P_n = 2^-{n}  S(m_n) = {sp.N(s, 10)}  runs ~ {2**(n + 1)}')

# the rest is not in E': its ratio to p_i is 1/(1-P_n) > 1 for all i > n
for n in range(1, 30):
    rest = [p(i)/(1 - P(n)) for i in range(n + 1, n + 20)]
    assert all(t/p(i) == 1/(1 - P(n)) > 1 for t, i in zip(rest, range(n + 1, n + 20)))
print("ok   the rest would need the share alpha = 1/(1-P_n) > 1")

# ------------------------------------------------------------------ section 4: the theorem
# Formal computation in the free vector space over e_1, ..., e_top (the last one stands for a whole rest).


def unit(i, top):
    return [R(1) if j == i else R(0) for j in range(1, top + 1)]


def comb(cs, vs):
    return [sum(c*v[j] for c, v in zip(cs, vs)) for j in range(len(vs[0]))]


# regrouping (4): m_n' = P_n/P_n' m_n + (1 - P_n/P_n') t_{n,n'};  folding (Lemma)
for trial in range(60):
    top = 9
    w = rnd_dist(top)
    E = [unit(i, top) for i in range(1, top + 1)]
    Pw = [sum(w[:k]) for k in range(top + 1)]
    part = lambda a, b: comb([w[i]/(Pw[b] - Pw[a]) for i in range(a, b)], E[a:b])
    for n in range(1, top):
        for n2 in range(n + 1, top + 1):
            lam = Pw[n]/Pw[n2]
            assert part(0, n2) == comb([lam, 1 - lam], [part(0, n), part(n, n2)])
        t = part(n, top)
        yn = comb([w[0]/(w[0] + 1 - Pw[n]), (1 - Pw[n])/(w[0] + 1 - Pw[n])], [E[0], t])
        assert part(0, top) == comb([w[0] + 1 - Pw[n]] + w[1:n], [yn] + E[1:n])
print("ok   regrouping of m_n' into m_n and the rest; folding the rest into the first case")

# entropy of the weights w_k: sum_k k w_k - H(w) = sum_k w_k log(w_k/2^-k) >= 0
k_, w_ = sp.symbols('k w', positive=True)
assert zero(k_*w_ + w_*log2(w_) - w_*log2(w_/2**(-k_)))
g = sp.symbols('g', positive=True)                                # ln g <= g - 1 gives sum w log(w/q) >= (1 - sum q)/ln 2
f = g - 1 - sp.log(g)
assert f.subs(g, 1) == 0 and sp.solve(sp.diff(f, g), g) == [1] and sp.simplify(sp.diff(f, g, 2)*g**2) == 1
assert sp.summation(k_*R(1, 2)**k_, (k_, 1, sp.oo)) == 2
print('ok   H(w) <= sum k w_k <= 2/kappa_1 for w_k <= 2^-k/kappa_1')

# key identity (6): m = (omega + kappa_N)/K y_N + sum d_i e_i with d_i >= 0
count = 0
for trial in range(60):
    N = random.randint(2, 7)
    cuts = sorted(random.sample(range(1, 16), N))                  # n_1 < ... < n_N, n_1 >= 1
    M = cuts[-1]
    top = M + 1                                                    # coordinate M+1 stands for the rest t_M
    w = rnd_dist(top)                                              # w[M] = 1 - P_M
    E = [unit(i, top) for i in range(1, top + 1)]
    barP = lambda n: sum(w[n:])
    rest = lambda n: comb([w[i]/barP(n) for i in range(n, top)], E[n:])
    m = comb(w, E)
    kappa = sum(k*barP(nk) for k, nk in enumerate(cuts, 1))
    K = sum(range(1, N + 1))
    assert K == N*(N + 1)/2
    z = comb([k*barP(nk)/kappa for k, nk in enumerate(cuts, 1)], [rest(nk) for nk in cuts])
    omega = w[0]*K*R(random.randint(1, 10), 10)                    # 0 < omega <= p_1 K
    y = comb([omega/(omega + kappa), kappa/(omega + kappa)], [E[0], z])
    c = [w[i - 1]*sum(k for k, nk in enumerate(cuts, 1) if nk < i) for i in range(1, M + 1)]
    assert c[0] == 0
    d = [w[0] - omega/K] + [w[i - 1] - c[i - 1]/K for i in range(2, M + 1)]
    assert min(d) >= 0
    assert (omega + kappa)/K + sum(d) == 1
    assert m == comb([(omega + kappa)/K] + d, [y] + E[:M])
    count += 1
print(f'ok   key identity of the theorem: m is a finite mixture of y_N and e_1..e_M ({count} cases)')
# the same with symbols: p_1..p_5, the rest, omega, n_k = 1, 2, 4
ps = list(sp.symbols('p1:6', positive=True)) + [1 - sum(sp.symbols('p1:6', positive=True))]
om = sp.symbols('omega', positive=True)
cuts, M = [1, 2, 4, 5], 5
K = 10
coeff = [om if i == 1 else ps[i - 1]*sum(k for k, nk in enumerate(cuts, 1) if nk < i) for i in range(1, 7)]
d = [ps[0] - om/K] + [ps[i - 1] - coeff[i - 1]/K for i in range(2, M + 1)] + [0]
assert all(sp.expand(coeff[j]/K + d[j] - ps[j]) == 0 for j in range(6))
kap = sum(k*sum(ps[nk:]) for k, nk in enumerate(cuts, 1))
assert sp.expand((om + kap)/K + sum(d) - 1) == 0
print('ok   the same identity with symbolic p_i and omega')

# domination lemma: |u log u| <= |v log v| + v/ln 2 for 0 <= u <= v
x = sp.symbols('x', positive=True)
eta = -x*log2(x)
assert sp.simplify(sp.diff(eta, x) + (sp.log(x) + 1)/sp.log(2)) == 0        # eta increases on [0,1/e], decreases after
assert sp.solve(sp.diff(eta, x), x) == [sp.exp(-1)]
assert zero(eta.subs(x, sp.exp(-1)) - 1/(sp.E*sp.log(2)))                   # its maximum equals v/ln 2 at v = 1/e
assert sp.limit(eta, x, 0, '+') == 0
t_ = sp.symbols('t', nonnegative=True)                                      # u >= 1: u log u has derivative > 0
assert sp.simplify(sp.diff(x*sp.log(x), x).subs(x, 1 + t_) - (1 + sp.log(1 + t_))) == 0
grid = [R(a, 12) for a in range(1, 37)]
for v in grid:
    for u in grid:
        if u <= v:
            assert bool(abs(u*sp.log(u)) <= abs(v*sp.log(v)) + v)           # multiplied by ln 2
print('ok   |u log u| <= |v log v| + v/ln 2 for 0 <= u <= v')

# ------------------------------------------------------------------ section 5: rests are not sufficient
assert sp.summation(k_*R(1, 4)**k_, (k_, 1, sp.oo)) == R(4, 9)
for N in range(1, 12):
    # z with p_i = 2^-i, n_k = 2k, truncated after N rests: ratio z_i/p_i = sum_{2k<i} k / kappa_N
    kN = sum(k*R(1, 4**k) for k in range(1, N + 1))
    for i in range(1, 2*N + 4):
        zi = sum(k*R(1, 4**k)*(p(i)/R(1, 4**k) if i > 2*k else 0) for k in range(1, N + 1))/kN
        assert zi/p(i) == sum(k for k in range(1, N + 1) if 2*k < i)/kN
    assert zi/p(i) == R(N*(N + 1), 2)/kN                                    # beyond 2N: unbounded in N
for n in range(1, 30):                                                      # t_n/p_i = 1/(1-P_n) for all i > n
    assert (1 - P(n))*(p(n + 5)/(1 - P(n))/p(n + 5)) == 1                  # so (1-P_n) h(t_n) = 1
print('ok   amplified rests: kappa = 4/9, z_i/p_i = sum_{2k<i} k/kappa is unbounded; (1-P_n) h(t_n) = 1')

# ------------------------------------------------------------------ section 6: the converse
o = sp.Matrix([R(1, 3)]*3)
u = sp.Matrix([1, -1, 0])/12
v = sp.Matrix([-1, -1, 2])/12
eps = sp.symbols('epsilon', positive=True)
for s in (-1, 1):
    for t in (0, -1, 1):                                                    # corners, also slightly beyond the edge
        pt = o + s*u + t*v
        assert min(pt) > 0 and sum(pt) == 1
assert sp.Matrix.hstack(u, v).rank() == 2                                   # s, t are determined by the point
assert sp.simplify((o + u/2 - eps*v)/2 + (o - u/2 + eps*v)/2 - o) == sp.zeros(3, 1)


def inC(s, t):
    return (abs(s) < 1 and 0 < t < 1) or (t == 0 and 0 < s < 1)


assert not inC(0, 0) and inC(R(1, 2), 0) and inC(-R(1, 2), R(1, 100))
for trial in range(500):
    pts = []
    while len(pts) < 4:
        c = (R(random.randint(-9, 9), 10), R(random.choice([0, 0, random.randint(1, 9)]), 10))
        if inC(*c):
            pts.append(c)
    w = rnd_dist(4)
    assert inC(sum(a*c[0] for a, c in zip(w, pts)), sum(a*c[1] for a, c in zip(w, pts)))
print('ok   the set C: distributions, convex, o not in C, o = midpoint of o+u/2-eps v and o-u/2+eps v')

print('all checks passed')
