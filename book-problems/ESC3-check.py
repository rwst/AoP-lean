# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for ESC3.tex (Choquet simplexes, simplexes and the fraction).

Everything is checked in exact arithmetic (sympy symbols and rationals).
Random rational test data come from a fixed seed. Decimals are only printed or
checked to be correct roundings, never compared with a tolerance. Entropies are in bits.

Run:  python3 ESC3-check.py
"""
import random
import sympy as sp

random.seed(3012)
R = sp.Rational


def zero(x):
    return sp.simplify(x) == 0


def rnd_dist(n, lo=0, hi=9):
    """random distribution on n outcomes; lo = 1 gives an internal point"""
    while True:
        w = [random.randint(lo, hi) for _ in range(n)]
        if sum(w):
            return [R(a, sum(w)) for a in w]


def mix(p, a, b):
    return [p*x + (1 - p)*y for x, y in zip(a, b)]


# ------------------------------------------------------------------ section 3: components
t, s, xb, xx = sp.symbols('t s b x', positive=True)
r = t + s                                                    # r a - t b = s x, masses: r = t + s
a = (t*xb + s*xx)/r
assert zero(a - (t/r*xb + (1 - t/r)*xx))
print('ok   t b <= r a gives a = (t/r) b + (1-t/r) x')

# ------------------------------------------------------------------ section 4: portions
for trial in range(500):                                     # x <= y1 + y2 for weighted classical ensembles
    n = random.randint(2, 6)
    y1 = [R(random.randint(0, 6), 5) for _ in range(n)]
    y2 = [R(random.randint(0, 6), 5) for _ in range(n)]
    x = [R(random.randint(0, 12), 12)*(p + q) for p, q in zip(y1, y2)]
    u = [min(p, q) for p, q in zip(x, y1)]
    v = [p - q for p, q in zip(x, u)]
    assert all(0 <= p <= q for p, q in zip(u, y1)) and all(0 <= p <= q for p, q in zip(v, y2))
    assert [p + q for p, q in zip(u, v)] == x
print('ok   classical portions: u = min(x, y1), v = x - u')

k0, k1 = sp.Matrix([1, 0]), sp.Matrix([0, 1])
P0, P1 = k0*k0.T, k1*k1.T
Pp, Pm = (k0 + k1)*(k0 + k1).T/2, (k0 - k1)*(k0 - k1).T/2
one = sp.eye(2)
assert (P0 + P1)/2 == (Pp + Pm)/2 == one/2
al, be, ta = sp.symbols('alpha beta t_q', real=True)
sol = sp.solve(list(al*P0 + be*P1 - ta*Pp), [al, be, ta], dict=True)
assert sol == [{al: 0, be: 0, ta: 0}]                        # no portion of |+> splits into portions of |0>, |1>
assert (one/2 - Pp/2) == Pm/2                                # although |+>/2 <= (|0> + |1>)/2
print('ok   qubit: a portion of |+> does not split into portions of |0> and |1>')

# ------------------------------------------------------------------ section 5: simplexes
# a relation sum g_i x_i = 0 with g_1 > 0:  g_1 x_1 + sum g_j^+ x_j = sum g_j^- x_j
for trial in range(200):
    n = random.randint(2, 6)
    g = [R(random.randint(-9, 9), 4) for _ in range(n)]
    g[0] = R(random.randint(1, 9), 4)
    xs = [[R(random.randint(-9, 9), 7) for _ in range(3)] for _ in range(n)]
    total = [sum(g[i]*xs[i][c] for i in range(n)) for c in range(3)]
    lhs = [g[0]*xs[0][c] + sum(max(g[i], 0)*xs[i][c] for i in range(1, n)) for c in range(3)]
    rhs = [sum(max(-g[i], 0)*xs[i][c] for i in range(1, n)) for c in range(3)]
    assert [p - q for p, q in zip(lhs, rhs)] == total
print('ok   relation between extreme points, sorted by sign')

# the cut triangle
c2, c3 = [R(0), R(1), R(0)], [R(0), R(0), R(1)]
ca, cb = [R(1, 2), R(1, 2), R(0)], [R(1, 2), R(0), R(1, 2)]
assert [2*p + q for p, q in zip(ca, c3)] == [2*p + q for p, q in zip(cb, c2)]
centre = [R(1, 3)]*3
assert mix(R(2, 3), ca, c3) == centre == mix(R(2, 3), cb, c2)
print('ok   cut triangle: 2a + [3] = 2b + [2], and c = 2/3 a + 1/3 [3] = 2/3 b + 1/3 [2]')


def frac_margins(L, e, a):
    """fraction in the polytope {l >= 0 for l in L}: smallest ratio of the margins"""
    return min(l(e)/l(a) for l in L if l(a) > 0)


tri = [lambda z: z[0], lambda z: z[1], lambda z: z[2]]
cut = tri + [lambda z: R(1, 2) - z[0]]


def by_definition(L, e, a, p):
    """p is the largest weight: the rest is in the polytope for p and outside for every larger weight"""
    if p == 1:
        return e == a
    rest = lambda q: [(x - q*y)/(1 - q) for x, y in zip(e, a)]
    inside = lambda z: all(l(z) >= 0 for l in L)
    return inside(rest(p)) and all(not inside(rest(p + (1 - p)*R(1, 10**k))) for k in (1, 3, 6))


def rnd_cut():
    w = rnd_dist(4)
    return [sum(c*v[i] for c, v in zip(w, (c2, c3, ca, cb))) for i in range(3)]


for trial in range(400):
    e, f = rnd_dist(3), rnd_dist(3)
    assert by_definition(tri, e, f, frac_margins(tri, e, f))
    e, f = rnd_cut(), rnd_cut()
    assert by_definition(cut, e, f, frac_margins(cut, e, f))
print('ok   fraction in a polytope = smallest ratio of the margins (triangle, cut triangle)')

# closed case: split off an extreme component, the exit point has no such component
verts = [c2, c3, ca, cb]
count = 0
for trial in range(400):
    e = rnd_cut()
    if e in verts:
        continue
    v = next(w for w in verts if frac_margins(cut, e, w) > 0)
    p = frac_margins(cut, e, v)
    assert 0 < p < 1
    b = [(x - p*y)/(1 - p) for x, y in zip(e, v)]
    assert mix(p, v, b) == e and frac_margins(cut, b, v) == 0
    count += 1
assert count > 300
print('ok   cut triangle: every decomposable ensemble splits into an extreme point and a separate rest')

# barycentric coordinates: splitting off a vertex
for trial in range(200):
    n = random.randint(2, 6)
    c = rnd_dist(n, 1)
    y = [R(0)] + [ci/(1 - c[0]) for ci in c[1:]]
    assert sum(y) == 1 and mix(c[0], [R(1)] + [R(0)]*(n - 1), y) == c
print('ok   e = c_1 x_1 + (1-c_1) y with y in the opposite side')

# entropy: H(p) = I(p_1) + (1-p_1) H(rest)
q1, q2, q3 = sp.symbols('q1 q2 q3', positive=True)
tot = q1 + q2 + q3
p1, p2, p3 = q1/tot, q2/tot, q3/tot
eta = lambda z: -z*sp.log(z)/sp.log(2)
H = eta(p1) + eta(p2) + eta(p3)
rest = q2 + q3
rhs = eta(p1) + eta(rest/tot) + rest/tot*(eta(q2/rest) + eta(q3/rest))
assert sp.simplify(sp.expand_log(H - rhs, force=True)) == 0
print('ok   H(p) = I(p_1) + (1-p_1) H(rest)')

# ------------------------------------------------------------------ section 6: the fraction
p, q, rr, E, A = sp.symbols('p q r e a', real=True)
Y = lambda w: E + w/(1 - w)*(E - A)                          # y_w: e = w a + (1-w) y_w
assert zero(q*A + (1 - q)*Y(q) - E)
s1 = q*(1 - p)/(p*(1 - q))                                   # step 1: q < p
assert zero((1 - s1)*E + s1*Y(p) - Y(q))
assert zero(1 - s1 - (p - q)/(p*(1 - q)))                    # so 0 < s1 < 1
s2 = rr*(1 - q)/(q*(1 - rr))                                 # step 2: r < q
assert zero((1 - s2)*E + s2*Y(q) - Y(rr))
assert zero(1 - s2 - (q - rr)/(q*(1 - rr)))
hh = sp.symbols('h', positive=True)                          # t = (1-p)/p
assert zero(p/(1 - p) - 1/((1 - p)/p)) and zero((1/(1 + (1 - p)/p)) - p)
print('ok   the points y_q; y_q is between e and y_p for q < p; frac = 1/(1+h)')


def frac_cl(e, a):
    return min(x/y for x, y in zip(e, a) if y > 0)


def D(a, b):
    return sum(abs(x - y) for x, y in zip(a, b))/2


die = [R(1, 6)]*6
assert frac_cl(die, [R(0), R(0), R(1), R(0), R(0), R(0)]) == R(1, 6)
assert max(frac_cl(die, [R(0), R(0), w, 1 - w, R(0), R(0)]) for w in (R(k, 20) for k in range(21))) == R(1, 3)
print('ok   the die of the book: 1/6 and 1/3')

near = 0
for trial in range(3000):
    n = random.randint(2, 5)
    e, a1, a2 = rnd_dist(n, 1), rnd_dist(n), rnd_dist(n)
    m = min(e)                                               # radius of a ball around e, for the distance D
    f = frac_cl(e, a1)
    assert by_definition([lambda z, i=i: z[i] for i in range(n)], e, a1, f)
    assert D(e, a1) <= 1
    assert 1/f - 1 <= D(e, a1)/m                             # h <= |e-a|/r
    assert abs(1/f - 1/frac_cl(e, a2)) <= D(a1, a2)/m        # h is Lipschitz in a
    assert abs(f - frac_cl(e, a2)) <= D(a1, a2)/m
    e2 = mix(R(random.randint(1, 20), 400), rnd_dist(n), e)
    d = D(e, e2)
    if 0 < d < m/2:
        near += 1
        f2 = frac_cl(e2, a1)
        bound = (1 + m)*d/((m - d)*(m - 2*d))
        assert abs(1/f2 - 1/f) <= bound and abs(f2 - f) <= bound
assert near > 1000
# algebra of the two bounds
dl, rad, RR, gg = sp.symbols('delta r_b R g', positive=True)
up = rad/(rad - dl)*(RR/rad + dl/rad) - RR/rad
assert zero(up - dl*(RR + rad)/(rad*(rad - dl)))
dn = (rad - dl)/(rad - 2*dl)*(RR/(rad - dl) + dl/(rad - dl)) - RR/(rad - dl)
assert zero(dn - dl*(RR + rad - dl)/((rad - dl)*(rad - 2*dl)))
s0 = dl/rad                                                  # e' + (1-s)(x-e) = (1-s) x + s z, z = e + (e'-e)/s
X0, E1 = sp.symbols('x0 e1', real=True)
sg = sp.symbols('sigma', positive=True)
assert zero(E1 + (1 - sg)*(X0 - E) - ((1 - sg)*X0 + sg*(E + (E1 - E)/sg)))
assert zero(1/(1 - s0) - rad/(rad - dl))
print('ok   classical fraction; bounds for changes of a and of e (%d pairs with a moved e)' % near)

# quantum: pure state in an invertible state, p = 1/<psi|rho^-1|psi>
for trial in range(60):
    B = sp.Matrix(3, 3, [random.randint(-3, 3) for _ in range(9)])
    rho = B*B.T + sp.eye(3)
    rho = rho/rho.trace()
    psi = sp.Matrix([random.randint(-3, 3) for _ in range(3)])
    if psi == sp.zeros(3, 1):
        continue
    P = psi*psi.T/(psi.T*psi)[0]
    pf = (psi.T*psi)[0]/(psi.T*rho.inv()*psi)[0]
    assert 0 < pf <= 1
    M = rho - pf*P                                           # positive semidefinite and singular
    minors = [M[0, 0], M[1, 1], M[2, 2]] + [M.extract(i, i).det() for i in ([0, 1], [0, 2], [1, 2])]
    assert M.det() == 0 and all(z >= 0 for z in minors)
    assert (rho - pf*R(1001, 1000)*P).det() < 0              # not positive for a larger weight
print('ok   fraction of a pure state = 1/<psi|rho^-1|psi> (dimension 3)')

# qubit rho = diag(1-q, q), state rotated by theta
co, si, qq = sp.symbols('c s q_0', positive=True)
psi = sp.Matrix([co, si])
rho = sp.diag(1 - qq, qq)
den = (psi.T*rho.inv()*psi)[0]
assert zero(den - (co**2/(1 - qq) + si**2/qq))
s2h = qq/(1 - 2*qq)                                          # half of the maximal value 1-q
assert zero((1 - s2h)/(1 - qq) + s2h/qq - 2/(1 - qq))
# qubit centre: frac = 1/(1+|a|), a = Bloch vector: the rest is -(p/(1-p)) a, on the sphere
al_ = sp.symbols('A', positive=True)
pc = 1/(1 + al_)
assert zero(pc/(1 - pc)*al_ - 1)


def rounded(value, text):
    digits = len(text.split('.')[1])
    v, half = R(text), R(1, 2)*R(10)**(-digits)
    return bool(v - half < value) and bool(value < v + half)


for qv, text in ((R(1, 10**2), '5.80'), (R(1, 10**4), '0.573'), (R(1, 10**6), '0.0573')):
    ang = sp.asin(sp.sqrt(s2h.subs(qq, qv)))*180/sp.pi
    assert rounded(ang, text)
    print(f'     q = {sp.N(qv, 3)}   half angle = {sp.N(ang, 6)} deg')
print('ok   qubit: fraction of a rotated state and the angle at which it is halved')

# ------------------------------------------------------------------ section 6: sharpness
for n in range(2, 60):                                       # a coin: e = delta_1, a_n -> e, fraction 0
    assert frac_cl([R(1), R(0)], [1 - R(1, n), R(1, n)]) == 0
assert frac_cl([R(1), R(0)], [R(1), R(0)]) == 1
# relative changes of e and a, zeros allowed


def nudge(z):                                                # multiply by random factors and normalize
    w = [x*R(random.randint(90, 110), 100) for x in z]
    return [x/sum(w) for x in w]


for trial in range(500):
    n = random.randint(2, 5)
    e, a1 = rnd_dist(n), rnd_dist(n)
    e2, a2 = nudge(e), nudge(a1)
    eps = max(abs(y/x - 1) for z, w in ((e, e2), (a1, a2)) for x, y in zip(z, w) if x)
    assert eps < 1
    lo = (1 - eps)/(1 + eps)
    assert lo*frac_cl(e, a1) <= frac_cl(e2, a2) <= frac_cl(e, a1)/lo
print('ok   fraction under small relative changes, also at the boundary')

# ball of sequences with sum x_i^2 <= 1/4, e = 0, a = e_n/2: the rest is -(p/(1-p)) e_n/2
pb = sp.symbols('p_b', positive=True)
norm2 = (pb/(1 - pb))**2/4
assert zero(R(1, 4) - norm2 - (1 - 2*pb)/(4*(1 - pb)**2))    # >= 0 if and only if p <= 1/2
print('ok   discontinuity for a coin at the boundary; fraction 1/2 for all e_n/2 in the infinite ball')

print('all checks passed')
