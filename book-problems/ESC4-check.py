# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for ESC4.tex (how many orthogonal ensembles fix the entropy).

Identities are checked symbolically (sympy) or with rational numbers. Identities between
logarithms of rationals are checked exactly, by comparing exponents of primes. Decimals are
only checked to be correct roundings. Entropies are in units of kappa, logarithms in base two.

Run:  python3 ESC4-check.py
"""
import random
from collections import Counter
import sympy as sp

random.seed(1340)
R = sp.Rational


def zero(x):
    return sp.simplify(x) == 0


class Log:
    """exact rational combinations of log2(prime)"""
    def __init__(self, d=()):
        self.d = {k: v for k, v in dict(d).items() if v != 0}

    def __add__(self, o):
        c = Counter(self.d)
        for k, v in o.d.items():
            c[k] += v
        return Log(c)

    def __rmul__(self, a):
        return Log({k: a*v for k, v in self.d.items()})

    def __sub__(self, o):
        return self + (-1)*o

    def __eq__(self, o):
        return self.d == o.d


def log2(q):
    q = R(q)
    assert q > 0
    return Log(sp.factorint(q.p)) - Log(sp.factorint(q.q))


def H(ps):
    out = Log()
    for p in ps:
        if p:
            out = out - R(p)*log2(p)
    return out


def I(p):
    return H([p, 1 - p])


def lin(p):
    return 4*p*(1 - p)


def rnd(n):
    w = [random.randint(1, 12) for _ in range(n)]
    return [R(a, sum(w)) for a in w]


# ------------------------------------------------------------------ section 4: the equation
for _ in range(300):
    x, y, z = rnd(3)
    assert I(x) + (1 - x)*I(y/(1 - x)) == I(y) + (1 - y)*I(x/(1 - y)) == H([x, y, z])
print('ok   the Shannon entropy solves the fundamental equation')

# the pooled form is (x + ...) times the equation, for an arbitrary symmetric function f
f = sp.Function('f')
u, v, w, b, c, s, X, Y = sp.symbols('u v w b c s X Y', positive=True)
T = u + v + w
# with x = w/T, y = u/T:  G(u,v) + G(u+v,w) = T [f(x) + (1-x) f(y/(1-x))]
x, y = w/T, u/T
assert zero(T*(1 - x) - (u + v)) and zero(y/(1 - x) - u/(u + v)) and zero((1 - x) - (u + v)/T)
# and G(v,w) + G(u,v+w) = T [f(y) + (1-y) f(x/(1-y))]
assert zero(T*(1 - y) - (v + w)) and zero(1 - x/(1 - y) - v/(v + w))
print('ok   pooled form')


def G(p, q):
    return (p + q)*I(R(p)/(p + q))


for _ in range(300):
    p, q, r = [R(random.randint(1, 20), random.randint(1, 9)) for _ in range(3)]
    assert G(p, q) + G(p + q, r) == G(q, r) + G(p, q + r)
    assert G(p, q) == p*G(1, q/p) and G(p, q) == G(q, p)
print('ok   G and k')

# step 2: the arguments
X, Y = (b + c)/c, (1 + b + c)/(b + c)
assert zero(1/(X*Y - 1) - c/(1 + b)) and zero(1/(X - 1) - c/b) and zero(1/(Y - 1) - (b + c))
x1, y1 = sp.symbols('x1 y1', positive=True)                  # every x, y > 1 occurs: x = 1 + x1, y = 1 + y1
bb, cc = x1/((1 + x1)*y1), 1/((1 + x1)*y1)
assert zero(X.subs({b: bb, c: cc}, simultaneous=True) - 1 - x1)
assert zero(Y.subs({b: bb, c: cc}, simultaneous=True) - 1 - y1)

# step 3: k and its derivative, symmetry, and I
lg = lambda t: sp.log(t)/sp.log(2)
k = (1 + s)*lg(1 + s) - s*lg(s)
assert zero(sp.diff(k, s) - lg(1 + s) + lg(s))
for _ in range(100):
    t = R(random.randint(1, 30), random.randint(1, 30))
    kk = lambda t: (1 + t)*log2(1 + t) - t*log2(t)
    assert kk(t) == t*kk(1/t) == G(1, t)
    p = R(random.randint(1, 29), 30)
    assert p*kk((1 - p)/p) == I(p)
print('ok   steps 2 and 3')

# corollary: grouping for n ensembles
for _ in range(200):
    ps = rnd(random.randint(2, 7))
    q = 1 - ps[0]
    assert H(ps) == I(ps[0]) + q*H([p/q for p in ps[1:]])
for n in range(1, 20):
    assert H([R(1, n)]*n) == log2(n)
print('ok   n ensembles')

# ------------------------------------------------------------------ section 5: linear entropy
r1, r2, r3, s1, s2, s3, p = sp.symbols('r1 r2 r3 s1 s2 s3 p', real=True)
r, t = sp.Matrix([r1, r2, r3]), sp.Matrix([s1, s2, s3])
sig = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.Matrix([[1, 0], [0, -1]])]
rho = lambda r: (sp.eye(2) + sum((r[i]*sig[i] for i in range(3)), sp.zeros(2)))/2
S = lambda r: 2*(1 - (rho(r)*rho(r)).trace())
assert zero(S(r) - 1 + r.dot(r))                             # qubit
assert zero(2*(1 - ((1 + r1)/2)**2 - ((1 - r1)/2)**2) - 1 + r1**2)   # two states
assert zero(sp.expand(S(p*r + (1 - p)*t) - p*S(r) - (1 - p)*S(t) - p*(1 - p)*(r - t).dot(r - t)))
print('ok   linear entropy of two states and of a qubit')

# not Shannon at 1/4
assert I(R(1, 4)) == 2*log2(2) - R(3, 4)*log2(3) and lin(R(1, 4)) == R(3, 4)
assert I(R(1, 4)) - R(3, 4)*log2(2) == R(1, 4)*log2(R(2**5, 3**3)) and 2**5 != 3**3
# table
for q, sh, li in [(R(1, 4), '0.8113', '0.7500'), (R(1, 10), '0.4690', '0.3600'), (R(1, 100), '0.0808', '0.0396')]:
    val = sum(e*sp.log(P, 2) for P, e in I(q).d.items())
    assert '%.4f' % sp.N(val, 30) == sh and '%.4f' % lin(q) == li
assert I(R(1, 2)) == log2(2) and lin(R(1, 2)) == 1
print('ok   table')

# three outcomes
x, y = R(1, 2), R(1, 4)
assert lin(x) + (1 - x)*lin(y/(1 - x)) == R(3, 2) and lin(y) + (1 - y)*lin(x/(1 - y)) == R(17, 12)
S3 = lambda a: 2*(1 - sum(z**2 for z in a))
gain = lambda p, a, b: sp.expand(S3([p*i + (1 - p)*j for i, j in zip(a, b)]) - p*S3(a) - (1 - p)*S3(b))
d1, d2, d3, m = [1, 0, 0], [0, 1, 0], [0, 0, 1], [0, R(1, 2), R(1, 2)]
for a, bb in [(d1, d2), (d1, d3), (d2, d3)]:
    assert zero(gain(p, a, bb) - 4*p*(1 - p))
assert zero(gain(p, d1, m) - 3*p*(1 - p))
for _ in range(500):                                         # the bounds hold for three outcomes
    a, bb, q = rnd(3), rnd(3), R(random.randint(1, 29), 30)
    g = gain(q, a, bb)
    assert (0 < g or a == bb) and g <= lin(q)
    # equality for one p gives equality for all: the gain is 2 p (1-p) |a-b|^2
    assert g == 2*q*(1 - q)*sum((i - j)**2 for i, j in zip(a, bb))
print('ok   three outcomes')

# ------------------------------------------------------------------ section 6: discontinuity
for n in range(1, 9):
    ps = [1 - R(1, n)] + [R(1, n*2**n)]*2**n
    assert sum(ps) == 1 and H(ps) == I(R(1, n)) + log2(2)
    assert sum(abs(q - d) for q, d in zip(ps, [1] + [0]*2**n))/2 == R(1, n)
print('ok   discontinuity in total variation')

print('all checks passed')
