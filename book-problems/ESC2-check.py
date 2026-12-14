# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for ESC2.tex (do finite-dimensional ensemble spaces embed in a topological vector space?).

Everything is checked in exact arithmetic (sympy symbols and rationals).
Random rational test data come from a fixed seed. Decimals are only printed,
never compared with a tolerance. Entropies are in bits.

Run:  python3 ESC2-check.py
"""
import random
import sympy as sp

random.seed(2259)
R = sp.Rational


def zero(x):
    return sp.simplify(x) == 0


# ------------------------------------------------------------------ section 2: the book's disk
x, y = sp.symbols('x y', real=True)
one = sp.eye(2)
sx, sz = sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[1, 0], [0, -1]])
sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
rho = (one + x*sx + y*sz)/2                                  # the disk as a section of the Bloch ball, |0> = (0,1)
q_d, c2_d = 1 - rho[0, 0], rho[0, 1]**2
assert zero(q_d - (1 - y)/2) and zero(c2_d - x**2/4)
assert zero(c2_d/q_d - x**2/(2*(1 - y)))
print('ok   disk: c = |x|/2, q = (1-y)/2, g_2 = x^2/(2(1-y))')

# ------------------------------------------------------------------ section 3: entropy bounds
# With a = S(a): concavity   S(c) >= p S(a) + (1-p) S(x),
#                upper bound S(c) <= I + p S(a) + (1-p) S(x), for (x_n, c_n) and for (x, c).
p = sp.symbols('p', positive=True)
Sa, Sx, Sxn, Sc, Scn, I = sp.symbols('S_a S_x S_xn S_c S_cn I', real=True)
low = lambda c, z: c - p*Sa - (1 - p)*z                      # >= 0
upp = lambda c, z: I + p*Sa + (1 - p)*z - c                  # >= 0
diff = (1 - p)*(Sxn - Sx)
assert zero((Scn - Sc + I) - diff - (low(Scn, Sxn) + upp(Sc, Sx)))        # right inequality: sum of two terms >= 0
assert zero(diff - (Scn - Sc - I) - (upp(Scn, Sxn) + low(Sc, Sx)))        # left inequality
Ip = -(p*sp.log(p) + (1 - p)*sp.log(1 - p))/sp.log(2)
assert sp.limit(Ip/(1 - p), p, 0, '+') == 0
print('ok   entropy bounds at the boundary; I(p)/(1-p) -> 0')

# ------------------------------------------------------------------ section 4: the qubit
a1, a2, a3 = sp.symbols('a1 a2 a3', real=True)               # Bloch vector
rho = (one + a1*sx + a2*sy + a3*sz)/2
q_q = 1 - rho[0, 0]
c2_q = sp.expand(rho[0, 1]*sp.conjugate(rho[0, 1]))
assert zero(q_q - (1 - a3)/2) and zero(rho[1, 1] - q_q)
assert zero((1 - q_q)*q_q - c2_q - (1 - a1**2 - a2**2 - a3**2)/4)           # = det rho >= 0, and 0 for pure states
for trial in range(200):                                                    # dimension 3: rho = B B^T / tr, real B
    B = sp.Matrix(3, 3, [random.randint(-5, 5) for _ in range(9)])
    if B == sp.zeros(3, 3):
        continue
    r = B*B.T/(B*B.T).trace()
    q = 1 - r[0, 0]
    assert r[0, 1]**2 <= r[0, 0]*r[1, 1] <= (1 - q)*q
print('ok   c^2 <= <0|rho|0><1|rho|1> <= (1-q) q; equality for the pure states of a qubit')

# convexity of c^k/q^(k-1)
c, q, k, s = sp.symbols('c q k s', positive=True)
g = c**k/q**(k - 1)
H = sp.hessian(g, (c, q))
H0 = k*(k - 1)*c**(k - 2)/q**(k + 1)*sp.Matrix([[q**2, -c*q], [-c*q, c**2]])
assert all(zero(sp.powsimp(sp.expand((H - H0)[i]), force=True)) for i in range(4))
M = sp.Matrix([[q**2, -c*q], [-c*q, c**2]])
assert zero(M.det()) and M.trace() == q**2 + c**2
assert zero(sp.powsimp(sp.expand_power_base(g.subs({c: s*c, q: s*q}, simultaneous=True), force=True), force=True)/g - s)


def gk(kk, cc, qq):
    return R(0) if qq == 0 else cc**kk/qq**(kk - 1)


def rnd_bloch():
    while True:
        v = [R(random.randint(-12, 12), 12) for _ in range(3)]
        if sum(t*t for t in v) <= 1:
            return v


def rnd_state():                                             # real section: c = |x|/2 is rational
    while True:
        v = [R(random.randint(-12, 12), 12) for _ in range(2)]
        if v[0]**2 + v[1]**2 <= 1:
            return v


for trial in range(400):
    u, v = rnd_state(), rnd_state()
    if trial % 10 == 0:
        u = [R(0), R(1)]                                     # the state |0>
    lam = R(random.randint(0, 12), 12)
    w = [lam*u[i] + (1 - lam)*v[i] for i in range(2)]
    for kk in (2, 3, 4, 5):
        f = lambda t: gk(kk, abs(t[0])/2, (1 - t[1])/2)
        assert f(w) <= lam*f(u) + (1 - lam)*f(v)
print('ok   g_k is convex and g_k(s rho + (1-s)|0><0|) = s g_k(rho)')

# pure states
th = sp.symbols('theta', real=True)
ket = lambda t: sp.Matrix([sp.cos(t), sp.sin(t)])
proj = lambda t: ket(t)*ket(t).T
P = proj(th)
assert zero(1 - P[0, 0] - sp.sin(th)**2) and zero(P[0, 1] - sp.cos(th)*sp.sin(th))
qs = sp.symbols('q_s', positive=True)                        # c = sqrt(q(1-q)), 0 < q < 1: write 1-q = m
m = sp.symbols('m', positive=True)
pure = ((q*m)**(k/2)/q**(k - 1))
assert zero(sp.powsimp(sp.expand_power_base(pure, force=True)/(m**(k/2)*q**(1 - k/2)), force=True) - 1)
C, Sn = sp.symbols('C Sn', positive=True)                    # |cos|, |sin|
assert zero(sp.powsimp(sp.expand_power_base((C**2)**(k/2)*(Sn**2)**(1 - k/2), force=True)/(C**k*Sn**(2 - k)), force=True) - 1)
assert zero((P[0, 1]**2/(1 - P[0, 0])) - sp.cos(th)**2)                     # k = 2
print('ok   rotated pure states: g_k = (1-q)^(k/2) q^(1-k/2) = |cos|^k |sin|^(2-k)')

# strict chain: c = q^(1-1/k')/2
k2 = sp.symbols('kprime', positive=True)
cc = q**(1 - 1/k2)/2
assert zero(sp.powsimp(sp.expand_power_base(cc**k2, force=True)/q**(k2 - 1)*2**k2, force=True) - 1)
assert zero(sp.powsimp(sp.expand_power_base(cc**k, force=True)/q**(k - 1)*2**k/q**(1 - k/k2), force=True) - 1)
# allowed: c^2 = q^(2-2/k')/4 = q * q^(1-2/k')/4 <= q/4 <= q(1-q) for q <= 3/4 and k' >= 2
assert zero(sp.powsimp(cc**2/(q*q**(1 - 2/k2)/4), force=True) - 1) and R(1, 4) == 1 - R(3, 4)
for kk in (3, 4, 5):                                         # u^k <= 1 + u^k' for 2 <= k < k', on a grid
    for k1 in range(2, kk):
        assert all((R(a, 10))**k1 <= 1 + (R(a, 10))**kk for a in range(0, 60))
print("ok   on c = q^(1-1/k')/2: g_k' is constant, g_k = 2^-k q^(1-k/k')")

# not bounded around |0> for k > 2:  s = q^(k/2-1)
assert zero(sp.powsimp(q**(k/2 - 1)*m**(k/2)*q**(1 - k/2)/m**(k/2), force=True) - 1)
for a in range(2, 40):                                       # k = 4 in numbers: rational points of the circle
    t = R(1, a)
    X, Y = 2*t/(1 + t**2), (1 - t**2)/(1 + t**2)             # on the unit circle, near (0,1)
    assert X**2 + Y**2 == 1
    qq, cq = (1 - Y)/2, X/2
    ss = qq                                                  # s = q^(k/2-1) with k = 4
    mixd = [ss*X, ss*Y + (1 - ss)]
    assert gk(4, mixd[0]/2, (1 - mixd[1])/2) == (1 - qq)**2 == ss*gk(4, cq, qq)
print('ok   admixtures of weight s = q^(k/2-1) keep g_k = (1-q)^(k/2); explicit for k = 4')

# fraction of |0> in rho
sfrac = q + c**2/q
assert zero((c/sfrac)**2 - (q/sfrac)*(1 - q/sfrac))          # sigma with (c,q)/s is on the surface of the ball
assert zero((1 - sfrac) - (1 - q - c**2/q))
for trial in range(200):
    v = rnd_bloch()
    qv, c2 = (1 - v[2])/2, (v[0]**2 + v[1]**2)/4
    if qv == 0:
        continue
    sv = qv + c2/qv
    sig = [v[0]/sv, v[1]/sv, (v[2] - (1 - sv))/sv]           # rho = s sigma + (1-s)|0><0|
    assert sum(t*t for t in sig) == 1 and 0 < sv <= 1
    smaller = sv*R(9, 10)                                    # a smaller s gives a point outside the ball
    out = [v[0]/smaller, v[1]/smaller, (v[2] - (1 - smaller))/smaller]
    assert sum(t*t for t in out) > 1
print('ok   fraction of |0> in rho = 1 - q - g_2(rho)')

# the rotated state as a fixed affine combination
co, si = sp.cos(th), sp.sin(th)
comb = (co**2 - co*si)*proj(0) + (si**2 - co*si)*proj(sp.pi/2) + 2*co*si*proj(sp.pi/4)
assert (comb - P).applyfunc(sp.simplify) == sp.zeros(2, 2)
assert zero(co**2 - co*si + si**2 - co*si + 2*co*si - 1)
print('ok   |theta><theta| as an affine combination of three fixed states')

# table: every printed value is the correct rounding
deg = sp.pi/180


def rounded(value, text):
    """text is value rounded to the digits shown."""
    if 'e' in text:
        mant, ex = text.split('e')
    else:
        mant, ex = text, '0'
    digits = len(mant.split('.')[1]) if '.' in mant else 0
    t, half = R(mant)*R(10)**int(ex), R(1, 2)*R(10)**(int(ex) - digits)
    return bool(t - half < value) and bool(value < t + half)


table = [(10*deg, '3.02e-2', '0.96985', '3.3e1'), (deg, '3.05e-4', '0.99970', '3.3e3'),
         (deg/10, '3.05e-6', '0.999997', '3.3e5'), (deg/3600, '2.35e-11', None, '4.3e10')]
for t, tq, tg, runs in table:
    v = sp.sin(t)**2
    assert rounded(v, tq) and rounded(1/v, runs)
    if tg:
        assert rounded(sp.cos(t)**2, tg)
    print(f'     theta = {sp.N(t/deg, 5)} deg   q = {sp.N(v, 6)}   g_2 = {sp.N(1 - v, 14)}   1/q = {sp.N(1/v, 5)}')
print('ok   table of rotated states')

# ------------------------------------------------------------------ section 5: the open triangle
t = sp.symbols('t', positive=True)
assert zero((t)**2/(t**2) - 1) and zero((1 - t - t**2) + t + t**2 - 1)
assert bool((1 - t - t**2).subs(t, R(1, 2)) > 0)
for trial in range(300):                                     # (F1) for x_2^2/x_3, also with delta_1 as a component
    pts = []
    for _ in range(2):
        w = [random.randint(1, 30) for _ in range(3)]
        pts.append([R(a, sum(w)) for a in w])
    if trial % 5 == 0:
        pts[0] = [R(1), R(0), R(0)]
    f = lambda z: R(0) if z[2] == 0 else z[1]**2/z[2]
    lam = R(random.randint(0, 20), 20)
    w = [lam*pts[0][i] + (1 - lam)*pts[1][i] for i in range(3)]
    assert f(w) <= lam*f(pts[0]) + (1 - lam)*f(pts[1])
print('ok   open triangle with one corner: x_2^2/x_3 = 1 on (1-t-t^2, t, t^2), and it is convex')

print('all checks passed')
