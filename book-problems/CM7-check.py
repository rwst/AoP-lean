# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for CM7.tex (Liouville's theorem in position and velocity).

Notation of the note: mu = |d_{v^i} p_j| is the number of states per unit of
position-velocity volume, a^i the acceleration as a function of (x, v, t), and
the theorem is   d_t mu + mu * d_{v^i} a^i = 0   along every motion.

Run:  python3 CM7-check.py
"""
import sympy as sp
from sympy import symbols, Function, Matrix, diff, simplify, sqrt, exp, log, zeros

t = symbols('t', real=True)


def kinematics(L, xs, vs):
    """Return (W, a, mu): W_ij = d_{v^i} p_j, the acceleration, and mu = det W."""
    n = len(xs)
    p = [diff(L, v) for v in vs]
    W = Matrix(n, n, lambda i, j: diff(p[j], vs[i]))
    rhs = Matrix([diff(L, xs[i]) - sum(diff(p[i], xs[j])*vs[j] for j in range(n))
                  - diff(p[i], t) for i in range(n)])
    a = W.LUsolve(rhs)
    return W, a, W.det()


def dt(f, xs, vs, a):
    """Derivative along the motion."""
    return (diff(f, t) + sum(diff(f, xs[i])*vs[i] for i in range(len(xs)))
            + sum(diff(f, vs[i])*a[i] for i in range(len(xs))))


def divv(a, vs):
    return sum(diff(a[i], vs[i]) for i in range(len(vs)))


def liouville_defect(L, xs, vs):
    W, a, mu = kinematics(L, xs, vs)
    return simplify(dt(mu, xs, vs, a) + mu*divv(a, vs))


# ------------------------------------------------------------------ generic Lagrangians
x, v = symbols('x v', real=True)
L1 = Function('L')(t, x, v)
assert liouville_defect(L1, [x], [v]) == 0
print('ok   generic Lagrangian, one degree of freedom')

x1, x2, v1, v2 = symbols('x1 x2 v1 v2', real=True)
L2 = Function('L')(t, x1, x2, v1, v2)
assert liouville_defect(L2, [x1, x2], [v1, v2]) == 0
print('ok   generic Lagrangian, two degrees of freedom')

# matrix form:  d_t W_ik + (W_ij d_{v^k} a^j + W_kj d_{v^i} a^j)/2 = 0
W, a, mu = kinematics(L2, [x1, x2], [v1, v2])
vs2, xs2 = [v1, v2], [x1, x2]
for i in range(2):
    for k in range(2):
        e = dt(W[i, k], xs2, vs2, a) + sum(W[i, j]*diff(a[j], vs2[k])
                                           + W[k, j]*diff(a[j], vs2[i]) for j in range(2))/2
        assert simplify(e) == 0
print('ok   matrix form of the theorem, two degrees of freedom')

# ------------------------------------------------------------------ the book's cases
m, b, qc, c, k, v0 = symbols('m b qc c k v0', positive=True)

# free particle with an arbitrary Lagrangian L = f(v)
f = Function('f')(v)
W, a, mu = kinematics(f, [x], [v])
assert simplify(a[0]) == 0 and simplify(mu - diff(f, v, 2)) == 0
print('ok   L = f(v): a = 0, mu = f\'\'(v)')

# massive particle, potential forces, polar coordinates
r, th, vr, vth = symbols('r theta v_r v_theta', real=True)
Ar = Function('A_r')(t, r, th)
Ath = Function('A_theta')(t, r, th)
V = Function('V')(t, r, th)
Lp = m*(vr**2 + r**2*vth**2)/2 + qc*(Ar*vr + Ath*vth) - V
W, a, mu = kinematics(Lp, [r, th], [vr, vth])
assert simplify(mu - m**2*r**2) == 0
assert simplify(divv(a, [vr, vth]) + 2*vr/r) == 0
assert liouville_defect(Lp, [r, th], [vr, vth]) == 0
print('ok   polar coordinates with fields: mu = m^2 r^2, div_v a = -2 v_r / r')

# general metric in two dimensions: mu = m^2 |g|, div_v a = -v^k d_k ln|g|,
# and the matrix form is the compatibility of g with its Christoffel symbols
g11, g12, g22 = [Function(n_)(x1, x2) for n_ in ('g11', 'g12', 'g22')]
Lg = m*(g11*v1**2 + 2*g12*v1*v2 + g22*v2**2)/2
W, a, mu = kinematics(Lg, xs2, vs2)
detg = g11*g22 - g12**2
assert simplify(mu - m**2*detg) == 0
assert simplify(divv(a, vs2) + (v1*diff(detg, x1) + v2*diff(detg, x2))/detg) == 0
print('ok   general metric: mu = m^2 |g|, div_v a = -v^k d_k ln|g|')

# linear drag, the book's Lagrangian
Ld = m*v**2*exp(b*t/m)/2
W, a, mu = kinematics(Ld, [x], [v])
assert simplify(a[0] + b*v/m) == 0 and simplify(mu - m*exp(b*t/m)) == 0
assert simplify(divv(a, [v]) + b/m) == 0
print('ok   linear drag: a = -(b/m) v, mu = m exp(bt/m), div_v a = -b/m')

# linear drag, a second Lagrangian with the same kinematics
vp = symbols('v', positive=True)
Lh = m*v0*(vp*log(vp/v0) - vp) - b*v0*x
W, a, mu2 = kinematics(Lh, [x], [vp])
assert simplify(a[0] + b*vp/m) == 0 and simplify(mu2 - m*v0/vp) == 0
ratio = mu2/(m*exp(b*t/m))
assert simplify(dt(ratio, [x], [vp], a)) == 0
print('ok   linear drag, second Lagrangian: mu = m v0 / v, ratio of the two is a constant of motion')

# quadratic drag for v > 0
Lq = m*vp**2*exp(2*k*x)/2
W, a, mu = kinematics(Lq, [x], [vp])
assert simplify(a[0] + k*vp**2) == 0 and simplify(mu - m*exp(2*k*x)) == 0
print('ok   quadratic drag (v > 0): a = -k v^2, mu = m exp(2kx)')

# relativistic particle in three dimensions
xs3 = symbols('x1:4', real=True)
vs3 = symbols('v1:4', real=True)
E = [Function('E%d' % i)(t, *xs3) for i in (1, 2, 3)]          # electric field
A = [Function('A%d' % i)(t, *xs3) for i in (1, 2, 3)]
phi = Function('phi')(t, *xs3)
vsq = sum(w**2 for w in vs3)
gam = 1/sqrt(1 - vsq/c**2)
Lr = -m*c**2/gam + qc*sum(A[i]*vs3[i] for i in range(3)) - qc*phi
W, a, mu = kinematics(Lr, list(xs3), list(vs3))
assert simplify(mu - m**3*gam**5) == 0
Efield = [-diff(phi, xs3[i]) - diff(A[i], t) for i in range(3)]
target = -5*qc*sum(Efield[i]*vs3[i] for i in range(3))/(m*gam*c**2)
num = {c: 3, m: 2, qc: 5, vs3[0]: sp.Rational(1, 2), vs3[1]: sp.Rational(-2, 3), vs3[2]: sp.Rational(3, 4)}
assert simplify((divv(a, vs3) - target).subs(num)) == 0
print('ok   relativistic particle: mu = m^3 gamma^5, div_v a = -5 q E.v /(m gamma c^2)')

# gamma^5 is the Jacobian between v^i and u^i = gamma v^i
us = [gam*w for w in vs3]
Jac = Matrix(3, 3, lambda i, j: diff(us[i], vs3[j])).det()
assert simplify(Jac - gam**5) == 0
print('ok   |d(gamma v)/dv| = gamma^5')

# extended phase space: d_s u^alpha = (q/m) F^alpha_beta u^beta has zero divergence in u
u = symbols('u0:4', real=True)
Fl = Matrix(4, 4, lambda i, j: 0 if i == j else
            (symbols('F%d%d' % (min(i, j), max(i, j)))*(1 if i < j else -1)))
eta = sp.diag(-1, 1, 1, 1)
acc = (qc/m)*(eta*Fl)*Matrix(u)
assert simplify(sum(diff(acc[i], u[i]) for i in range(4))) == 0
print('ok   extended phase space: d_{u^alpha}(F^alpha_beta u^beta) = 0')

# entropy of a distribution in kinematic variables, linear drag, Gaussian in v
sig = symbols('sigma', positive=True)
s_t = sig*exp(-b*t/m)                      # width of the velocity distribution at time t
I_v = log(s_t*sqrt(2*sp.pi*sp.E))          # -int rho log rho for a Gaussian of width s_t
assert simplify(diff(I_v, t) + b/m) == 0
print('ok   linear drag: entropy over (x, v) changes at the rate <div_v a> = -b/m')
print('all checks passed')
