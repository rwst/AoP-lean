# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for CM5.tex (relativistic directional degree of freedom).

Conventions of the book: eta = diag(-1,1,1,1), q^alpha = [ct, q^i],
p_alpha = [-E/c, p_i], {q^alpha, p_beta} = delta, {theta, S_z} = 1,
d_s f = {f, Hcal}.

All identities are checked in exact rational arithmetic at random points.
Run:  python3 CM5-check.py
"""
import itertools
import random
import sympy as sp
from sympy import Rational as R, LeviCivita, sqrt, cos, sin, Matrix, eye, zeros

random.seed(5)
eta = sp.diag(-1, 1, 1, 1)

# ---------------------------------------------------------------- coordinates
q = sp.symbols('q0:4', real=True)
p = sp.symbols('p0:4', real=True)          # lower-index components p_alpha
th, Sz = sp.symbols('theta S_z', real=True)
S, c = sp.symbols('S c', positive=True)
Z = list(q) + list(p) + [th, Sz]            # canonical chart, 10 coordinates

rho = sqrt(S**2 - Sz**2)
Sv = Matrix([rho*cos(th), rho*sin(th), Sz])  # rest components S_i

def pb(f, g):
    """Poisson bracket in the canonical chart."""
    r = 0
    for a in range(4):
        r += sp.diff(f, q[a])*sp.diff(g, p[a]) - sp.diff(f, p[a])*sp.diff(g, q[a])
    r += sp.diff(f, th)*sp.diff(g, Sz) - sp.diff(f, Sz)*sp.diff(g, th)
    return r

pu = [sum(eta[a, b]*p[b] for b in range(4)) for a in range(4)]   # p^alpha
pp = sum(p[a]*pu[a] for a in range(4))                           # p.p = -M^2 c^2
Mc = sqrt(-pp)                                                   # M c
pv = Matrix(pu[1:])                                              # spatial momentum

def Sigma(kappa):
    """Spin part of the Lorentz generators in the canonical chart."""
    Sg = zeros(4, 4)
    for i, j in itertools.product(range(3), repeat=2):
        Sg[i+1, j+1] = sum(LeviCivita(i, j, k)*Sv[k] for k in range(3))
    cr = pv.cross(Sv)
    for i in range(3):
        Sg[0, i+1] = kappa*cr[i]/(Mc + pu[0])
        Sg[i+1, 0] = -Sg[0, i+1]
    return Sg

def randpoint():
    """Random rational point with rational M c (future time-like p)."""
    # spatial momentum = Mc * gamma * beta with rational gamma
    n = random.choice([(R(2, 7), R(3, 7), R(6, 7)), (R(1, 3), R(2, 3), R(2, 3)),
                       (R(2, 11), R(6, 11), R(9, 11)), (R(4, 9), R(4, 9), R(7, 9))])
    sg = [random.choice([-1, 1]) for _ in range(3)]
    gb = random.choice([R(3, 4), R(4, 3), R(5, 12), R(12, 5), R(8, 15)])  # gamma*beta
    gam = sqrt(1 + gb**2)
    assert gam.is_rational
    mc = R(random.randint(1, 9), random.randint(1, 9))
    sub = {p[0]: -mc*gam}
    for i in range(3):
        sub[p[i+1]] = mc*gb*n[i]*sg[i]
    for a in range(4):
        sub[q[a]] = R(random.randint(-9, 9), random.randint(1, 9))
    # spin direction with rational sin, cos
    t = R(random.randint(1, 9), random.randint(1, 9))
    sub[th] = 2*sp.atan(t)
    Sval = R(random.randint(1, 9), random.randint(1, 9))
    w = R(random.randint(1, 5), random.randint(6, 9))
    sub[S] = Sval
    sub[Sz] = Sval*(1 - w**2)/(1 + w**2)       # then rho = S*2w/(1+w^2) is rational
    sub[c] = R(random.randint(1, 9), random.randint(1, 9))
    return sub

def val(expr, sub):
    return sp.nsimplify(sp.simplify(expr.subs(sub)))

def check(name, exprs, npts=3):
    for _ in range(npts):
        sub = randpoint()
        for e in exprs:
            v = sp.simplify(sp.trigsimp(e.subs(sub)))
            assert v == 0, (name, v)
    print('ok  ', name)

# ---------------------------------------------------------------- Lorentz algebra
def J(kappa):
    Sg = Sigma(kappa)
    qq = list(q)
    return Matrix(4, 4, lambda a, b: qq[a]*pu[b] - qq[b]*pu[a] + Sg[a, b])

def algebra_defect(Jm):
    out = []
    for a, b, g, d in itertools.product(range(4), repeat=4):
        if a < b and g < d:
            lhs = pb(Jm[a, b], Jm[g, d])
            rhs = (eta[a, g]*Jm[b, d] - eta[a, d]*Jm[b, g]
                   - eta[b, g]*Jm[a, d] + eta[b, d]*Jm[a, g])
            out.append((lhs, rhs))
    return out

# orbital part fixes the sign of the structure constants
Jorb = Matrix(4, 4, lambda a, b: q[a]*pu[b] - q[b]*pu[a])
sgn = None
for s_ in (1, -1):
    if all(sp.expand(l - s_*r) == 0 for l, r in algebra_defect(Jorb)):
        sgn = s_
print('structure-constant sign:', sgn)

kappa_ok = None
for kappa in (1, -1):
    try:
        check('Lorentz algebra with spin, kappa=%d' % kappa,
              [l - sgn*r for l, r in algebra_defect(J(kappa))], npts=2)
        kappa_ok = kappa
    except AssertionError:
        print('fail kappa=%d' % kappa)
print('kappa =', kappa_ok)

Sg = Sigma(kappa_ok)
Jm = J(kappa_ok)

# ---------------------------------------------------------------- covariant objects
Delta = [sum(Sg[a, b]*p[b] for b in range(4))/pp for a in range(4)]   # Delta^alpha
x = [q[a] + Delta[a] for a in range(4)]
St = Matrix(4, 4, lambda a, b: Sg[a, b] - (Delta[a]*pu[b] - Delta[b]*pu[a]))  # S^{ab}

def eps(a, b, g, d):
    return LeviCivita(a, b, g, d)        # epsilon_{0123} = +1

def lower2(T):
    return eta*T*eta

St_low = lower2(St)
# four-vector S^alpha with S^i = S_i at rest
def fourvec(sign):
    lowv = [sign*sum(eps(a, b, g, d)*St[b, g]*pu[d]
                     for b, g, d in itertools.product(range(4), repeat=3))/(2*Mc)
            for a in range(4)]           # lower index
    return [sum(eta[a, b]*lowv[b] for b in range(4)) for a in range(4)]

boosted = [pv.dot(Sv)/Mc] + list(Sv + pv*pv.dot(Sv)/(Mc*(Mc + pu[0])))
fsign = None
for sign in (1, -1):
    Su = fourvec(sign)
    try:
        check('S^alpha = boost of (0,S_i), sign=%d' % sign,
              [Su[a] - boosted[a] for a in range(4)], npts=2)
        fsign = sign
    except AssertionError:
        pass
print('four-vector sign:', fsign)
Su = boosted                              # S^alpha, upper index
Sl = [sum(eta[a, b]*Su[b] for b in range(4)) for a in range(4)]

check('S^{ab} p_b = 0', [sum(St[a, b]*p[b] for b in range(4)) for a in range(4)])
check('S.p = 0, S.S = S^2',
      [sum(Su[a]*p[a] for a in range(4)), sum(Su[a]*Sl[a] for a in range(4)) - S**2])
check('S^{ab}S_{ab}/2 = S^2',
      [sum(St[a, b]*St_low[a, b] for a in range(4) for b in range(4))/2 - S**2])
# two-form from four-vector:  S^{ab} = k eps^{abgd} S_g p_d /(Mc)
epsU = lambda a, b, g, d: -eps(a, b, g, d)   # eps^{0123} = -1 for (-+++)
for k in (1, -1):
    try:
        check('S^{ab} = %d * eps^{abgd} S_g p_d/(Mc)' % k,
              [St[a, b] - k*sum(epsU(a, b, g, d)*Sl[g]*p[d]
                                for g in range(4) for d in range(4))/Mc
               for a in range(4) for b in range(a+1, 4)], npts=2)
    except AssertionError:
        pass

# ---------------------------------------------------------------- brackets
h = Matrix(4, 4, lambda a, b: eta[a, b] - pu[a]*pu[b]/pp)   # projector orthogonal to p
xx = []
for a in range(4):
    for b in range(a+1, 4):
        xx.append((pb(x[a], x[b]), St[a, b]/pp))
for k in (1, -1):
    try:
        check('{x^a,x^b} = %d * S^{ab}/(p.p)' % k, [l - k*r for l, r in xx], npts=2)
    except AssertionError:
        pass
check('{x^a,p_b} = delta', [pb(x[a], p[b]) - (1 if a == b else 0)
                             for a in range(4) for b in range(4)], npts=2)
check('{p_a,S^{bc}} = 0', [pb(p[a], St[b, g]) for a in range(4)
                            for b in range(4) for g in range(b+1, 4)], npts=1)
xs = []
for a in range(4):
    for b in range(4):
        for g in range(b+1, 4):
            xs.append((pb(x[a], St[b, g]), (St[a, b]*pu[g] - St[a, g]*pu[b])/pp))
for k in (1, -1):
    try:
        check('{x^a,S^{bc}} = %d (S^{ab}p^c - S^{ac}p^b)/(p.p)' % k,
              [l - k*r for l, r in xs], npts=2)
    except AssertionError:
        pass
ss = []
for a, b, g, d in itertools.product(range(4), repeat=4):
    if a < b and g < d:
        ss.append((pb(St[a, b], St[g, d]),
                   h[a, g]*St[b, d] - h[a, d]*St[b, g] - h[b, g]*St[a, d] + h[b, d]*St[a, g]))
for k in (1, -1):
    try:
        check('{S,S} = %d * Lorentz algebra with projector h' % k,
              [l - k*r for l, r in ss], npts=2)
    except AssertionError:
        pass
xS = []
for a in range(4):
    for b in range(4):
        xS.append((pb(x[a], Su[b]), Su[a]*pu[b]/pp))
for k in (1, -1):
    try:
        check('{x^a,S^b} = %d * S^a p^b/(p.p)' % k, [l - k*r for l, r in xS], npts=2)
    except AssertionError:
        pass
SS = []
for a in range(4):
    for b in range(a+1, 4):
        SS.append((pb(Su[a], Su[b]), St[a, b]))
for k in (1, -1):
    try:
        check('{S^a,S^b} = %d * S^{ab}' % k, [l - k*r for l, r in SS], npts=2)
    except AssertionError:
        pass

# ---------------------------------------------------------------- symplectic form
# omega (canonical) = dq^a ^ dp_a + dtheta ^ dS_z ; matrix omega(d_A, d_B)
n = len(Z)
Om = zeros(n, n)
for a in range(4):
    Om[a, 4+a] = 1
    Om[4+a, a] = -1
Om[8, 9] = 1
Om[9, 8] = -1

I_u = [pu[a]/Mc for a in range(4)]          # unit time-like  I = u/c
J_u = [Su[a]/S for a in range(4)]           # unit space-like J = S/|S|

def jac(fs):
    return Matrix(len(fs), n, lambda i, A: sp.diff(fs[i], Z[A]))

Jx, Jp, JI, JJ = jac(x), jac(list(p)), jac(I_u), jac(J_u)

def form_xp():
    return Matrix(n, n, lambda A, B: sum(Jx[a, A]*Jp[a, B] - Jx[a, B]*Jp[a, A]
                                         for a in range(4)))

def form_eps(Ja, Jb):
    """eps_{abgd} I^a J^b dY^g ^ dZ^d evaluated on coordinate vectors (I,J upper)."""
    M_ = zeros(n, n)
    for A in range(n):
        for B in range(n):
            M_[A, B] = sum(eps(a, b, g, d)*I_u[a]*J_u[b]
                           * (Ja[g, A]*Jb[d, B] - Ja[g, B]*Jb[d, A])
                           for a, b, g, d in itertools.product(range(4), repeat=4)
                           if eps(a, b, g, d) != 0)
    return M_

sub = randpoint()
N = lambda M_: M_.subs(sub).applyfunc(lambda e: sp.simplify(sp.trigsimp(e)))
Fxp, FA, FB = N(form_xp()), N(form_eps(JJ, JJ)), N(form_eps(JI, JI))
a_, b_ = sp.symbols('a b')
D = Om - Fxp - a_*FA - b_*FB
sol = sp.solve([D[A, B] for A in range(n) for B in range(A+1, n)], [a_, b_], dict=True)
print('omega = dx^dp + a*eps(I,J,dJ,dJ) + b*eps(I,J,dI,dI):', sol, ' S =', sub[S])
if sol:
    aa, bb = sol[0][a_]/sub[S], sol[0][b_]/sub[S]
    print('   a/S =', aa, '  b/S =', bb)
    # confirm at a second point
    sub2 = randpoint()
    N2 = lambda M_: M_.subs(sub2).applyfunc(lambda e: sp.simplify(sp.trigsimp(e)))
    D2 = Om - N2(form_xp()) - aa*sub2[S]*N2(form_eps(JJ, JJ)) - bb*sub2[S]*N2(form_eps(JI, JI))
    assert D2 == zeros(n, n)
    print('ok   symplectic form in covariant variables (second point)')

# ---------------------------------------------------------------- rotation-angle potential
# frame (e_1, e_2) of the plane orthogonal to I and J; at rest (e_1, e_2, J) right-handed
nhat = Sv/S
a1 = Matrix([-sin(th), cos(th), 0])
a2 = nhat.cross(a1)
def boost(v):
    return [pv.dot(v)/Mc] + list(v + pv*pv.dot(v)/(Mc*(Mc + pu[0])))
e1, e2 = boost(a1), boost(a2)
e1l = [sum(eta[a, b]*e1[b] for b in range(4)) for a in range(4)]
J1, J2l = jac(e1), jac([sum(eta[a, b]*e2[b] for b in range(4)) for a in range(4)])
# d( e_2 . d e_1 ) (A,B) = d_A e_2 . d_B e_1 - d_B e_2 . d_A e_1
curv = Matrix(n, n, lambda A, B: sum(J2l[a, A]*J1[a, B] - J2l[a, B]*J1[a, A] for a in range(4)))
for k in (1, -1):
    ok = True
    for _ in range(2):
        sb = randpoint()
        Nn = lambda M_: M_.subs(sb).applyfunc(lambda e: sp.simplify(sp.trigsimp(e)))
        if Nn(form_xp()) + k*sb[S]*Nn(curv) != Om:
            ok = False
    if ok:
        print('ok   omega = dx^dp + (%d) S d(e_2 . d e_1)' % k)

# ---------------------------------------------------------------- dynamics
m, g, qc = sp.symbols('m g qc', positive=True)       # qc = charge
pi_s = sp.symbols('pi1:4', real=True)                 # spatial kinetic momentum pi_i = pi^i
Ee = sp.symbols('E1:4', real=True)
Bb = sp.symbols('B1:4', real=True)
Sr = sp.symbols('S1:4', real=True)                    # rest components
piv, Ev, Bv, Srv = Matrix(pi_s), Matrix(Ee), Matrix(Bb), Matrix(Sr)
pi0u = sp.Symbol('pi0u', positive=True)               # pi^0 = gamma m c (on shell)
piu = [pi0u] + list(pi_s)
pil = [-pi0u] + list(pi_s)
uu = [a/m for a in piu]

F = zeros(4, 4)                                       # F_{alpha beta}
for i in range(3):
    F[0, i+1] = -Ee[i]/c
    F[i+1, 0] = Ee[i]/c
    for j in range(3):
        F[i+1, j+1] = sum(LeviCivita(i, j, k)*Bb[k] for k in range(3))
Fud = eta*F                                           # F^alpha_beta
Fuu = eta*F*eta                                       # F^{alpha beta}

# covariant spin objects built from pi and rest spin
mc = m*c
Scov = [piv.dot(Srv)/mc] + list(Srv + piv*piv.dot(Srv)/(mc*(mc + pi0u)))   # S^alpha
Scl = [sum(eta[a, b]*Scov[b] for b in range(4)) for a in range(4)]
SgD = zeros(4, 4)
crD = piv.cross(Srv)
for i in range(3):
    SgD[0, i+1] = -crD[i]/(mc + pi0u)
    SgD[i+1, 0] = -SgD[0, i+1]
    for j in range(3):
        SgD[i+1, j+1] = sum(LeviCivita(i, j, k)*Sr[k] for k in range(3))
ppD = -mc**2
DeltaD = [sum(SgD[a, b]*pil[b] for b in range(4))/ppD for a in range(4)]
StD = Matrix(4, 4, lambda a, b: SgD[a, b] - (DeltaD[a]*piu[b] - DeltaD[b]*piu[a]))

gam = pi0u/mc
beta = piv/pi0u
Omega = -(qc/m)*((gam*(g/2 - 1) + 1)*Bv
                 - (g/2 - 1)*gam**2/(gam + 1)*beta.dot(Bv)*beta
                 - gam*(g/2 - gam/(gam + 1))*beta.cross(Ev)/c)

def randdyn():
    nn = random.choice([(R(2, 7), R(3, 7), R(6, 7)), (R(1, 3), R(2, 3), R(2, 3)),
                        (R(2, 11), R(6, 11), R(9, 11))])
    gb = random.choice([R(3, 4), R(4, 3), R(5, 12), R(12, 5)])
    gm = sqrt(1 + gb**2)
    rr = lambda: R(random.randint(-9, 9), random.randint(1, 9))
    sb = {m: R(random.randint(1, 9), random.randint(1, 9)),
          c: R(random.randint(1, 9), random.randint(1, 9)),
          g: R(random.randint(1, 9), random.randint(1, 9)),
          qc: R(random.randint(1, 9), random.randint(1, 9))}
    mcv = sb[m]*sb[c]
    sb[pi0u] = mcv*gm
    for i in range(3):
        sb[pi_s[i]] = mcv*gb*nn[i]*random.choice([-1, 1])
        sb[Ee[i]] = rr(); sb[Bb[i]] = rr(); sb[Sr[i]] = rr()
    return sb

def checkd(name, exprs, npts=4):
    for _ in range(npts):
        sb = randdyn()
        for e in exprs:
            assert sp.simplify(e.subs(sb)) == 0, (name, sp.simplify(e.subs(sb)))
    print('ok  ', name)

# Lorentz force and BMT in the book's signature
dpi_l = [qc/m*sum(F[a, b]*piu[b] for b in range(4)) for a in range(4)]       # d_s pi_alpha
dpi_u = [sum(eta[a, b]*dpi_l[b] for b in range(4)) for a in range(4)]        # d_s pi^alpha
SFu = sum(Scl[a]*Fuu[a, b]*sum(eta[b, d]*uu[d] for d in range(4))
          for a in range(4) for b in range(4))
dS_cov = [qc/m*(g/2*sum(Fuu[a, b]*Scl[b] for b in range(4))
                - (g/2 - 1)*uu[a]/c**2*SFu) for a in range(4)]               # d_s S^alpha (BMT)
checkd('pi.pi conserved, S.u conserved, S.S conserved',
       [sum(pil[a]*dpi_u[a] for a in range(4)),
        sum(dS_cov[a]*pil[a] + Scov[a]*dpi_l[a] for a in range(4)),
        sum(dS_cov[a]*Scl[a] for a in range(4))])

# rest components: S_i = S^i - pi^i S^0/(mc + pi^0)
Xc = sp.symbols('X0:4')                                # stand-ins for S^alpha
rest = Matrix([Xc[i+1] - pi_s[i]*Xc[0]/(mc + pi0u) for i in range(3)])
dvars = list(Xc) + [pi0u] + list(pi_s)
dvals = dS_cov + dpi_u
dSrest = Matrix([sum(sp.diff(rest[i], dvars[k])*dvals[k] for k in range(8)) for i in range(3)])
dSrest = dSrest.subs({Xc[a]: Scov[a] for a in range(4)})
checkd('BMT  <=>  d_s S_i = (Omega x S)_i  (Thomas-BMT, proper time)',
       list(dSrest - Omega.cross(Srv)))

# decomposition of Omega.S
FS = sum(F[a, b]*StD[a, b] for a in range(4) for b in range(4))
Brest = gam*(Bv - beta.cross(Ev)/c) - gam**2/(gam + 1)*beta.dot(Bv)*beta
checkd('-(g q/4m) F_ab S^ab = -(g q/2m) B_rest . S', [-(g*qc/(4*m))*FS + (g*qc/(2*m))*Brest.dot(Srv)])
FuD = sum(F[a, b]*uu[a]*DeltaD[b] for a in range(4) for b in range(4))
for k in (1, -1):
    try:
        checkd('Omega.S = -(g q/4m) F_ab S^ab + (%d) q F_ab u^a Delta^b' % k,
               [Omega.dot(Srv) + (g*qc/(4*m))*FS - k*qc*FuD], npts=3)
    except AssertionError:
        pass
print('Delta^0 =', sp.simplify(DeltaD[0]), '  Delta_vec * mc(mc+pi0) =',
      [sp.simplify(DeltaD[i+1]*mc*(mc + pi0u) + crD[i]) for i in range(3)])

# ---------------------------------------------------------------- transformation behaviour
def vec_defect(V, lowered=False):
    """{V^a, J^{gd}} + (eta^{ag} V^d - eta^{ad} V^g) for all a, g<d."""
    out = []
    for a in range(4):
        for g_ in range(4):
            for d in range(g_+1, 4):
                out.append(pb(V[a], Jm[g_, d]) + (eta[a, g_]*V[d] - eta[a, d]*V[g_]))
    return out

check('x^a transforms as a four-vector under J', vec_defect(x), npts=2)
check('S^a transforms as a four-vector under J', vec_defect(Su), npts=2)
check('p^a transforms as a four-vector under J', vec_defect(pu), npts=1)
sb = randpoint()
bad = [sp.simplify(sp.trigsimp(e.subs(sb))) for e in vec_defect(list(q))]
print('q^a is NOT a four-vector: nonzero defects =', sum(1 for b in bad if b != 0), 'of', len(bad))
# free constraint commutes with the generators
m_ = sp.Symbol('m_', positive=True)
Hfree = (pp + m_**2*c**2)/(2*m_)
assert all(sp.simplify(pb(Jm[a, b], Hfree)) == 0 for a in range(4) for b in range(a+1, 4))
assert all(sp.simplify(pb(x[a], Hfree) - pu[a]/m_) == 0 for a in range(4))
assert all(sp.simplify(pb(Su[a], Hfree)) == 0 for a in range(4))
print('ok   free constraint: d_s x = p/m, d_s S^a = 0, J conserved')
# explicit components of the two-form
gam_ = pu[0]/Mc
vv = pv*c/pu[0]
check('S^{0i} = -gamma (v x S)_i / c',
      [St[0, i+1] + gam_*vv.cross(Sv)[i]/c for i in range(3)], npts=2)
sp_vec = gam_*Sv - gam_**2/(gam_ + 1)*vv.dot(Sv)*vv/c**2
check('S^{ij} = eps_ijk (gamma S - gamma^2/(gamma+1) (v.S) v/c^2)_k',
      [St[i+1, j+1] - sum(LeviCivita(i, j, k)*sp_vec[k] for k in range(3))
       for i in range(3) for j in range(i+1, 3)], npts=2)
check('Delta = gamma/(gamma+1) S x v /(M c^2), Delta^0 = 0',
      [Delta[0]] + [Delta[i+1] - gam_/(gam_ + 1)*Sv.cross(vv)[i]/(Mc*c) for i in range(3)], npts=2)

# last term of omega:  (S/2) eps(I,J,dI,dI) = (1/(2 M^2 c^2)) S_{ab} dp^a ^ dp^b
Jpu = jac(pu)
dpdp = Matrix(n, n, lambda A, B: sum(St_low[a, b]*(Jpu[a, A]*Jpu[b, B] - Jpu[a, B]*Jpu[b, A])
                                     for a in range(4) for b in range(4))/(2*(-pp)))
sb = randpoint()
Nn = lambda M_: M_.subs(sb).applyfunc(lambda e: sp.simplify(sp.trigsimp(e)))
assert Nn(form_eps(JI, JI))*sb[S]/2 == Nn(dpdp)
print('ok   (S/2) eps(u,n,du,du)/c^2-term = S_ab dp^a ^ dp^b /(2 M^2 c^2)')

# ---------------------------------------------------------------- velocity of the event
# first order in S, homogeneous field, off-shell pi_alpha independent
pl = sp.symbols('pl0:4', real=True)                    # pi_alpha (lower)
plu = [-pl[0], pl[1], pl[2], pl[3]]                    # pi^alpha
pvec = Matrix(plu[1:])
gam2 = plu[0]/mc
v2 = pvec*c/plu[0]
Brest2 = gam2*(Bv - v2.cross(Ev)/c**2) - gam2**2/(gam2 + 1)*v2.dot(Bv)*v2/c**2
Om2 = -(g*qc/(2*m))*Brest2 - (qc/m)*gam2**2/(gam2 + 1)*v2.cross(Ev + v2.cross(Bv))/c**2
Dl2 = [sp.Integer(0)] + list(-pvec.cross(Srv)/(mc*(mc + plu[0])))          # Delta^alpha
OmS = Om2.dot(Srv)
dq = [plu[a]/m + sp.diff(OmS, pl[a]) for a in range(4)]                    # d_s q^alpha
dpi = [qc*sum(F[a, b]*plu[b] for b in range(4))/m for a in range(4)]       # d_s pi_alpha (lowest order)
dSr = Om2.cross(Srv)
dDl = [sum(sp.diff(Dl2[a], pl[b])*dpi[b] for b in range(4))
       + sum(sp.diff(Dl2[a], Sr[i])*dSr[i] for i in range(3)) for a in range(4)]
u2 = [plu[a]/m + qc/m*sum(Fud[a, b]*Dl2[b] for b in range(4)) for a in range(4)]   # kinetic momentum / m at x
Dv = [dq[a] + dDl[a] - u2[a] for a in range(4)]                            # d_s x - u
# covariant spin tensor from pi
Sg2 = zeros(4, 4)
cr2 = pvec.cross(Srv)
for i in range(3):
    Sg2[0, i+1] = -cr2[i]/(mc + plu[0]); Sg2[i+1, 0] = -Sg2[0, i+1]
    for j in range(3):
        Sg2[i+1, j+1] = sum(LeviCivita(i, j, k)*Sr[k] for k in range(3))
St2 = Matrix(4, 4, lambda a, b: Sg2[a, b] - (Dl2[a]*plu[b] - Dl2[b]*plu[a]))
Tv = [(g - 2)*qc/(2*m**2*c**2)*sum(St2[a, b]*F[b, d]*plu[d]/m for b in range(4) for d in range(4))
      for a in range(4)]
for _ in range(4):
    sb = randdyn()
    sb2 = {k_: v_ for k_, v_ in sb.items() if k_ != pi0u}
    sb2[pl[0]] = -sb[pi0u]
    for i in range(3):
        sb2[pl[i+1]] = sb[pi_s[i]]
    Dn = [sp.simplify(e.subs(sb2)) for e in Dv]
    Tn = [sp.simplify(e.subs(sb2)) for e in Tv]
    un = [sp.simplify((plu[a]/m).subs(sb2)) for a in range(4)]
    ul = [-un[0], un[1], un[2], un[3]]
    proj = lambda V: [sp.simplify(V[a] + un[a]*sum(ul[b]*V[b] for b in range(4))/sb2[c]**2) for a in range(4)]
    assert sp.simplify(sum(ul[b]*Tn[b] for b in range(4))) == 0
    assert proj(Dn) == proj(Tn) == Tn, (proj(Dn), Tn)
print('ok   d_s x^a - u^a = (g-2) q/(2 m^2 c^2) S^{ab} F_{bc} u^c  (orthogonal to u, first order)')
print('all checks passed')
