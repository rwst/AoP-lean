# (C) 2026 Ralf Stephan, in collaboration with Claude Code.
# Released under CC0 1.0 Universal (public-domain dedication).
# See https://creativecommons.org/publicdomain/zero/1.0/
"""Checks for QM3-op2.tex (statistical quantities and observables).

Operator inequalities are tested on random finite matrices; the examples on the
line with Gaussian and Hermite wave functions (hbar = m = g = l = 1 unless a
value is given).  This checks the formulas, not the proofs.

Run:  python3 QM3-op2-check.py
"""
import math
import numpy as np
import sympy as sp

rng = np.random.default_rng(32)
TOL = 1e-9


def cplx(*shape):
    return rng.normal(size=shape) + 1j*rng.normal(size=shape)


def density(dim, rank):
    g = cplx(dim, rank)
    r = g @ g.conj().T
    return r/np.trace(r).real


def herm(dim):
    g = cplx(dim, dim)
    return (g + g.conj().T)/2


def trace_norm(a):
    return float(np.linalg.svd(a, compute_uv=False).sum())


def mean(A, rho):
    """M_A(rho) = tr A rho A^dagger"""
    return float(np.trace(A @ rho @ A.conj().T).real)


# ------------------------------------------------------------------ Lemma on the topology
for _ in range(300):
    dim = int(rng.integers(3, 8))
    C, rho, sig = cplx(dim, dim), density(dim, dim), density(dim, int(rng.integers(1, dim + 1)))
    Cd = C.conj().T
    lam, u = np.linalg.eigh(Cd @ C)
    L = float(rng.choice(lam))*float(rng.uniform(0.5, 1.2))
    E = u[:, lam <= L] @ u[:, lam <= L].conj().T
    lhs = trace_norm(C @ rho @ Cd - C @ E @ rho @ E @ Cd)
    assert lhs <= 2*math.sqrt(mean(Cd @ C, rho)*mean(C, rho)/L)*(1 + TOL)
    assert trace_norm(C @ E @ (rho - sig) @ E @ Cd) <= L*trace_norm(rho - sig)*(1 + TOL) + TOL
    assert abs(mean(C, rho) - mean(C, sig)) <= trace_norm(C @ (rho - sig) @ Cd)*(1 + TOL)
print('ok   cut-off of C rho C^dagger at C^dagger C <= L')


# ------------------------------------------------------------------ random variables with finitely many outcomes
def povm(dim, n):
    """n effects that sum to one"""
    es = [(lambda g: g @ g.conj().T)(cplx(dim, int(rng.integers(1, dim + 1)))) for _ in range(n - 1)]
    es.append(0.1*np.eye(dim))
    w, u = np.linalg.eigh(sum(es))
    s = (u*w**-0.5) @ u.conj().T
    return [s @ e @ s for e in es]


for _ in range(300):
    dim, n = int(rng.integers(2, 6)), int(rng.integers(2, 8))
    E, lam = povm(dim, n), rng.normal(size=n)*3
    A = sum(l*e for l, e in zip(lam, E))
    psi = cplx(dim); psi /= np.linalg.norm(psi)
    p = [np.vdot(psi, e @ psi).real for e in E]
    assert abs(sum(p) - 1) < TOL
    sel = rng.random(n) < 0.6                        # partial sums, as in (A_n - A_m) psi
    part = sum((l*e for l, e, s in zip(lam, E, sel) if s), np.zeros((dim, dim)))
    assert np.linalg.norm(part @ psi)**2 <= sum(l*l*q for l, q, s in zip(lam, p, sel) if s) + TOL
    assert np.linalg.norm(A @ psi)**2 <= sum(l*l*q for l, q in zip(lam, p)) + TOL
    # equality for the distribution of the values of A
    a, u = np.linalg.eigh(A)
    assert abs((a*a*abs(u.conj().T @ psi)**2).sum() - np.linalg.norm(A @ psi)**2) < 1e-8
print('ok   ||A psi||^2 <= mean square of the outcomes, equality for the values of A')

# ------------------------------------------------------------------ the coin of the theorem on means
for _ in range(200):
    dim = int(rng.integers(2, 7))
    C, G, rho = cplx(dim, dim), herm(dim), density(dim, dim)
    Cd = C.conj().T
    K = np.linalg.norm(G, 2)*1.1
    Hp, Hm = Cd @ (K*np.eye(dim) + G) @ C, K*Cd @ C
    out = []                                         # pairs (outcome, probability)
    for H, f in ((Hp, 2.0), (Hm, -2.0)):
        e, u = np.linalg.eigh(H)
        assert e.min() > -1e-8
        out += [(f*x, 0.5*np.vdot(u[:, i], rho @ u[:, i]).real) for i, x in enumerate(e)]
    F = np.trace(G @ C @ rho @ Cd).real
    assert abs(sum(q for _, q in out) - 1) < TOL
    assert abs(sum(x*q for x, q in out) - F) < 1e-7*max(1, K*mean(C, rho))
    assert abs(sum(abs(x)*q for x, q in out) - np.trace((Hp + Hm) @ rho).real) < 1e-6*max(1, K*mean(C, rho))
    assert abs(F) <= np.linalg.norm(G, 2)*mean(C, rho)*(1 + TOL)
print('ok   coin with outcomes 2 H_+ and -2 H_- has the mean tr(G C rho C^dagger)')

# ------------------------------------------------------------------ density at a point
x = np.linspace(-14, 14, 28001)
dx = x[1] - x[0]


def hermite(n):
    h = [np.pi**-.25*np.exp(-x*x/2)]
    h.append(math.sqrt(2)*x*h[0])
    for k in range(1, n):
        h.append(math.sqrt(2/(k + 1))*x*h[k] - math.sqrt(k/(k + 1))*h[k - 1])
    return np.array(h[:n])


h = hermite(12)
assert np.allclose(h @ h.T*dx, np.eye(12), atol=1e-8)
for _ in range(100):
    r = density(12, int(rng.integers(1, 6)))
    q, u = np.linalg.eigh(r)
    psi = u.T @ h                                    # eigenstates as functions
    dens = (q[:, None]*abs(psi)**2).sum(0)
    P2 = (q*(abs(np.gradient(psi, dx, axis=1))**2).sum(1)*dx).sum()
    assert dens.max() <= math.sqrt(P2)*(1 + 1e-5)
print('ok   rho(x,x) <= E[P^2]^(1/2)/hbar')

# box [-10, 10], even modes cos(k x)/sqrt(L); H_g = P^2/2 + delta(x)
L, g = 10.0, 1.0
gauss = np.pi**-.25*np.exp(-x*x/2)*(abs(x) <= L)
second = []
for K in (50, 200, 800):
    k = (np.arange(K) + .5)*np.pi/L
    co = np.array([np.sum(np.cos(a*x)*gauss)*dx for a in k])/math.sqrt(L)
    H = np.diag(k**2/2) + g/L*np.ones((K, K))        # every even mode has the value 1/sqrt(L) at 0
    e, u = np.linalg.eigh(H)
    w = (u.T @ co)**2                                # distribution of the values of H_g
    m1, m2 = (e*w).sum(), (e*e*w).sum()
    assert e.min() > 0 and abs(w.sum() - 1) < 1e-6
    assert abs(m1 - (k**2/2*co**2).sum() - math.pi**-.5) < 1e-6
    second.append(m2)
assert [round(s, 1) for s in second] == [3.6, 12.0, 45.9] and round(math.pi**-.5, 4) == .5642
# the growth is linear in K: g^2 |psi(0)|^2 K/L
assert abs((second[2] - second[1])/600 - g*g*math.pi**-.5/L) < 1e-4
print('ok   point interaction: mean difference %.4f, mean squares %s' % (math.pi**-.5, np.round(second, 1)))

# window |x - x0| < eps: bias eps^2/6 rho'', mean square rho/(2 eps)
t, x0, eps = sp.symbols('t x0 epsilon', positive=True)
f = sp.exp(-t**2)/sp.sqrt(sp.pi)
prob = sp.integrate(f, (t, x0 - eps, x0 + eps))
ser = sp.series(prob/(2*eps), eps, 0, 4).removeO()
assert sp.simplify(ser - (f + eps**2/6*sp.diff(f, t, 2)).subs(t, x0)) == 0
assert sp.simplify(sp.limit(prob/(4*eps**2)*2*eps, eps, 0) - f.subs(t, x0)) == 0
print('ok   window: bias eps^2 rho\'\'/6, mean square rho/(2 eps)')

# ------------------------------------------------------------------ Wigner function at a point
hb = 0.7
y = np.linspace(-14, 14, 5601)
dy = y[1] - y[0]


def wave(c, z):
    H = [np.pi**-.25*np.exp(-z*z/2)]
    H.append(math.sqrt(2)*z*H[0])
    for n in range(1, len(c)):
        H.append(math.sqrt(2/(n + 1))*z*H[n] - math.sqrt(n/(n + 1))*H[n - 1])
    return sum(a*b for a, b in zip(c, H))


for _ in range(30):
    c = cplx(6); c /= np.linalg.norm(c)
    a, p = rng.uniform(-1.5, 1.5, 2)
    # W = (2 pi hb)^-1 int psi(x+s/2) conj psi(x-s/2) e^{p s/(i hb)} ds, with s = y
    W = np.sum(wave(c, a + y/2)*wave(c, a - y/2).conj()*np.exp(p*y/(1j*hb)))*dy/(2*np.pi*hb)
    Pi = np.exp(-2*p*(y - a)/(1j*hb))*wave(c, 2*a - y)
    assert abs(W - np.sum(wave(c, y).conj()*Pi)*dy/(np.pi*hb)) < 1e-7
    Pi2 = np.exp(-2*p*(y - a)/(1j*hb))*np.exp(-2*p*((2*a - y) - a)/(1j*hb))*wave(c, y)
    assert np.allclose(Pi2, wave(c, y))              # Pi^2 = 1
print('ok   W(x0,p0) = E[Pi]/(pi hbar), Pi^2 = 1')
print('all checks passed')
