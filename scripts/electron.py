#!/usr/bin/env python3
"""Independent finite Fock-space checks in an interleaved site-spin basis.

These examples test signs, dimensions and normalizations. They are outside
the asymptotic parameter window and play no role as proof inputs.
"""
from itertools import product
import math
import numpy as np
from scipy import sparse as sp
from scipy.linalg import eigh, eigvalsh
from scipy.special import logsumexp


def close(a, b, tol=3e-11):
    err = np.max(np.abs(np.asarray(a) - np.asarray(b)))
    if not np.isfinite(err) or err > tol:
        raise ValueError((err, tol))
    return err


def ladder(n, j):
    """Jordan-Wigner annihilation, site first, both spins adjacent."""
    a = sp.csr_matrix([[1.]])
    for k in range(n):
        v = np.diag([1., -1.]) if k < j else (
            np.array([[0., 1.], [0., 0.]]) if k == j else np.eye(2))
        a = sp.kron(a, v, format="csr")
    return a


def geometry(shape):
    sites = list(product(*(range(L) for L in shape)))
    for x, u in enumerate(sites):
        for i, L in enumerate(shape):
            target = list(u)
            target[i] = (target[i] + 1) % L
            yield x, sites.index(tuple(target)), i, target[i] == 0


def dense(A, ids):
    return A.tocsr()[ids][:, ids].toarray()


def curvature(e, j, d, v, beta):
    """Direct divided differences in the spectral representation."""
    e = e - e[0]
    w = np.exp(-beta * e)
    w /= w.sum()
    a = v.T @ j @ v
    close(a, -a.T)
    close(np.diag(a), 0.)
    de = e[None, :] - e[:, None]
    db = beta * np.abs(de)
    sinc = np.divide(-np.expm1(-db), db, out=np.ones_like(db), where=db != 0)
    kernel = beta * np.maximum(w[:, None], w[None, :]) * sinc
    return w @ np.diag(v.T @ d @ v) - np.sum(kernel * a**2)


def electronic(shape, nu, t, U, beta):
    n = math.prod(shape)
    L = shape[0]
    dim = 4**n
    eye = sp.eye(dim, format="csr")
    c = [ladder(2*n, j) for j in range(2*n)]
    for j, a in enumerate(c):
        for k, b in enumerate(c):
            if (a @ b + b @ a).nnz or (a @ b.T + b.T @ a - (j == k)*eye).nnz:
                raise ValueError("CAR violation")
    b = [d @ u for u, d in zip(c[::2], c[1::2])]
    numbers = [sum(a.T @ a for a in c[s::2]) for s in range(2)]
    N, D = sum(numbers), sum(a.T @ a for a in b)
    P = b[0].T @ b[1]
    J = 2*t*t/U
    mu = -U/2 + (nu-4*len(shape))*J/2
    base = -U*D - mu*N
    total, axis, seam = [], [], []
    for sigma in range(2):
        bonds = [(t*(c[2*y+sigma].T @ c[2*x+sigma]), i, last)
                 for x, y, i, last in geometry(shape)]
        total.append(sum(m for m, _, _ in bonds))
        axis.append(sum(m for m, i, _ in bonds if i == 0))
        seam.append(sum(m for m, i, last in bonds if i == 0 and last))
    H = base - sum(total) - sum(total).T
    if (H - H.T).nnz:
        raise ValueError("Non-symmetric Hamiltonian")
    close(N.diagonal().mean()/n, 1.)
    close(D.diagonal().mean()/n, .25)
    close(P.diagonal().mean(), 0.)
    single_site = 1 + 2*np.exp(beta*mu) + np.exp(beta*(U+2*mu))
    close(logsumexp(-beta*base.diagonal()), n*np.log(single_site))
    sectors = [(p, q, np.flatnonzero((numbers[0].diagonal() == p) &
                                    (numbers[1].diagonal() == q)))
               for p, q in product(range(n+1), repeat=2)]
    if sum(len(block) for _, _, block in sectors) != dim:
        raise ValueError("Missing states")
    weights, values, rotated = [], [], []
    for p, q, ids in sectors:
        h = dense(H, ids)
        e, v = eigh(h)
        angle = [dense(m, ids) for m in axis]
        cut = [dense(m, ids) for m in seam]
        w = -beta*e
        z = logsumexp(w)
        weights.append(z)
        g = np.exp(w-z) @ np.diag(v.T @ dense(P, ids) @ v)
        curvs = []
        for spin in (1, -1):
            r = angle[0]+spin*angle[1]
            d = sum(angle)+sum(angle).T
            curvs.append(curvature(e, r.T-r, d, v, beta)/(4*n))
        values.append([(p+q)/n, g] + curvs)
        rotated.append((h, angle, cut))
    logZ = logsumexp(weights)
    density, G, pair, spin = np.exp(weights-logZ) @ values

    def potential(phi, opposite=False, on_cut=False):
        spectra = []
        for h, angle, cut in rotated:
            a = phi/(2 if on_cut else 2*L)
            f = cut if on_cut else angle
            r = np.expm1(1j*a)*f[0] + np.expm1((-1j if opposite else 1j)*a)*f[1]
            field = h-r-r.T.conj()
            close(field, field.T.conj())
            spectra.append(eigvalsh(field))
        return -logsumexp(-beta*np.concatenate(spectra))/beta

    # Independent comparison of a seam twist with the distributed twist.
    for opposite in (False, True):
        close(potential(.73, opposite), potential(.73, opposite, True))
        close(potential(-.73, opposite), potential(.73, opposite))
    h = .0125
    errors = []
    for j, target in enumerate((pair, spin)):
        f1, f2 = potential(h, bool(j)), potential(2*h, bool(j))
        f0 = -logZ/beta
        fd = (32*(f1-f0)-2*(f2-f0))/(12*h**2) * (L*L/n)
        errors.append(close(fd, target, 2e-8))
    print("shape", shape, "states", dim, "density %.10f G01 %.10f" % (density, G),
          "pair %.10f opposite %.10f" % (pair, spin), "Kubo vs flux error < 2e-8")


def projected(d, L):
    """Two single-particle hops through the broken-pair sector, to order t²/U."""
    V = L**d
    edges = list(geometry((L,)*d))
    x, y, axis, _ = map(np.array, zip(*edges))
    t, U, nu = .07, 6., .19
    J = 2*t*t/U
    mu = -U/2 + (nu-4*d)*J/2
    for phi in (0., .81):
        a = (axis == 0) * phi/(2*L)
        h = sp.csr_matrix((-t*np.exp(1j*a), (y, x)), shape=(V, V))
        h = h+h.conjugate().T
        broken = sp.kron(sp.eye(V), h) + sp.kron(h, sp.eye(V))
        paired = np.arange(V)*(V+1)
        single = broken.tocsr()[:, paired]
        if single[paired].nnz:
            raise ValueError("Single hop in the paired subspace")
        effective = (-U-2*mu)*np.eye(V) - (single.conjugate().T @ single).toarray()/U
        predicted = np.zeros((V, V), complex)
        predicted[y, x] = -J*np.exp(2j*a)
        predicted += predicted.T.conj().copy()
        predicted += (2*d-nu)*J*np.eye(V)
        close(effective, predicted)
        ground = eigvalsh(effective)[0]
        close(ground, J*(-nu + 2*(1-np.cos(phi/L))))
    print("projected d", d, "L", L, "J=2t^2/U, pair angle and band minimum checked")


if __name__ == "__main__":
    for shape in ((4,), (5,), (3, 2)):
        electronic(shape, .32, .5, 3.25, 1.7)
    for d, L in product((2, 3), (4, 5)):
        projected(d, L)
