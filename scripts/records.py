#!/usr/bin/env python3
"""Exhaustive small-clock check with a dense Fock product and sparse-row formula.

No inverse is taken in a cofactor test. Conflicting pins make some exact
traces zero. We keep these records when summing the response numerator.
"""
from itertools import product
import math
import numpy as np


def close(a, b, tol=2e-10):
    if not math.isclose(a, b, abs_tol=tol, rel_tol=tol):
        raise ValueError((a, b))


def mode(V, j):
    a = np.zeros((1 << V, 1 << V))
    for k in range(1 << V):
        if k & (1 << j):
            a[k ^ (1 << j), k] = (-1)**((k % (1 << j)).bit_count())
    return a


def difference(V, rows):
    """Antiperiodic finite difference with individual replaced rows."""
    n = len(rows)
    shift = np.diag(np.ones(n-1), 1)
    shift[-1, 0] = -1
    mat = np.kron(np.eye(n)-shift, np.eye(V))
    tangent = np.zeros_like(mat)
    for k, (x, y, a, b, db) in enumerate(rows):
        r, col = V*k+y, V*k+x
        mat[r, :] *= a
        mat[r, col] += b
        tangent[r, col] = db
    return mat, tangent


def adj(M, row, col):
    return (-1)**(row+col) * np.linalg.det(
        np.delete(np.delete(M, col, axis=0), row, axis=1))


def clocks(V, n, t, U, mu, beta):
    f = [mode(V, x) for x in range(V)]
    eye = np.eye(1 << V)
    rate = beta*U/(2*n)
    if not 0 < rate*V < 1:
        raise ValueError("Need nonnegative weights")
    idle = (0, 0, 1., 0., 0.)
    free = []
    for x in range(V):
        y = (x+1) % V
        free.extend([(y, x, 1., beta*t/n, -t/n),
                     (x, y, 1., beta*t/n, t/n)])
    free.extend((x, x, 1., beta*(mu+U/2)/n, 0.) for x in range(V))
    words = [free] + [[(x, x, 1.-bit, 2.*bit-1, 0.)]+[idle]*(len(free)-1)
                      for x in range(V) for bit in (0, 1)]
    weight = [1.-rate*V]+[rate]*(2*V)
    one, dot = [], []
    for word in words:
        A, dA = eye, np.zeros_like(eye)
        for x, y, a, b, db in word:
            op = f[x].T @ f[y]
            m = a*eye+b*op
            A, dA = A @ m, dA @ m + db*(A @ op)
        one.append(A)
        dot.append(dA)
    x, y = 0, 2
    mark = f[x].T @ f[y]
    # Sum the record labels first, then take powers on the two-spin Fock space.
    K = np.kron
    step = sum(w*K(z, z) for w, z in zip(weight, one))
    X = weight[0]*K(dot[0], one[0])
    Y = weight[0]*K(one[0], dot[0])
    B = weight[0]*K(dot[0], dot[0])
    powers = [np.eye(4**V)]
    for _ in range(n):
        powers.append(powers[-1] @ step)
    den = np.trace(powers[n])
    num = np.trace(powers[n] @ K(mark, mark))
    mix = n*np.trace(powers[n-1] @ B) + n*sum(
        np.trace(powers[j] @ X @ powers[n-2-j] @ Y) for j in range(n-1))
    Z = G = sensitivity = opened = 0.
    singular = 0
    for rec in product(range(len(words)), repeat=n):
        rows = [idle]
        A, dA = eye, np.zeros_like(eye)
        mass = 1.
        for i in rec:
            rows.extend(words[i])
            rows.append(idle)
            A, dA = A @ one[i], dA @ one[i] + A @ dot[i]
            mass *= weight[i]
        M, tangent = difference(V, rows)
        value = np.linalg.det(M)
        # The matrix pencil is real. Its imaginary increment gives the derivative.
        vel = np.linalg.det(M+1e-12j*tangent).imag/1e-12
        close(value, np.trace(A))
        close(vel, np.trace(dA))
        if np.trace(A) == 0:
            singular += 1
        jump = adj(M, x, y)
        close(jump, np.trace(A @ mark))
        entrance = adj(M, V+x, V+y)
        Z += mass*value**2
        G += mass*jump**2
        sensitivity += mass*vel**2
        opened += mass*entrance**2
    close(Z, den)
    close(G, num)
    close(sensitivity, mix)
    if singular == 0 or not (0 < G and opened <= 2*G+1e-12):
        raise ValueError("Pin opening or singular-record check")
    print("V", V, "ticks", n, "records", len(words)**n, "singular", singular,
          "Z %.9f G02 %.9f" % (den, num/den),
          "entrance/mark %.8f" % (opened/G),
          "beta*sensitivity/(V*Z) %.12g" % (beta*mix/(V*den)))


if __name__ == "__main__":
    clocks(3, 4, .8, 1.6, -.94, .95)
    clocks(4, 3, .6, 1.2, -.71, .86)
