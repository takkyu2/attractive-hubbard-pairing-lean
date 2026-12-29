#!/usr/bin/env python3
"""Independent rational checks for the matched intervals and exterior correction."""
from itertools import product
from sympy import Matrix, Rational, eye, zeros


def require(test):
    if not test:
        raise ArithmeticError("Exact identity failed")


def tile(H):
    # m and n here count the sites in each interval, including the last one.
    m, n = H.shape
    T = eye(m+n)
    for i in range(m+n-1):
        T[i, i+1] = -1
    T[:m, m:] = H
    T[m+n-1, :] = zeros(1, m+n)
    T[m+n-1, 0] = -1
    return T


def test(H):
    m, n = H.shape
    volume = sum(H)
    needle = sum(x != 0 for x in H) == 1
    require(volume > 0 and (volume <= 1 or needle))
    M = tile(H)
    require(M.det() == volume)
    inv = M.inv()
    for i, j in product(range(m+n), range(m+n-1)):
        if i >= m and j < m:
            # Exactly the shortage-row/excess-column block.
            require(inv[i, j] == 1/volume)
        else:
            require(abs(inv[i, j]) <= 1)
        if needle and i < m <= j:
            require(inv[i, j] == 0)


def moves():
    cases = 0
    for m, n in ((1, 1), (1, 3), (2, 2), (2, 3), (3, 2), (3, 3)):
        for bits in product(range(2), repeat=m*n):
            if not sum(bits):
                continue
            H = Matrix(m, n, bits)*Rational(1, 11)
            test(H)
            cases += 1
        for i, j in product(range(m), range(n)):
            H = zeros(m, n)
            H[i, j] = 10**12
            test(H)
            cases += 1
    # Two large links can violate the reverse bound. This is outside safeBack.
    bad = tile(8*eye(2)).inv()
    require(max(abs(a) for a in bad[:2, 2:3]) == 4)
    print("Exact matched intervals", cases, "including single large links")
    print("Control outside safeBack: reverse entry magnitude 4")


def borders():
    # The exterior block is zero throughout and cannot be used as a pivot.
    D = zeros(2)
    A = Matrix([[2, 1], [0, 3]])
    B = Matrix([[1, 2], [1, 1]])
    C = Matrix([[2, -1], [0, 1]])

    def joined(a, b, c):
        return a.row_join(b).col_join(c.row_join(D))

    M = joined(A, B, C)
    L = C*A.inv()*B
    G = M.inv()[2:, 2:]
    require(G == (D-L).inv())
    n = singular = 0
    for u, v, w in product(range(-2, 3), repeat=3):
        a = Matrix([[2, u], [0, 1]])
        b = Matrix([[1, 1], [v, 2]])
        c = Matrix([[1, w], [-1, 1]])
        new = joined(a, b, c)
        correction = (eye(2)+(L-c*a.inv()*b)*G).det()
        require(new.det()/M.det() == a.det()*correction/A.det())
        # Row and column permutations can be unrelated.
        shuffled = new.extract([2, 1, 0, 3], [1, 2, 0, 3])
        require((shuffled.det()/M.det())**2 == (a.det()*correction/A.det())**2)
        n += 1
        singular += int(new.det() == 0)
    require(0 < singular < n)
    print("Exact boundary corrections", n, "singular new matrices", singular)


if __name__ == "__main__":
    moves()
    borders()
