"""Facts on small representations of the simple Lie algebras other than SU(2) and SU(3).

The structure `Other` in Lean/EveryAlgebra.lean lists what the theorems for every gauge algebra use of these algebras. This program
computes all irreducible representations with at most 14 dimensions by Weyl's formula and checks the listed facts:

  ten_le        at least 10 generators
  four_le       a nontrivial representation has at least 4 dimensions
  complex_size  an algebra with complex representations has at least 15 generators
  small         a complex representation with at most 14 dimensions has the cubic anomaly 1 or -1, or 10 dimensions and 8 or -8
  partner       two complex representations with together at most 14 dimensions and opposite anomalies are conjugate

The cubic anomaly of SU(n) is the dimension times the sum of the cubes of the entries of (highest weight + rho), relative to the
defining representation. The other algebras have none. Algebras of a rank above 14 have no nontrivial representation with at most
14 dimensions, since their smallest ones have the dimensions n + 1, 2 n + 1, 2 n and 2 n for the types A, B, C and D.
"""
from fractions import Fraction as F

LIMIT = 14


def cartan(t, n):
    a = [[2 if i == j else 0 for j in range(n)] for i in range(n)]

    def bond(i, j, x=-1, y=-1):
        a[i][j], a[j][i] = x, y
    if t in "ABC":
        for i in range(n - 1):
            bond(i, i + 1)
        if t == "B":
            a[n - 2][n - 1] = -2
        if t == "C":
            a[n - 1][n - 2] = -2
    elif t == "D":
        for i in range(n - 2):
            bond(i, i + 1)
        bond(n - 3, n - 1)
    elif t == "E":
        for i in range(n - 2):
            bond(i, i + 1)
        bond(2, n - 1)
        if n > 6:                       # the branch is at the third node from one end
            a = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
            for i in range(n - 2):
                a[i][i + 1] = a[i + 1][i] = -1
            a[n - 4][n - 1] = a[n - 1][n - 4] = -1
    elif t == "F":
        bond(0, 1)
        bond(1, 2, -2, -1)
        bond(2, 3)
    elif t == "G":
        bond(0, 1, -1, -3)
    return a


def positive_roots(a):
    """Roots in the basis of the simple roots; a[i][j] is <alpha_i, coroot of alpha_j>."""
    n = len(a)
    simple = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    roots, layer = set(simple), list(simple)
    while layer:
        new = []
        for r in layer:
            for j in range(n):
                p, s = 0, r
                while True:             # how often alpha_j can be subtracted
                    s = tuple(x - int(k == j) for k, x in enumerate(s))
                    if s not in roots:
                        break
                    p += 1
                if p - sum(r[i] * a[i][j] for i in range(n)) > 0:
                    u = tuple(x + int(k == j) for k, x in enumerate(r))
                    if u not in roots:
                        roots.add(u)
                        new.append(u)
        layer = new
    return roots


def half_lengths(a):
    """Half the squared lengths of the simple roots, up to a common factor."""
    n = len(a)
    d = [None] * n
    d[0] = F(1)
    while None in d:
        for i in range(n):
            for j in range(n):
                if d[i] is not None and d[j] is None and a[i][j]:
                    d[j] = d[i] * F(a[j][i], a[i][j])
    return d


def dimension(labels, roots, d):
    x = F(1)
    for r in roots:
        top = sum(c * w * (m + 1) for c, w, m in zip(r, d, labels))
        x *= F(top) / sum(c * w for c, w in zip(r, d))
    assert x.denominator == 1
    return int(x)


def conjugate(t, n, m):
    if t == "A":
        return tuple(reversed(m))
    if t == "D" and n % 2:
        return m[:-2] + (m[-1], m[-2])
    if t == "E" and n == 6:
        return m[4::-1] + (m[5],)
    return m


def cubes(m):
    n = len(m) + 1
    x = [sum(m[i:]) + (n - 1 - i) for i in range(n)]
    mean = F(sum(x), n)
    return sum((F(y) - mean) ** 3 for y in x)


def main():
    algebras = [("A", n) for n in range(3, 15)] + [("B", n) for n in range(2, 15)] + [("C", n) for n in range(3, 15)] \
        + [("D", n) for n in range(4, 15)] + [("E", 6), ("E", 7), ("E", 8), ("F", 4), ("G", 2)]
    known = {("A", n): n * (n + 2) for n in range(3, 15)}
    known.update({("B", n): n * (2 * n + 1) for n in range(2, 15)})
    known.update({("C", n): n * (2 * n + 1) for n in range(3, 15)})
    known.update({("D", n): n * (2 * n - 1) for n in range(4, 15)})
    known.update({("E", 6): 78, ("E", 7): 133, ("E", 8): 248, ("F", 4): 52, ("G", 2): 14})
    faults, count = [], 0
    for t, n in algebras:
        a = cartan(t, n)
        roots, d = positive_roots(a), half_lengths(a)
        size = 2 * len(roots) + n
        if size != known[t, n]:
            faults.append((t, n, "number of generators", size))
        zero = (0,) * n
        found, layer = {}, [zero]
        while layer:                    # the dimension grows with every label
            new = set()
            for m in layer:
                for j in range(n):
                    u = tuple(x + int(k == j) for k, x in enumerate(m))
                    if u not in found and dimension(u, roots, d) <= LIMIT:
                        found[u] = dimension(u, roots, d)
                        new.add(u)
            layer = list(new)
        count += len(found)
        cplx = {m: x for m, x in found.items() if conjugate(t, n, m) != m}
        anomaly = {}
        for m, x in cplx.items():
            if t == "A":
                one = (1,) + (0,) * (n - 1)
                anomaly[m] = x * cubes(m) / ((n + 1) * cubes(one))
            else:
                anomaly[m] = 0
        if size < 10:
            faults.append((t, n, "ten_le"))
        faults += [(t, n, m, "four_le") for m, x in found.items() if x < 4]
        if cplx and size < 15:
            faults.append((t, n, "complex_size"))
        faults += [(t, n, m, x, "small") for m, x in cplx.items() if not (abs(anomaly[m]) == 1 or (x == 10 and abs(anomaly[m]) == 8))]
        faults += [(t, n, m, u, "partner") for m in cplx for u in cplx
                   if cplx[m] + cplx[u] <= LIMIT and anomaly[m] + anomaly[u] == 0 and u != conjugate(t, n, m)]
        if found:
            print(t + str(n), size, "generators:", ", ".join(str(x) + ("" if m not in cplx else " (%s)" % anomaly[m])
                                                            for m, x in sorted(found.items(), key=lambda z: z[1])))
    print(len(algebras), "algebras,", count, "nontrivial representations with at most", LIMIT, "dimensions; faults:", faults)


if __name__ == "__main__":
    main()
