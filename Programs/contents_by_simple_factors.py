"""Cross-check of Lemma 3 of the supplement. For products of groups SU(n) the program lists every content with at most
16 components in which the cubic anomaly of each factor cancels, no field is equivalent to its conjugate, and no two
fields are conjugate to each other. Charges are not considered. The dimensions follow from Weyl's formula, and the
anomalies from the branching of SU(n) to SU(n-1) x U(1). The proofs do not use this program.
"""
from fractions import Fraction as Fr
from collections import Counter
import itertools

def dim(lab):
    n = len(lab) + 1
    r = Fr(1)
    for i in range(n - 1):
        for j in range(i, n - 1):
            r *= Fr(sum(lab[i:j + 1]) + j - i + 1, j - i + 1)
    return int(r)

def anomaly(lab):
    n = len(lab) + 1
    if n == 2:
        return 0
    lam = [sum(lab[i:]) for i in range(n - 1)] + [0]
    total = Fr(0)
    for mu in itertools.product(*[range(lam[i + 1], lam[i] + 1) for i in range(n - 1)]):
        d = dim([mu[i] - mu[i + 1] for i in range(n - 2)])
        h = Fr(sum(mu)) - (n - 1) * (sum(lam) - sum(mu))
        total += d * h ** 3
    return int(total / Fr((n - 1) - (n - 1) ** 3))

def representations(n, largest):
    seen = {tuple([0] * (n - 1))}
    front = list(seen)
    while front:
        x = front.pop()
        for i in range(n - 1):
            y = x[:i] + (x[i] + 1,) + x[i + 1:]
            if y not in seen and dim(y) <= largest:
                seen.add(y)
                front.append(y)
    return [(dim(l), anomaly(l), l) for l in seen]

def contents(group, largest):
    reps = [representations(n, largest) for n in group]
    fields = []
    def product(i, d, a, l):
        if i == len(group):
            c = tuple(x[::-1] for x in l)
            if c != l:
                fields.append((d, a, l, c))
            return
        for dd, aa, ll in reps[i]:
            if d * dd <= largest:
                product(i + 1, d * dd, [x * dd for x in a] + [aa * d], l + (ll,))
    product(0, 1, [], ())
    fields.sort(key=lambda t: (t[0], t[2]))
    found = []
    def extend(i, s, a, chosen, excluded):
        if chosen and not any(a):
            found.append((s, tuple(chosen)))
        for j in range(i, len(fields)):
            d, b, l, c = fields[j]
            if s + d > largest:
                break
            if l not in excluded:
                extend(j, s + d, [x + y for x, y in zip(a, b)], chosen + [l], excluded | {c})
    extend(0, 0, [0] * len(group), [], frozenset())
    return found

def name(l):
    return '(' + ','.join(str(dim(x)) + ('*' if x < x[::-1] else '') for x in l) + ')'

groups = [(3,), (4,), (5,), (6,), (7,), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (3, 3), (3, 4), (3, 5), (4, 4),
          (3, 2, 2), (4, 2, 2), (5, 2, 2), (3, 3, 2), (3, 4, 2), (3, 3, 3), (3, 2, 2, 2)]
for g in groups:
    print(' x '.join(f'SU({n})' for n in g))
    for s, c in sorted(contents(g, 16)):
        print(f'   {s:3d} components:', ' + '.join((f'{k} ' if k > 1 else '') + v for v, k in sorted(Counter(map(name, c)).items())))
