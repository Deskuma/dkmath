"""Exact defect counts by complement sums and interval unions only."""
from math import gcd, lcm, prod
from collections import defaultdict


def factor(n):
    f = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = 1
    return f


def check(a, b, w, pivot, V, bound):
    ns = (a, b, a+b)
    assert gcd(a, b) == 1
    blocks = [factor(n) for n in ns]
    coeff = {p: n//p*e for n, f in zip(ns, blocks) for p, e in f.items()}
    assert set(w) == set(coeff) and prod(w) < a+b
    d = gcd(*coeff.values())
    Q = sum(coeff[p]*w[p] for p in w)
    assert prod(x+1 for x in w.values()) == V
    gs = [gcd(*(coeff[p] for p in f)) for f in blocks]
    J = lcm(*(g//gcd(g, n) for g, n in zip(gs, ns)))
    wide = [{p for p, e in f.items() if w[p] >= p//gcd(p, e)} for f in blocks]
    assert max(map(len, wide)) <= 1
    assert any(n == 1 or not s or sum(coeff[p]*w[p] for p in f) < J*n
               for n, s, f in zip(ns, wide, blocks))
    B = {0}
    for p, width in w.items():
        if p != pivot:
            B = {x + coeff[p]*i for x in B for i in range(width+1)}
    g, h = coeff[pivot], w[pivot]
    fibres = defaultdict(list)
    for x in sorted(B):
        fibres[x % g].append(x//g)
    hull = exact = 0
    for ts in fibres.values():
        hull += h + 1 + ts[-1] - ts[0]
        exact += h + 1 + sum(min(h+1, y-x) for x, y in zip(ts, ts[1:]))
    slots = Q//d + 1
    assert exact <= hull == bound and exact < V <= slots
    if (a, b) == (1, 63):
        assert exact == 165 and V <= hull
    else:
        assert hull < V
    print(ns, 'R', prod(w), 'H', max(w.values()), 'slots', slots, 'V', V,
          'B', len(B), 'residues', len(fibres), 'hull', hull, 'S', exact,
          'outer', slots-hull, 'inner', hull-exact)


if __name__ == '__main__':
    check(1, 80, {2: 4, 5: 4, 3: 4}, 2, 125, 121)
    check(1, 2400, {2: 20, 3: 2, 5: 4, 7: 20}, 2, 6615, 6551)
    check(5, 27, {5: 3, 3: 3, 2: 3}, 3, 64, 55)
    check(3, 125, {3: 6, 5: 6, 2: 6}, 5, 343, 313)
    check(1, 4095, {3: 8, 5: 4, 7: 6, 13: 8, 2: 8}, 2, 25515, 24787)
    check(1, 4374, {2: 74, 3: 2, 5: 74, 7: 6}, 5, 118125, 118101)
    check(9, 6241, {3: 41, 79: 41, 2: 41, 5: 0}, 2, 74088, 73768)
    check(1, 63, {3: 5, 7: 4, 2: 5}, 3, 180, 181)

    # Check the constructive lift in section 3 without expanding 2**n.
    for p in (5, 7, 11, 13, 17):
        U = 2**(p-1)
        t = 1
        while (U-1) % p**(t+1) == 0:
            t += 1
        q = next(1+k*p**t for k in range(1, 10) if (1+k*p**t) % 9 == 3)
        e = 1 << p.bit_length()
        assert p**(e-1) > 2*q
        j = 0
        for s in range(t, e+1):
            modulus = p**(s+1)
            candidates = (j+i*p**(s-t) for i in range(p))
            j = next(x for x in candidates if (q*pow(U, x, modulus)-1-p**e) % modulus == 0)
        period = (p-1)*p**(e+1-t)
        n = (p-1)*j
        if n <= e:
            n += period
        assert e < n <= e+period
        assert (q*pow(2, n, modulus)-1) % modulus == p**e
        print('family p', p, 'q', q, 'e', e, 'n', n, 'period', period)
