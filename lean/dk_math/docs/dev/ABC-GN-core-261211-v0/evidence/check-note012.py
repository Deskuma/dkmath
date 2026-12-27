"""NOTE-012. Exact integer checks independent of Lean, Python 3.10+."""
from math import gcd, lcm, prod
from itertools import product


def factors(n):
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


def check(a, b, limit=200):
    assert gcd(a, b) == 1
    c = a+b
    ns = (a, b, c)
    fs = list(map(factors, ns))
    coeff = [{p: n//p*e for p, e in f.items()} for n, f in zip(ns, fs)]
    mass = [sum(row.values()) for row in coeff]
    blocks = [gcd(*row.values()) for row in coeff]
    d = gcd(*blocks)
    J = lcm(*(g//gcd(g, n) for g, n in zip(blocks, ns)))
    mod = {p: p//gcd(p, e) for f in fs for p, e in f.items()}
    R = prod(mod)
    L = a*b*c//R
    A, B, C = blocks
    delta = gcd(c*A*B, b*A*C, a*B*C)//d
    assert delta % L == 0

    def cube(h):
        slopes = 1 + min(h*x//(J*n) for x, n in zip(mass, ns)) if J else 1
        capacity = slopes
        for row in fs:
            sizes = [1+h//mod[p] for p in row]
            capacity *= prod(sizes)//max(sizes, default=1)
        return (h+1)**len(mod) > (1+h*sum(mass)//d)*capacity

    def rectangle(h):
        # Zero means that no channel in this block has a full-width pivot.
        for piv in product(*(list(f)+[0] for f in fs)):
            w = {p: h if p in piv else min(h, m-1) for p, m in mod.items()}
            costs = [sum(v*w[p] for p, v in t.items()) for t in coeff]
            pin = any(n == 1 or q < J*n or all(w[p] < mod[p] for p in f)
                      for q, n, f in zip(costs, ns, fs))
            if pin and prod(1+x for x in w.values()) > 1+sum(costs)//d:
                return w

    pair = min(max(v, w)//gcd(v, w) for i, row in enumerate(coeff)
               for v in row.values() for other in coeff[i+1:] for w in other.values())
    search = range(1, limit+1)
    first = lambda f: next((h for h in search if f(h)), None)
    rect = first(rectangle)
    print(ns, 'R', R, 'nu', delta//L, 'J', J, 'pair', pair,
          'cube', first(cube), 'rectangle', rect, rectangle(rect) if rect else '-')


if __name__ == '__main__':
    print('Search cap 200. None means no certificate within the search.')
    for x, y in [(1, 8), (1, 80), (1, 2400), (5, 27), (3, 125),
                 (9, 6241), (1, 4095), (1, 4374), (2, 3), (1, 108)]:
        check(x, y)

    # W=144*9, relaxed point (2,270,272). Compute exact bounded shift sets.
    for H in (8, 9):
        shifts = [{(k*v-u)//n for v in range(-H, H+1) if (k*v-u) % n == 0}
                  for n, k, u in [(5, 1, 2), (27, 27, 270), (32, 80, 272)]]
        print('5+27 H', H, 'shifts', [sorted(s) for s in shifts],
              'intersection', sorted(set.intersection(*shifts)))

    for a, b, xi in [(2, 3, {2: 1, 3: -1}), (3, 1, {2: 1, 3: 4}),
                     (1, 80, {2: 3, 3: 4, 5: -3}),
                     (544, 81, {17: 27, 3: -8}), (960, 1, {5: 31, 31: 96})]:
        c = a+b
        deriv = lambda n: sum(n//p*e*xi.get(p, 0) for p, e in factors(n).items())
        u, v = deriv(a), deriv(b)
        assert u+v == deriv(c) and a*v != b*u
        G = a*a + 3*a*b + 3*b*b
        fresh = {p: e for p, e in factors(G).items() if a*b*c % p}
        g = gcd(*(G//p*e for p, e in fresh.items()))
        res = (2*a+3*b)*u + (3*a+6*b)*v - deriv(G)
        print((a, b, c), 'R', prod(factors(a*b*c)), 'G', G, factors(G),
              'fresh gcd', g, 'residual', res, 'index', g//gcd(g, res))
