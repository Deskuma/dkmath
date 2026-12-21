"""Independent finite checks for the Pascal/Core note, using only integer arithmetic."""

from math import comb, gcd


def valuation(p, n):
    assert n > 0
    h = 0
    while n % p == 0:
        n //= p
        h += 1
    return h


def carries(p, x, y):
    incoming = total = 0
    while x or y:
        x, a = divmod(x, p)
        y, b = divmod(y, p)
        incoming = int(a + b + incoming >= p)
        total += incoming
    return total


def check_rows():
    cuts = 0
    for d in range(1, 101):
        row = [comb(d, k) for k in range(d + 1)]
        content = gcd(*row[1:d])
        for p in (2, 3, 5, 7, 11):
            e = valuation(p, d)
            for k, c in enumerate(row):
                assert valuation(p, c) == carries(p, k, d - k)
                if 1 <= k <= p**e:
                    assert valuation(p, k*c) == e
            for s in range(1, 6):
                b = p**max(e+1-s, 0)
                assert (content % p**s == 0) == (d == b)
                for r in range(d+1):
                    j = next(i for i in range(r, d+1) if row[i] % p**s)
                    pos = next(i for i in range(r, d+1) if carries(p, i, d-i) < s)
                    assert pos == j
                    if r <= p**e:
                        assert j == ((r+b-1)//b)*b
                    cuts += 1
    return cuts


def check_traces():
    count = 0
    for p in (2, 3, 5, 7):
        for q in (p, p*p):
            for a in range(-6, 7):
                trace = [2, a]
                for _ in range(2, 4*p**3+1):
                    trace.append(a*trace[-1] - q*trace[-2])
                for n in range(1, 5):
                    for t in range(1, 4):
                        diff = trace[n]**(p**t) - trace[n*p**t]
                        assert diff % (p**t*q**n) == 0
                        assert (trace[n*p**t] - trace[n*p**(t-1)]) % (p**t) == 0
                        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions execute")
    print("cuts", check_rows())
    print("trace cases", check_traces())
    for d, p, s in [(18, 3, 1), (18, 3, 2), (18, 3, 3), (10, 2, 1)]:
        print(d, p**s, [k for k in range(1, d+1) if comb(d, k) % p**s])
