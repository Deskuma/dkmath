#!/usr/bin/env python3
"""Exact finite checks for the reduced Sondow denominator."""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb, lcm, log
from collections import Counter


def prime_factors(a: int):
    """Yield prime factors with multiplicity."""
    p = 2
    while p * p <= a:
        while a % p == 0:
            yield p
            a //= p
        p += 1
    if a > 1:
        yield a


def denominators(n: int):
    """Compute D, E and F without constructing the integer product S."""
    H = [Fraction(0)]
    for j in range(1, 2 * n + 1):
        H.append(H[-1] + Fraction(1, j))
    harmonic_form = sum(comb(n, i) ** 2 * H[n + i] for i in range(n + 1))
    prefix = []
    subtotal = Fraction(0)
    for i in range(n):
        subtotal += 2 * comb(n, i) ** 2 * (H[n - i] - H[i])
        prefix.append(subtotal)
    coeff = Counter()
    for k in range(1, n + 1):
        weight = prefix[min(k - 1, n - k)]
        for p in prime_factors(n + k):
            coeff[p] += weight
    D = lcm(*range(1, 2 * n + 1))
    E = lcm(harmonic_form.denominator, *(v.denominator for v in coeff.values()))
    assert D % E == 0
    F = D // E
    return D, E, F


def main():
    parser = ArgumentParser()
    parser.add_argument("--max-n", type=int, default=300)
    args = parser.parse_args()
    assert denominators(3) == (60, 12, 5)
    assert denominators(5) == (2520, 1260, 2)
    rows = [(n, *denominators(n)) for n in range(1, args.max_n + 1)]
    print("n,D_2n,E_n,F_n,log(F_n)/n")
    for n, D, E, F in rows:
        print(f"{n},{D},{E},{F},{log(F) / n:.12g}")


if __name__ == "__main__":
    main()
