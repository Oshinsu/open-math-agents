"""Exact greedy A127202 versus the inverse ranks of A283312 (standard Python)."""
import argparse
import json
from array import array
from collections import Counter, deque
from math import gcd, isqrt
from pathlib import Path


def sieve(limit):
    factor = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factor[p] == p:
            for k in range(p * p, limit + 1, p):
                if factor[k] == k:
                    factor[k] = p
    count = array("I", [0, 0])
    for x in range(2, limit + 1):
        count.append(count[-1] + (factor[x] == x))
    return factor, count


def experiment(terms, reference, observe=None):
    limit = 2 * terms + 64
    factor, pi = sieve(limit)
    seen = bytearray(limit + 1)
    seen[1] = seen[2] = 1
    cursor = {}
    mex, last, incoming = 3, 2, 1
    frontier, seen_below = 2, 2
    doubles = 0
    prime_overtakes = Counter()
    max_overtakes = 0
    witness = None
    recent = deque([1, 2], maxlen=40)
    records = {name: [0, None] for name in ("ordinary_rank_error", "double_rank_error",
               "missing_at_prime", "extra_at_prime", "prime_ahead_of_mex")}

    def record(name, size, rank, value):
        if size > records[name][0]:
            records[name] = [size, {"rank": rank, "value": value}]

    if reference[:2] != [1, 2]:
        raise ValueError("Unexpected initial terms in reference")
    for n in range(3, terms + 1):
        if incoming == 1:
            # The eligible set is the union of multiples of prime divisors of last.
            remainder, x = last, limit + 1
            while remainder > 1:
                q = factor[remainder]
                k = max(cursor.get(q, q), ((mex + q - 1) // q) * q)
                while k <= limit and seen[k]:
                    k += q
                cursor[q] = k
                x = min(x, k)
                while remainder % q == 0:
                    remainder //= q
        else:
            x = mex
            while x <= limit and (seen[x] or gcd(last, x) == incoming):
                x += 1
        if x > limit:
            raise ValueError("Increase sieve limit and rerun")
        if n <= len(reference) and x != reference[n - 1]:
            raise ValueError(f"Reference mismatch at rank {n}")
        if factor[last] == last and x != 2 * last:
            raise ValueError(f"Prime {last} followed by {x}")
        double = x % 2 == 0 and x // 2 >= 2 and factor[x // 2] == x // 2
        prime = factor[x] == x
        if double and last != x // 2:
            raise ValueError(f"Double of prime out of order at {n}")
        doubles += int(double)
        key = x // 2 if double else x
        model_rank = key + pi[key] - pi[key // 2] - int(prime)
        record("double_rank_error" if double else "ordinary_rank_error",
               abs(n - model_rank), n, x)
        seen[x] = 1
        if x <= frontier:
            seen_below += 1
        if prime:
            if x <= frontier:
                raise ValueError("Primes out of order")
            seen_below += sum(seen[frontier + 1:x + 1])
            frontier = x
            holes = x - seen_below
            extra = (n - seen_below) - (pi[x] - 1 - pi[x // 2])
            if extra < 0 or extra > pi[isqrt(x)] or n != model_rank + extra - holes:
                raise ValueError("Prime rank identity failed")
            record("missing_at_prime", holes, n, x)
            record("extra_at_prime", extra, n, x)
            record("prime_ahead_of_mex", x - mex, n, x)
            # Count the primes strictly above the still missing mex through x.
            # At most the final prime itself is waiting to be inserted here.
            overtakes = pi[x] - pi[mex]
            prime_overtakes[overtakes] += 1
            if overtakes > max_overtakes:
                max_overtakes = overtakes
                witness = {"prime": x, "mex": mex, "rank": n,
                           "unseen_below_prime": [j for j in range(mex, x) if not seen[j]],
                           "preceding_terms": list(recent)}
        if observe is not None:
            observe(n, x, prime, seen, mex)
        while seen[mex]:
            mex += 1
        recent.append(x)
        incoming, last = gcd(last, x), x
    return {"terms": terms, "reference_terms_checked": min(terms, len(reference)),
            "prime_doubles_completed": doubles, "records": records,
            "overtakes_at_primes_from_3": dict(sorted(prime_overtakes.items())),
            "first_max_overtake_witness": witness}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path, help="OEIS A127202/b127202.txt")
    parser.add_argument("--terms", type=int, default=1_000_000)
    args = parser.parse_args()
    rows = [line.split() for line in args.reference.read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    if [int(row[0]) for row in rows] != list(range(1, len(rows) + 1)):
        raise ValueError("Reference indexes are not contiguous")
    print(json.dumps(experiment(args.terms, [int(row[1]) for row in rows]), indent=2))
