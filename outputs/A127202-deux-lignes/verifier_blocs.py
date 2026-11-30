"""Check the finite block inequalities on the greedy sequence and on local patterns."""
import argparse
import json
from itertools import product
from math import gcd, isqrt
from pathlib import Path

from experience import experiment


def prime_power_base(d):
    if d <= 1:
        return 0
    r = next((i for i in range(2, isqrt(d) + 1) if d % i == 0), d)
    while d % r == 0:
        d //= r
    return r if d == 1 else 0


class Audit:
    def __init__(self):
        self.snapshots = {}
        self.block = []
        self.bridge_checks = 0
        self.drift_checks = 0
        self.surviving_sets = 0

    def visit(self, n, x, prime, seen, mex):
        if self.snapshots:
            self.block.append((x, prime))
        if not prime:
            return
        if mex == x:
            self.snapshots.clear()
            self.block.clear()
            return
        if mex > x:
            raise AssertionError("A previously unused prime is below the mex")

        # Any discarded snapshot had an intervening prime with no holes.
        # No hole below that snapshot can survive to the current rank.
        for q, (offset, old_mex, old_holes) in self.snapshots.items():
            survivors = [s for s in old_holes if not seen[s]]
            if not survivors:
                continue
            self.surviving_sets += 1
            ell = prime_power_base(gcd(*survivors))
            if not ell:
                continue
            segment = self.block[offset:]
            delta = sum(1 if value % ell == 0 else -1 for value, _ in segment)
            isolated = sum(is_prime for _, is_prime in segment) if ell == 2 else 0
            if delta < isolated - 2:
                raise AssertionError(("drift", q, x, ell, delta, isolated))
            self.drift_checks += 1

        q = next((p for p in self.snapshots if p > mex), None)
        if q is not None:
            offset, old_mex, old_holes = self.snapshots[q]
            segment = self.block[offset:]
            b = sum(s < mex for s in old_holes)
            width = mex - old_mex
            if width < 0 or mex not in old_holes:
                raise AssertionError(("missing witness", q, x, mex))
            count = sum(value > mex for value, _ in segment)
            upper = 1 + b + sum(min(b, width >> j) for j in range(1, width.bit_length() + 1))
            if count > upper:
                raise AssertionError(("bridge", q, x, count, upper))
            self.bridge_checks += 1

        holes = [s for s in range(mex, x) if not seen[s]]
        self.snapshots[x] = (len(self.block), mex, holes)


def local_patterns():
    # In a window (w,y,z,t), a choice of a nonmultiple must skip all
    # persistent holes, hence its incoming gcd equals gcd(predecessor,d).
    # The over-approximation allows repeated values and examines more local
    # patterns than those feasible for the greedy sequence.
    values = range(1, 19)
    checked = 0
    for d in (2, 3, 4, 5, 8, 9, 16, 25):
        ell = prime_power_base(d)
        for w, y, z, t in product(values, repeat=4):
            gy, gz, gt = gcd(w, y), gcd(y, z), gcd(z, t)
            if gy == gz or gz == gt:
                continue
            if z % ell and gy != gcd(y, d):
                continue
            if t % ell and gz != gcd(z, d):
                continue
            checked += 1
            if y % ell and z % ell and t % ell:
                raise AssertionError(("NNN", d, w, y, z, t))
            if y % ell and z % ell == 0 and t % ell:
                raise AssertionError(("NMN", d, w, y, z, t))
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--terms", type=int, default=3_000_000)
    args = parser.parse_args()
    rows = [s.split() for s in args.reference.read_text().splitlines()
            if s.strip() and not s.lstrip().startswith("#")]
    if [int(row[0]) for row in rows] != list(range(1, len(rows) + 1)):
        raise ValueError("Noncontiguous reference")
    audit = Audit()
    run = experiment(args.terms, [int(row[1]) for row in rows], observe=audit.visit)
    print(json.dumps({"terms": run["terms"], "reference_matches": run["reference_terms_checked"],
                      "record_bridge_checks_q_less_than_p": audit.bridge_checks,
                      "prime_blocks_with_surviving_holes": audit.surviving_sets,
                      "prime_blocks_with_prime_power_witness": audit.drift_checks,
                      "admissible_synthetic_local_patterns": local_patterns()}, indent=2))
