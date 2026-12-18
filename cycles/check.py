"""Check the public job ledger and the arithmetic of the period bound."""

import csv
from fractions import Fraction
from hashlib import sha256
import io
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
RECEIPT = "6acc5a8de2d6c0314ef8593786514e042588c971a4a63f35b5d12eaddcb75cd1"


def require(ok, problem):
    if not ok:
        raise ValueError(problem)


def read(name, digest):
    data = (ROOT / name).read_bytes()
    require(sha256(data).hexdigest() == digest, f"{name} has changed")
    return data


def check_jobs(data, receipt):
    rows = csv.reader(io.StringIO(data.decode("ascii")))
    fields = ["batch", "job", "first", "end", "checks", "unresolved", "receipt_sha256"]
    require(next(rows, None) == fields, "Unexpected header")
    seen = set()
    totals = dict(jobs=0, rows=0, checks=0, unresolved=0)
    require([b["batch"] for b in receipt["batches"]] == list("ABCDEFG"), "Wrong batches")
    for batch in receipt["batches"]:
        label = batch["batch"]
        stop = checks = 0
        for index in range(batch["jobs"]):
            row = next(rows, None)
            name = f"{label}/{index}"
            require(row is not None and len(row) == len(fields), f"Missing job {name}")
            group, job, first, end, count, left, digest = row
            require(group == label and int(job) == index, f"Expected job {name}")
            require(int(first) == stop < int(end), f"Range error at {name}")
            require(int(count) > 0 and int(left) == 0, f"Uncleared job {name}")
            require(re.fullmatch("[0-9a-f]{64}", digest), f"Malformed hash at {name}")
            require(digest not in seen, f"Repeated receipt at {name}")
            seen.add(digest)
            stop = int(end)
            checks += int(count)
        require(stop == batch["rows"], f"Wrong end of {label}")
        require(checks == batch["checks"] and batch["unresolved"] == 0, f"Totals for {label}")
        for key in totals:
            totals[key] += batch[key]
    require(next(rows, None) is None, "Extra jobs")
    require(totals == receipt["total"], "Wrong overall totals")
    print(f"{len(seen):,} jobs, {totals['checks']:,} recorded checks, 0 unresolved")


def log_bounds(n):
    """Enclose ln(n) for n = 2 or 3 using exact rational arithmetic."""
    z = Fraction(n - 1, n + 1)
    # ln(n) = 2 (z + z^3/3 + z^5/5 + ...). Replacing each remaining
    # denominator by 129 gives a geometric upper bound on the tail.
    lower = 2 * sum(z**j / j for j in range(1, 129, 2))
    tail = 2 * z**129 / (129 * (1 - z**2))
    return lower, lower + tail


def check_bound(bound):
    p, q = 766512153894657, 483615324366283
    P, Q = bound["halvings"], bound["odd_steps"]
    low2, high2 = log_bounds(2)
    low3, high3 = log_bounds(3)
    require(p * high2 < q * low3, "Lower endpoint must be below log2(3)")
    require(Q * high3 < P * low2, "Upper endpoint must be above log2(3)")
    require(q * P - p * Q == 1, "Wrong determinant")
    require(Q + P == bound["ordinary_steps"], "Wrong period")
    print("p/q < log2(3) < P/Q and qP - pQ = 1")
    print(f"Given h/k <= P/Q, the lower bound is {Q:,} + {P:,} = {Q + P:,} ordinary steps")

    # For k+h below 2(P+Q), the determinant identity forces u = 1.
    # The ratios (P+vp)/(Q+vq) decrease with v. Test both sides of
    # the cutoff without rounding either logarithm.
    require((P + 3 * p) * low2 > (Q + 3 * q) * high3, "v = 3 must pass")
    require((P + 4 * p) * high2 < (Q + 4 * q) * low3, "v = 4 must fail")
    print(f"Below {2 * (P + Q):,} steps the ratio permits these counts:")
    for v in range(4):
        k, h = Q + v * q, P + v * p
        require(q * h - p * k == 1 and P * k - Q * h == v, "Wrong coordinates")
        require(k + h < 2 * (P + Q), "Outside the stated interval")
        print(f"  {k:,} odd + {h:,} halvings = {k + h:,}")


def check_lengths(bound):
    """Compare every appendix row with the ratio test for its two counts."""
    limit = 200_000_000_000_000_000
    p, q = 766512153894657, 483615324366283
    P, Q = bound["halvings"], bound["odd_steps"]
    low2, high2 = log_bounds(2)
    low3, high3 = log_bounds(3)
    expected = []
    for u in range(1, limit // (P + Q) + 1):
        last = (limit - u * (P + Q)) // (p + q)
        for v in range(last + 1):
            k, h = u * Q + v * q, u * P + v * p
            if h * high2 < k * low3:
                continue
            require(h * low2 > k * high3, "Log bounds did not separate a pair")
            require(h * Q <= k * P, "Upper ratio failed")
            expected.append((k + h, k, h, u, v))
    with (ROOT / "lengths.csv").open(encoding="ascii", newline="") as stream:
        rows = csv.reader(stream)
        fields = ["ordinary_steps", "odd_steps", "halvings", "u", "v"]
        require(next(rows, None) == fields, "Bad lengths.csv header")
        actual = [tuple(map(int, row)) for row in rows]
    require(actual == sorted(expected), "Candidate counts do not match the appendix")
    require(len({row[0] for row in actual}) == len(actual) == 447, "Length count")
    print(f"{len(actual)} distinct candidate lengths through {limit:,} ordinary steps")


def main():
    receipt = json.loads(read("receipt.json", RECEIPT))
    files = receipt["public_sha256"]
    read("CycleBound.lean", files["CycleBound.lean"])
    check_jobs(read("jobs.csv", files["jobs.csv"]), receipt)
    check_bound(receipt["bound"])
    check_lengths(receipt["bound"])


if __name__ == "__main__":
    main()
