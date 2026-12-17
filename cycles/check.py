"""Check the recorded job coverage, totals, file hashes and endpoint arithmetic."""

import csv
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
    require(next(rows) == fields, "Unexpected header")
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
    print(f"{len(seen):,} jobs, {totals['checks']:,} return checks, 0 unresolved")


def main():
    receipt = json.loads(read("receipt.json", RECEIPT))
    files = receipt["public_sha256"]
    read("CycleBound.lean", files["CycleBound.lean"])
    check_jobs(read("jobs.csv", files["jobs.csv"]), receipt)
    bound = receipt["bound"]
    k, h = bound["odd_steps"], bound["halvings"]
    require(h * 483615324366283 - k * 766512153894657 == 1, "Wrong determinant")
    require(k + h == bound["ordinary_steps"], "Wrong period")
    print(f"{k:,} odd steps + {h:,} halvings = {k+h:,} ordinary steps")


if __name__ == "__main__":
    main()
