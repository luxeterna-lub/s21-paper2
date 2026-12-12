"""Authenticate E1 and optionally rebuild complete rows with joint_census."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

EXPECTED = "364045e359158c63a323919f192ae35c9301d7676284a077806f78da68f0978e"
PRIMES = (17, 31, 43, 61)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, help="compiled C++17 census executable")
    parser.add_argument("--primes", type=int, nargs="+", choices=PRIMES,
                        help="fields to regenerate (default: all four)")
    options = parser.parse_args()
    if options.primes and not options.binary:
        parser.error("--primes requires --binary")
    raw = Path(__file__).with_name("e1.json").read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != EXPECTED:
        raise SystemExit("E1 SHA-256 mismatch: " + digest)
    print("PASS E1 SHA-256", digest, flush=True)
    rows = json.loads(raw)
    if tuple(row["n"] for row in rows) != PRIMES:
        raise SystemExit("Wrong field order")
    for row in rows:
        p = row["n"]
        k1 = row["perK"][1]
        if (row["states"] != p**3*(p-2) or row["inverseErrors"] != 0
                or row["rounds"][-2:] != [row["classes"]]*2
                or k1["joint_ambiguous"] != 3*(p-5)
                or k1["cross_law"] or k1["ambiguous_viable"]):
            raise SystemExit(f"Unexpected E1 invariants at p={p}")
    if not options.binary:
        return
    fields = tuple(options.primes or PRIMES)
    expected = [rows[PRIMES.index(p)] for p in fields]
    actual = subprocess.check_output([str(options.binary.resolve()), *map(str, fields)])
    canonical = json.dumps(expected, separators=(",", ":")).encode("utf-8")
    if actual != canonical or (fields == PRIMES and actual != raw):
        got = json.loads(actual)
        for i, row in enumerate(expected):
            if i >= len(got):
                raise SystemExit("Missing row for p=" + str(row["n"]))
            for key, value in row.items():
                if got[i].get(key) != value:
                    raise SystemExit(f"Mismatch at p={fields[i]}, field {key}")
        raise SystemExit("Output has extra fields or noncanonical bytes")
    for row in expected:
        print("PASS complete row", row["n"], "states", row["states"],
              "rounds", row["refinementRounds"], "classes", row["classes"])
    print("PASS regenerated array SHA-256", hashlib.sha256(actual).hexdigest())


if __name__ == "__main__":
    main()
