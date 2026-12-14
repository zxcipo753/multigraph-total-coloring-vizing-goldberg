"""Replay the finite checks for the total coloring paper with isolated Python."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys


DIRECTORY = Path(__file__).resolve().parent / "verify"
SAMPLE = ("families", "levels", "assignment", "two_pilot", "chk_03", "chk_10")
FULL_COUNT = 43


def run(path):
    return subprocess.run(
        [sys.executable, "-O", "-I", "-W", "error", "-B", str(path)],
        cwd=DIRECTORY, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, check=False,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="run all 43 checks")
    parser.add_argument("--jobs", type=int, default=3,
                        help="maximum parallel processes (default 3)")
    parser.add_argument("--verbose", action="store_true", help="show test output")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.all:
        tests = sorted(DIRECTORY.glob("verify_*.py"))
        if len(tests) != FULL_COUNT:
            parser.error(f"expected {FULL_COUNT} checks, found {len(tests)}")
    else:
        tests = [DIRECTORY / f"verify_{name}.py" for name in SAMPLE]
    failures = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for path, result in zip(tests, pool.map(run, tests)):
            status = "PASS" if result.returncode == 0 else "FAIL"
            print(f"{status}  {path.name}", flush=True)
            if result.returncode or args.verbose:
                print(result.stdout, end="", flush=True)
            if result.returncode:
                failures += 1
    print(f"{len(tests) - failures}/{len(tests)} finite checks passed.")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
