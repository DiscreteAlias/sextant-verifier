"""Test each CLI against an expected answer and exit status, including refusals."""

from collections import Counter
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from tests.cases import cases

ROOT = Path(__file__).resolve().parent
EXIT = {"PASS": 0, "FAIL": 1, "REJECT": 1, "UNSUPPORTED": 2, "PRECONDITION": 3}


def main():
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "amecheck"
        subprocess.run(
            ["gcc", "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror",
             str(ROOT / "reference/amecheck.c"), "-o", str(binary)],
            check=True, timeout=60,
        )
        commands = {
            "packed Python": [sys.executable, ROOT / "amecert.py"],
            "vector Python": [sys.executable, ROOT / "reference/amecheck.py"],
            "modular C": [binary],
        }
        counts = Counter()
        failures = 0
        path = Path(folder) / "case.cert"
        for name, expected, data in cases():
            path.write_bytes(data)
            counts[expected] += 1
            for label, cmd in commands.items():
                p = subprocess.run([*cmd, path], capture_output=True, text=True, timeout=30)
                word = p.stdout.partition(" ")[0].rstrip(":")
                if word != expected or p.returncode != EXIT[expected] or p.stderr:
                    print(f"{label} / {name} expected {expected} ({EXIT[expected]}), "
                          f"got exit {p.returncode}\n{p.stdout}{p.stderr}", file=sys.stderr)
                    failures += 1
        print(", ".join(f"{count} {word}" for word, count in sorted(counts.items())))
        if failures:
            raise SystemExit(f"{failures} discrepancies")
        total = sum(counts.values())
        print(f"All {total} cases matched the expected verdict and exit code in "
              f"{len(commands)} programs ({total * len(commands)} runs).")


if __name__ == "__main__":
    main()
