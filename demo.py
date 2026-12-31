"""Change one claim line, then check the three predicted outcomes."""

from pathlib import Path

from amecert import verify


def main():
    examples = Path(__file__).resolve().parent / "examples"
    original = (examples / "ghz4.cert").read_bytes()
    variants = [
        ("uniform 1", "PASS", original),
        ("ame", "FAIL", (examples / "ghz4-ame.cert").read_bytes()),
        ("uniform 2", "REJECT", original.replace(b"uniform 1", b"uniform 2")),
    ]
    for claim, expected, data in variants:
        if data != original.replace(b"claim uniform 1\n", f"claim {claim}\n".encode("ascii")):
            raise SystemExit("The certificates must differ only on the claim line.")
        word, detail = verify(data)
        print(f"{word:6}  claim {claim:<9}  {detail.split('. claim=')[0]}")
        if word != expected:
            raise SystemExit(f"Expected {expected} for claim {claim}, got {word}")


if __name__ == "__main__":
    main()
