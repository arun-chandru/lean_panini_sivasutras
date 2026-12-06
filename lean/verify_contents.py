"""Verify the files of this distribution in place, without Lean or external packages."""
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main():
    expected = {}
    for record in (ROOT / "contents.sha256").read_text(encoding="ascii").splitlines():
        fingerprint, relative = record.split("  ", 1)
        if relative in expected or len(fingerprint) != 64:
            raise SystemExit(f"Invalid checksum entry: {relative}")
        target = (ROOT / relative).resolve()
        if not target.is_relative_to(ROOT):
            raise SystemExit(f"Unexpected member path: {relative}")
        expected[relative] = fingerprint
        with target.open("rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual != fingerprint:
            raise SystemExit(f"Checksum mismatch: {relative}")
    print(f"Verified {len(expected)} distributed files.")


if __name__ == "__main__":
    main()
