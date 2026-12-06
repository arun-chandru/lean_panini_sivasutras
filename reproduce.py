"""Reproduce the published checks with Python 3.11+ and, for the proof, Lean 4.36.0."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
SUPPLEMENT = ROOT / "supplement"
ENDPOINT_TESTS = (
    ("combinatorial_crosscheck.py", "combinatorial-crosscheck.json"),
    ("extension_three_endpoints.py", "extension-three-endpoints.json"),
)


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify_files() -> None:
    lines = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    seen = set()
    for line in lines:
        expected, name = line.split("  ", 1)
        path = PurePosixPath(name)
        if path.is_absolute() or ".." in path.parts or name in seen:
            raise ValueError(f"Invalid manifest member: {name}")
        seen.add(name)
        if sha256(ROOT / path) != expected:
            raise ValueError(f"File differs from the recorded release: {name}")
    if not {"README.md", "reproduce.py", "lean/ReaderChecks.lean"} <= seen:
        raise ValueError("The release manifest lacks required entries.")
    print(f"Verified {len(seen)} release files.", flush=True)


def check_endpoints(work_dir: Path | None) -> None:
    if work_dir is not None:
        work_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="shivasutra-", dir=work_dir) as temporary:
        scratch = Path(temporary)
        with ZipFile(SUPPLEMENT / "Endpoint_Evidence.zip") as archive:
            archive.extractall(scratch)
        checks = scratch / "verification"
        for program, result in ENDPOINT_TESTS:
            output = checks / result
            recorded = json.loads(output.read_text(encoding="utf-8"))
            output.unlink()
            subprocess.run(
                [sys.executable, "-B", "-X", "utf8", str(checks / program)],
                cwd=scratch, check=True,
            )
            observed = json.loads(output.read_text(encoding="utf-8"))
            recorded.pop("utc")
            observed.pop("utc")
            if recorded != observed:
                raise ValueError(f"The recomputed fields differ in {result}.")
            print(f"Reproduced {result}.", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("check", help="verify every distributed file against SHA256SUMS")
    quick = actions.add_parser("quick", help="verify files and rerun both finite computations")
    quick.add_argument("--work-dir", type=Path, help="parent for a temporary extraction")
    lean = actions.add_parser("lean", help="rebuild the 61 modules and check the 43 registered types")
    lean.add_argument("--build-dir", required=True, type=Path, help="a new output directory")
    lean.add_argument("--lean", default="lean", help="Lean executable on PATH, or its absolute path")
    args = parser.parse_args()
    verify_files()
    if args.action == "quick":
        check_endpoints(args.work_dir)
    elif args.action == "lean":
        program = ROOT / "lean" / "replay.py"
        selected = shutil.which(args.lean)
        if selected is None:
            raise ValueError("Install Lean 4.36.0 or pass --lean with its executable.")
        # Ask the toolchain selected in lean/ for its real compiler, including
        # when PATH points to the elan launcher.
        prefix = subprocess.check_output(
            [str(Path(selected).absolute()), "--print-prefix"], cwd=program.parent,
            text=True, encoding="utf-8",
        ).strip()
        compiler = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        if not compiler.is_file():
            raise ValueError("Could not locate the compiler in the selected toolchain.")
        subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(program), "--lean", str(compiler),
             "--build-dir", str(args.build_dir.resolve())],
            cwd=program.parent, check=True,
        )


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Verification failed: {exc}")
