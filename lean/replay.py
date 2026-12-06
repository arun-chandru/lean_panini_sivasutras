"""Compile the published sources serially with Lean 4.36.0 and check all 43 types.
Requires Python 3.11 or later and the official Lean toolchain already installed.
This command uses no network and reads no compiled project libraries.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from memory_guard import run_monitored

ROOT = Path(__file__).resolve().parent
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat()


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def save(path, value):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable (or an executable on PATH)")
    parser.add_argument("--build-dir", type=Path, required=True,
                        help="New object and receipt directory. It must not already exist.")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if not lean:
        raise SystemExit("Install Lean 4.36.0 or pass its executable with --lean.")
    lean = str(Path(lean).resolve())
    manifest = load_json(ROOT / "manifest.json")
    for name, expect in manifest["files_sha256"].items():
        if sha(ROOT / name) != expect:
            raise SystemExit(f"Changed or missing proof input: {name}")
    modules = manifest["modules_in_import_order"]
    if len(set(modules)) != 61 or len(modules) != 61 or modules[-1] != "ReaderChecks":
        raise SystemExit("Unexpected module roster.")
    register = load_json(ROOT / "target-register.json")
    if len(register) != 43:
        raise SystemExit("Unexpected theorem roster.")
    work = args.build_dir.resolve()
    work.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["LEAN_PATH"] = str(work)
    env["MIMALLOC_PURGE_DELAY"] = "0"
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, env=env, encoding="utf-8").strip()
    if "version 4.36.0," not in version or COMMIT not in version:
        raise SystemExit(f"Different Lean compiler: {version}")
    options = ["-j", "1", "-M", "1600", "-DElab.async=false"]
    report = {"schema": 1, "started_utc": utc(), "lean": version,
              "lean_executable_sha256": sha(Path(lean)), "manifest_sha256": sha(ROOT / "manifest.json"),
              "source_only_build": True, "resumed_modules": 0, "options": options,
              "modules": [], "type_and_axiom_checks": {}}
    for index, name in enumerate(modules, 1):
        print(f"[{index}/{len(modules)}] {name}", flush=True)
        src, obj, log = ROOT / (name + ".lean"), work / (name + ".olean"), work / (name + ".log")
        result = run_monitored([lean, *options, "-o", str(obj), src.name], ROOT, env, log)
        out = log.read_text(encoding="utf-8", errors="replace")
        warnings = [line for line in out.splitlines() if "warning:" in line]
        if result["exit"] or result["resident_guard_triggered"] or any("sorry" in w for w in warnings):
            raise SystemExit(f"{name} failed: {result}\n{out}")
        if index > 54 and warnings:
            raise SystemExit(f"Unexpected warnings in {name}: {warnings}")
        report["modules"].append({"module": name, "source_sha256": sha(src),
                                  "object_sha256": sha(obj), "object_bytes": obj.stat().st_size,
                                  "peak_resident_bytes": result["peak_resident_bytes"],
                                  "working_set_trims": result["working_set_trims"],
                                  "seconds": result["seconds"], "warnings": warnings})
        if name == "ReaderChecks":
            matched = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out)
            axioms = {target: [a.strip() for a in ax.split(",") if a.strip()] for target, ax in matched}
            if len(matched) != len(register) or set(axioms) != set(register):
                raise SystemExit("ReaderChecks output does not match the full theorem register.")
            if any(set(x) - ALLOWED for x in axioms.values()):
                raise SystemExit("An unexpected axiom appeared in ReaderChecks.")
            report["type_and_axiom_checks"] = axioms
        save(work / "progress.json", report)
    report["finished_utc"] = utc()
    report["reader_statements"] = "Both independent central statement examples and all 43 annotated theorem examples were accepted."
    save(work / "replay-receipt.json", report)
    print("Verified 61 modules and 43 theorem types. Receipt: replay-receipt.json", flush=True)


if __name__ == "__main__":
    main()
