"""Run the full native replay with resource limits selected for this computer.

Examples:
    python replay_portable.py --build-dir ../native-results
    python replay_portable.py --resident-mib 2048 --lean-mib 4096 --build-dir ../native-results
Zero leaves the resident budget to the operating system or omits Lean's explicit -M flag.
"""
import argparse
from pathlib import Path
import sys

import memory_guard
import replay


def compiler_options(lean_mib):
    options = ["-j", "1"]
    if lean_mib:
        options += ["-M", str(lean_mib)]
    return options + ["-DElab.async=false"]


def run_with_policy(lean, work, resident_mib, lean_mib):
    options = compiler_options(lean_mib)
    # Reuse the native replay's input verification, import order, warning rules,
    # ReaderChecks elaboration and axiom audit. Only resource handling changes.
    default_save = replay.save
    default_run = replay.run_monitored
    default_resident = memory_guard.resident

    def monitor(cmd, cwd, env, output, stderr=None):
        object_index = cmd.index("-o")
        actual = [cmd[0], *options, *cmd[object_index:]]
        return default_run(actual, cwd, env, output, stderr)

    def save_with_policy(path, report):
        actual = dict(report)
        actual["options"] = options
        actual["resource_policy"] = {"resident_mib": resident_mib, "lean_mib": lean_mib,
                                     "trim_windows_working_set": False}
        default_save(path, actual)

    # The portable command never requests Windows working-set trimming.
    # Retain the same measurement and serial subprocess cleanup on every platform.
    def sample(proc, allow_trim=False):
        return default_resident(proc, False)

    saved_argv = sys.argv
    saved_limit = memory_guard.LIMIT
    try:
        sys.argv = [saved_argv[0], "--lean", lean, "--build-dir", str(work)]
        memory_guard.LIMIT = (resident_mib * 1024 * 1024) if resident_mib else sys.maxsize
        memory_guard.resident = sample
        replay.run_monitored = monitor
        replay.save = save_with_policy
        replay.main()
    finally:
        sys.argv = saved_argv
        memory_guard.LIMIT = saved_limit
        memory_guard.resident = default_resident
        replay.run_monitored = default_run
        replay.save = default_save


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, required=True, help="New directory for objects and the public receipt")
    parser.add_argument("--lean", default="lean", help="Pinned Lean executable")
    parser.add_argument("--resident-mib", type=int, default=0, help="Resident limit per compiler process in MiB, or 0 for no imposed cap")
    parser.add_argument("--lean-mib", type=int, default=0, help="Lean allocator allowance in MiB, or 0 to leave Lean's own default")
    args = parser.parse_args()
    if min(args.resident_mib, args.lean_mib) < 0:
        parser.error("Resource limits must be nonnegative.")
    run_with_policy(args.lean, args.build_dir, args.resident_mib, args.lean_mib)


if __name__ == "__main__":
    main()
