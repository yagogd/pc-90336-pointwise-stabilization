"""Run with 'lake env python -B verify.py' after 'lake build Arena'.
This is a convenience driver for Lean and its bundled LeanChecker. It
does not participate in elaboration and is never imported as evidence.
"""
from pathlib import Path
import argparse
import hashlib
import sys
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
CHECKS = ("FinalChecks", "RuntimeChecks", "BackendChecks", "SemanticChecks",
          "Smoke", "Audit", "RadiusCheck", "WorkedExample", "IndexChecks")


def check_inventory():
    for label in ("sources.sha256", "files.sha256"):
        inventory = ROOT / label
        if label == "files.sha256" and not inventory.exists():
            continue
        n = 0
        for line in inventory.read_text(encoding="utf-8").splitlines():
            digest, name = line.split("  ", 1)
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
                raise RuntimeError(f"Source digest mismatch: {name}")
            n += 1
        print(f"Verified {n} digests in {label}", flush=True)


def validate_sources():
    check_inventory()
    modules = []
    visited = set()

    def include(name):
        if name in visited:
            return
        visited.add(name)
        path = ROOT / (name.replace(".", "/") + ".lean")
        contents = path.read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^(?:public\s+)?import\s+(Arena(?:\.\w+)*)\b", contents, re.M):
            include(dep)
        modules.append(name)

    include("Arena")
    local = {"Arena"} | {".".join(p.relative_to(ROOT).with_suffix("").parts)
                         for p in (ROOT / "Arena").rglob("*.lean")}
    if local != visited:
        raise RuntimeError(f"Modules outside the root import closure: {local ^ visited}")
    for m in modules:
        if not (ROOT / ".lake/build/lib/lean" / (m.replace(".", "/") + ".olean")).is_file():
            raise RuntimeError(f"Missing {m}. Run lake build Arena first.")
    return modules


def replay(names):
    program = ("import LeanChecker\n#eval do\n"
               "  let modules : List Lean.Name := [" + ", ".join("`" + m for m in names) + "]\n"
               "  for m in modules do\n"
               "    replayFromImports m\n"
               '    IO.println s!"accepted {m}"\n')
    res = subprocess.run(["lean", "-j1", "--stdin"], cwd=ROOT, input=program.encode(),
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = res.stdout.decode("utf-8", "replace").splitlines()
    if res.returncode or lines != ["accepted " + m for m in names]:
        raise RuntimeError(f"Replay failed for {names}: {lines}")
    for line in lines:
        print(line, flush=True)


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch", type=int, default=12, help="modules per LeanChecker process")
    parser.add_argument("--tests-only", action="store_true", help="omit kernel replay")
    parser.add_argument("--kernel-only", action="store_true", help="omit test files")
    parser.add_argument("--integrity-only", action="store_true", help="check hashes without Lean")
    args = parser.parse_args()
    if args.integrity_only:
        check_inventory()
        return
    if args.batch < 1 or (args.tests_only and args.kernel_only):
        parser.error("Use a positive batch size and select at least one check.")
    start = time.monotonic()
    subprocess.run(["lean", "--version"], cwd=ROOT, check=True)
    modules = validate_sources()
    print(f"Library import closure: {len(modules)} modules", flush=True)
    if not args.kernel_only:
        for name in CHECKS:
            print(f"Testing {name}", flush=True)
            subprocess.run(["lean", "-j1", name + ".lean"], cwd=ROOT, check=True)
        print("All tests passed.", flush=True)
    if not args.tests_only:
        for i in range(0, len(modules), args.batch):
            group = modules[i:i + args.batch]
            replay(group)
            print(f"Kernel accepted {i + len(group)}/{len(modules)} through {group[-1]}", flush=True)
    print(f"Done in {time.monotonic() - start:.1f} s", flush=True)


if __name__ == "__main__":
    main()
