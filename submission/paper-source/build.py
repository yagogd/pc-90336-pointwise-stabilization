# SPDX-License-Identifier: Apache-2.0
"""Build the accompanying article with pdfLaTeX, without shell escape."""
from pathlib import Path
import hashlib
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "build"
AUX = ("aux", "toc", "out")


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later.")
    engine = shutil.which("pdflatex")
    if not engine:
        raise SystemExit("Install pdfLaTeX and the packages listed in README.md.")
    version = subprocess.check_output([engine, "--version"], cwd=ROOT)
    print(version.splitlines()[0].decode("utf-8", "replace"), flush=True)
    flags = ["--disable-installer"] if b"MiKTeX" in version else []
    cmd = [engine, *flags, "-no-shell-escape", "-halt-on-error",
           "-file-line-error", "-interaction=nonstopmode",
           "-output-directory=build", "paper.tex"]
    OUT.mkdir(exist_ok=True)
    previous = None
    for i in range(1, 7):
        result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        (OUT / f"pass-{i}.txt").write_bytes(result.stdout)
        if result.returncode:
            print(result.stdout[-3500:].decode("utf-8", "replace"))
            raise SystemExit(f"pdfLaTeX failed on pass {i}. See build/paper.log.")
        state = [(OUT / ("paper." + ext)).read_bytes() for ext in AUX]
        print(f"Pass {i} completed.", flush=True)
        if i >= 3 and previous == state:
            break
        previous = state
    else:
        raise SystemExit("Cross-references did not stabilize. Inspect build/paper.log.")
    log = (OUT / "paper.log").read_text(encoding="utf-8", errors="replace")
    serious = re.compile(
        r"Overfull \\[hv]box|Missing character:|There were undefined|"
        r"multiply defined|multiply-defined|Rerun to get|"
        r"(?:Citation|Reference) .+ undefined|destination with the same identifier|"
        r"has been referenced but does not exist|ignored error|LaTeX Error:"
    )
    problems = [s for s in log.splitlines() if serious.search(s)]
    if problems:
        raise SystemExit("\n".join(problems) + "\nInspect build/paper.log.")
    for warning in (s for s in log.splitlines() if "Warning:" in s):
        print(warning)
    pdf = (OUT / "paper.pdf").read_bytes()
    if not pdf.startswith(b"%PDF-"):
        raise SystemExit("Missing or invalid PDF output.")
    print("Output  build/paper.pdf")
    print("SHA256 ", hashlib.sha256(pdf).hexdigest())


if __name__ == "__main__":
    main()
