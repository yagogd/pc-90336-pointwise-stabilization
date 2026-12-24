"""Optional shallow checkout for lake-manifest.json. Run from a fresh extraction.
Only retrieves public Git repositories at the locked revisions. No updates.
"""
from pathlib import Path
import json
import subprocess as sp
import os
import sys

BASE = Path(__file__).resolve().parent
LOCK = json.loads((BASE / "lake-manifest.json").read_text(encoding="utf-8"))
PACKAGES = BASE / LOCK["packagesDir"]


def git(directory, *args, silent=False):
    return sp.run(["git", "-c", "core.autocrlf=false", "-c", "core.longpaths=true", *args],
                  cwd=directory, check=True, stdout=sp.PIPE if silent else None,
                  env={**os.environ, "GIT_TERMINAL_PROMPT": "0"}).stdout


def main(check=False):
    for p in LOCK["packages"]:
        name, url, rev = p["name"], p["url"], p["rev"]
        if p["type"] != "git" or not url.startswith("https://github.com/"):
            raise ValueError(f"Unexpected dependency {name}")
        repo = PACKAGES / name
        if not check and not repo.exists():
            repo.mkdir(parents=True)
            print(f"Retrieving {name} from {url} at {rev}", flush=True)
            git(repo, "init", "-q")
            git(repo, "remote", "add", "origin", url)
            git(repo, "fetch", "-q", "--depth=1", "--no-tags", "origin", rev)
            git(repo, "checkout", "-q", "--detach", rev)
        actual = git(repo, "rev-parse", "HEAD", silent=True).decode().strip()
        modified = git(repo, "status", "--porcelain", "--untracked-files=no", silent=True)
        if actual != rev or modified:
            raise RuntimeError(f"Check the revision and tracked files of {name}")
        print(f"Verified {name} {actual}", flush=True)


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("usage: python fetch.py [--check]")
    main(bool(sys.argv[1:]))

