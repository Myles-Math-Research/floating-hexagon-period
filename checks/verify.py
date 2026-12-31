"""Rebuild, test deliberately weak answers and replay all local Lean modules.

Python 3.10+, a prepared Mathlib checkout and the pinned Lean toolchain suffice.
No network access, package updates or writes in the supplied toolchain.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LOCK = json.loads((HERE / "versions.json").read_text(encoding="utf8"))
SOURCE = ROOT / "formal"
OPTIONS = ["-j1", "-DautoImplicit=false", "-DwarningAsError=true"]


def require(test, why):
    if not test:
        raise SystemExit(why)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def command(args, cwd, *, failure=False):
    proc = subprocess.run(args, cwd=cwd, text=True, encoding="utf8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode != (1 if failure else 0):
        print(proc.stdout)
        raise SystemExit(f"unexpected exit {proc.returncode} running {args[0]}")
    return proc.stdout.strip()


def environment(mathlib, cache):
    # Resolve the toolchain here, before leaving the lean-toolchain directory.
    bindir = Path(command(["lean", "--print-prefix"], ROOT)) / "bin"
    suffix = ".exe" if os.name == "nt" else ""
    programs = [str(bindir / (n+suffix)) for n in ("lean", "leanchecker")]
    lean = command([programs[0], "--version"], ROOT)
    print(lean)
    print(command(["lake", "--version"], ROOT))
    require(LOCK["lean_commit"] in lean and "version "+LOCK["lean"]+"," in lean,
            "Wrong Lean version")
    out = []
    for spec in LOCK["packages"]:
        name = spec["name"]
        if name == "mathlib":
            src = mathlib
            obj = cache or src
        else:
            nested = mathlib / ".lake" / "packages" / name
            src = nested if (nested / ".git").exists() else mathlib.parent / name
            obj = cache / ".lake" / "packages" / name if cache else src
        observed = command(["git", "rev-parse", "HEAD"], src)
        require(observed == spec["rev"], f"wrong revision of {name}")
        print(f"{name} {observed}")
        p = obj / ".lake" / "build" / "lib" / "lean"
        if p.is_dir():
            out.append(str(p))
    require(out and (Path(out[0]) / "Mathlib").is_dir(), "Mathlib objects missing")
    return out, programs[0], programs[1]


def modules():
    sources = {p.stem: p for p in SOURCE.glob("*.lean")}
    for name, digest in LOCK["question_sha256"].items():
        require(sha(sources[name]) == digest, f"modified question in {name}")
    seen = []
    visiting = set()

    def visit(k):
        if k in seen:
            return
        require(k not in visiting and k in sources, f"bad import {k}")
        visiting.add(k)
        s = sources[k].read_text(encoding="utf8")
        require(not re.search(r"\b(sorry|admit|unsafe|axiom|native_decide|implemented_by|run_tac)\b", s),
                f"source audit in {k}")
        for dep in re.findall(r"^import (\S+)", s, re.M):
            if not dep.startswith("Mathlib."):
                visit(dep)
        visiting.remove(k)
        seen.append(k)

    visit("Verify")
    require(set(seen) == set(sources), f"unreachable modules {set(sources)-set(seen)}")
    print(f"fixed question hashes match, {len(seen)} local modules")
    return seen


def audit_axioms(log):
    expected = re.findall(r"^#print axioms (\S+)", (SOURCE / "Verify.lean").read_text(
        encoding="utf8"), re.M)
    found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", log)
    require(len(expected) == len(set(expected)) == 35 and [k for k, _ in found] == expected, "axiom report incomplete")
    for name, deps in found:
        require(set(deps.split(", ")) == {"propext","Classical.choice","Quot.sound"},
                f"unexpected axioms for {name}")
    print(f"checked {len(found)} named axiom reports")


def negative(work, lean):
    test = work / "Rejections.lean"
    shutil.copyfile(HERE / "rejections.lean.in", test)
    expected = {i: s.split("-- reject ")[1] for i, s in
                enumerate(test.read_text(encoding="utf8").splitlines(), 1) if "-- reject " in s}
    raw = command([lean, *OPTIONS, test.name], work, failure=True)
    errors = re.findall(r"Rejections\.lean:(\d+):\d+: error[^\n]*", raw)
    if sorted(map(int, errors)) != sorted(expected) or len(expected) != 10:
        print(raw)
        raise SystemExit("wrong rejection locations")
    for item in re.findall(r"Rejections\.lean:\d+:\d+: error[^\n]*", raw):
        if "type mismatch" not in item.lower():
            print(raw)
            raise SystemExit("wrong diagnostic")
    print("type mismatches as expected: " + ", ".join(expected.values()))
    test.unlink()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mathlib", type=Path, required=True, help="git root of prepared Mathlib")
    ap.add_argument("--cache", type=Path, help="optional separate, version-matched object tree")
    ap.add_argument("--compile-only", action="store_true", help="omit kernel replay for development")
    opt = ap.parse_args()
    paths, lean, checker = environment(opt.mathlib.resolve(), opt.cache.resolve() if opt.cache else None)
    order = modules()
    os.environ["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory(prefix="akz-") as folder:
        work = Path(folder).resolve()
        os.environ["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
        print("empty build directory; lean " + " ".join(OPTIONS))
        for name in order:
            src = SOURCE / (name + ".lean")
            shutil.copyfile(src, work / src.name)
            print(f"compile {name} {sha(src)}", flush=True)
            r = command([lean, *OPTIONS, "-o", name+".olean", src.name], work)
            if r:
                print(r)
            if name == "Verify":
                audit_axioms(r)
        negative(work, lean)
        if opt.compile_only:
            print("compilation and rejections passed, replay skipped")
            return
        print("leanchecker -v (local modules, from imports)", flush=True)
        # Small batches bound the lifetime of imported environments.
        for i in range(0, len(order), 5):
            wanted = order[i:i + 5]
            replay = command([checker, "-v", *wanted], work)
            print(replay, flush=True)
            got = re.findall(r"^replaying (\S+)$", replay, re.M)
            require(sorted(got) == sorted(wanted), "replay module mismatch")
        print(f"PASS: compiled and replayed {len(order)} modules")


if __name__ == "__main__":
    main()
