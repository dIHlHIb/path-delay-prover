#!/bin/sh
# Copyright (c) 2026 dIHlHIb. MIT.
set -eu
exec python3 -B - "$0" <<'PY'
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

root = Path(sys.argv[1]).resolve().parent
src = root / "lean"
exe = shutil.which(os.environ.get("LEAN") or "lean")
if not exe:
    sys.exit("Put Lean 4.19.0 on PATH or set LEAN to its executable.")
# Keep the executable name intact for elan, even when it is a symlink.
lean = os.path.abspath(exe)
pin = (root / "lean-toolchain").read_text().strip()
if pin != "leanprover/lean4:v4.19.0":
    sys.exit("Expected leanprover/lean4:v4.19.0 in lean-toolchain")
env = dict(os.environ, ELAN_TOOLCHAIN=pin, LEAN_PATH="lean", LEAN_NUM_THREADS="1")
allowed = {"propext", "Classical.choice", "Quot.sound"}
# Only the three original text replays and their direct corollaries.
native = {"Delay.Path." + case + suffix for case in ("chain", "point", "ramp")
          for suffix in ("_table", "_delay")}

forbidden = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|opaque|partial|"
    r"syntax|notation|infix[lr]?|prefix|postfix|macro|macro_rules|elab|elab_rules|"
    r"initialize|run_cmd|run_tac|skipKernelTC|csimp|ofReduceBool|ofReduceNat|reduceBool)\b")
report = re.compile(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([\w., ]+)\])")


def build(name):
    print("Checking " + name, flush=True)
    # A directory component is required to resolve include_str "../data/...".
    result = subprocess.run(
        [lean, "-j1", "--root=lean", "-DwarningAsError=true",
         "-o", "lean/" + name + ".olean", "lean/" + name + ".lean"],
        cwd=top, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = result.stdout.decode("utf-8")
    if result.returncode:
        sys.exit(output or "Lean failed on " + name)
    lines = []
    for line in output.splitlines():
        # The original Examples module also prints two diagnostic triples.
        if name == "Examples" and re.fullmatch(r"\(\d+, \d+, \d+\)", line):
            print(line, flush=True)
            continue
        match = report.fullmatch(line)
        if not match:
            sys.exit("Unexpected output in " + name + ": " + line)
        decl, axioms = match.groups()
        deps = set(axioms.split(", ")) if axioms else set()
        if name == "Examples" and decl in native:
            if "Lean.ofReduceBool" not in deps:
                sys.exit("Expected native proof dependency in " + decl)
            deps.remove("Lean.ofReduceBool")
        if deps - allowed:
            sys.exit("Unexpected dependency in " + line)
        lines.append(line)
    if len(lines) != len(requests[name]) or any(
            not line.startswith("'" + req + "'") and "." + req + "'" not in line
            for line, req in zip(lines, requests[name])):
        sys.exit("Missing or out-of-order axiom report in " + name)
    return lines


with tempfile.TemporaryDirectory() as tmp:
    top = Path(tmp).resolve()
    shutil.copyfile(root / "lean-toolchain", top / "lean-toolchain")
    work = top / "lean"
    work.mkdir()
    # Examples.lean uses include_str with paths relative to its own directory.
    (top / "data").mkdir()
    for case in ("chain", "point", "ramp"):
        shutil.copyfile(src / "data" / (case + ".txt"), top / "data" / (case + ".txt"))
    version = subprocess.check_output([lean, "--version"], cwd=top, env=env).decode()
    if not version.startswith("Lean (version 4.19.0,"):
        sys.exit("Expected Lean 4.19.0, got " + version.strip())
    print(version.strip(), flush=True)

    imports, requests, results = {}, {}, {}
    for path in sorted(src.rglob("*.lean")):
        name = path.stem
        if path.parent != src or not re.fullmatch(r"\w+", name):
            sys.exit("Expected a flat module name: " + str(path))
        code = path.read_text(encoding="utf-8")
        hit = forbidden.search(code)
        if hit or ("native_decide" in code and name != "Examples"):
            sys.exit("Forbidden construct in " + name + ": " + (hit.group() if hit else "native_decide"))
        imports[name] = set(re.findall(r"^import (\w+)$", code, re.M)) - {"Std"}
        requests[name] = re.findall(r"^#print axioms ([\w.]+)$", code, re.M)
        if not requests[name]:
            sys.exit("No axiom reports in " + name)
        shutil.copyfile(path, work / path.name)

    while imports:
        ready = sorted(name for name, deps in imports.items() if deps <= results.keys())
        if not ready:
            sys.exit("Unresolved imports: " + ", ".join(sorted(imports)))
        for name in ready:
            results[name] = build(name)
            del imports[name]
    # File order is independent of the order of compilation.
    lines = [line for name in sorted(results) for line in results[name]]
    actual = "".join(line + "\n" for line in lines).encode("utf-8")
    sys.stdout.buffer.write(actual)
    sys.stdout.buffer.flush()
    if not lines or actual != (src / "AXIOMS.txt").read_bytes():
        sys.exit("Axiom reports differ from lean/AXIOMS.txt")
    print("PASS: %d modules, %d axiom reports" % (len(results), len(lines)))
PY
