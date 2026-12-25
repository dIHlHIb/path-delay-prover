"""Rebuild in a fresh directory and compare every axiom report with AXIOMS.txt.

Run through ../check.sh. LEAN selects the executable for Lean 4.19.0.
Large finite tables are evaluated by native code. When cc is present the
definitions in Path.lean are first compiled with it. LEAN_ONLY=1 skips this
and uses Lean's interpreter, which is much slower.
"""
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
lean = shutil.which(os.environ.get("LEAN", "lean"))
if not lean:
    raise SystemExit("Set LEAN to the executable for Lean 4.19.0")
allowed = {"propext", "Classical.choice", "Quot.sound"}
native = set("""
Delay.Path.chain_table Delay.Path.chain_delay Delay.Path.point_table Delay.Path.point_delay
Delay.Path.ramp_table Delay.Path.ramp_delay
""".split())
ban = (r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|opaque|partial|"
       r"notation|infix[lr]?|postfix|prefix|syntax|macro|macro_rules|elab|"
       r"elab_rules|run_tac|run_cmd|ofReduceBool|ofReduceNat|csimp)\b")
order = ["Path", "Examples", "Interface"]

def supply(target):
    for name in ("chain", "point", "ramp"):
        shutil.copyfile(root / "data" / (name + ".txt"), target / (name + ".txt"))


def check(top):
    version = subprocess.check_output([lean, "--version"], text=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Use Lean 4.19.0")
    print(version.strip(), flush=True)
    work = top / "lean"
    work.mkdir()
    (top / "data").mkdir()
    supply(top / "data")
    env = dict(os.environ, LEAN_PATH="lean", LEAN_NUM_THREADS="1")
    if sorted(order) != sorted(p.stem for p in root.glob("*.lean")):
        raise SystemExit("Unexpected list of Lean files")
    seen, reports, plugin = set(), [], []
    for mod in order:
        src = (root / (mod + ".lean")).read_text()
        code = re.sub(r"--[^\n]*", " ", re.sub(r"/-.*?-/", " ", src, flags=re.S))
        hit = re.search(ban, code.replace("#print axioms", ""))
        if hit:
            raise SystemExit(f"Unexpected source in {mod}: {hit.group()}")
        (work / (mod + ".lean")).write_text(src)
        print("Checking", mod, flush=True)
        result = subprocess.run([lean, "-j1", "--root=lean", "-DwarningAsError=true", *plugin,
                                 "-o", f"lean/{mod}.olean", "-c", f"lean/{mod}.c", f"lean/{mod}.lean"], cwd=top, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        if result.returncode or "sorry" in result.stdout:
            raise SystemExit("Check failed in " + mod)
        lines = [s for s in result.stdout.splitlines()
                 if "depends on axioms:" in s or "does not depend on any axioms" in s]
        if len(lines) != len(re.findall(r"^#print axioms ", src, re.M)):
            raise SystemExit("Missing axiom report in " + mod)
        for line in lines:
            deps = set(re.findall(r"[\w.]+", line.partition("depends on axioms:")[2]))
            if "Lean.ofReduceBool" in deps:
                seen.add(line.split("'")[1])
                deps.remove("Lean.ofReduceBool")
            if deps - allowed:
                raise SystemExit("Unexpected axiom in " + line)
        reports.extend(lines)
        if mod == "Path" and shutil.which("cc") and os.environ.get("LEAN_ONLY") != "1":
            home = subprocess.check_output([lean, "--print-prefix"], text=True).strip()
            subprocess.run(["cc", "-O1", "-fPIC", "-shared", *(["-undefined", "dynamic_lookup"] if os.uname().sysname == "Darwin" else []), "-I", home + "/include",
                            "Path.c", "-o", "Path.so"], cwd=work, check=True)
            plugin = ["--plugin=" + str(work / "Path.so")]
    if seen != native:
        raise SystemExit("Unexpected native proof dependencies")
    if "\n".join(reports) + "\n" != (root / "AXIOMS.txt").read_text():
        raise SystemExit("Axiom report differs from AXIOMS.txt")
    print("Lean checks passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory).resolve())
