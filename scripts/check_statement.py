#!/usr/bin/env python3
"""Rebuild the Challenge away from all project oleans and compare the two exports.

Run with Python 3.11+ after building Challenge. This is a local check of import
isolation. Registry verification also authenticates its tools and dependencies.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import secrets
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
# The target list used by Lake/CLI/Check.lean in both Lean 4.37 builds.
PRIMITIVES = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()


def main() -> None:
    cfg = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if cfg["challenge_module"] != "Challenge" or "Quot.sound" not in cfg["permitted_axioms"]:
        raise SystemExit("Comparator settings changed")
    targets = (["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
               + cfg["theorem_names"] + cfg["permitted_axioms"] + PRIMITIVES)
    prefix = Path(subprocess.check_output(
        ["lake", "env", "lean", "--print-prefix"], cwd=ROOT, text=True).strip()).resolve()
    tool = prefix / "bin"
    lean = tool / ("lean.exe" if os.name == "nt" else "lean")
    exporter = tool / ("leanexport.exe" if os.name == "nt" else "leanexport")
    lake_path = subprocess.check_output(
        ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"],
        cwd=ROOT, text=True).strip()
    dirs = [(ROOT / d).resolve() for d in lake_path.split(os.pathsep) if d]
    trusted_paths = [d for d in dirs if d.is_relative_to((ROOT / ".lake/packages").resolve())
                     or d.is_relative_to(prefix)]
    # Use only the dependency paths in a fresh directory.
    # No project source path or project library directory is on this path.
    with tempfile.TemporaryDirectory(prefix="statement-") as temp:
        folder = Path(temp).resolve()
        fresh = "Standalone" + secrets.token_hex(12)
        statement = (ROOT / "Challenge.lean").read_bytes()
        env = dict(os.environ)
        env.pop("LEAN_SRC_PATH", None)
        env["LEAN_PATH"] = os.pathsep.join(map(str, trusted_paths))
        for module in ("Solution", "Palomar.Basic", "Challenge"):
            test = subprocess.run([lean, "--stdin"], input=f"module\nimport {module}\n",
                                  text=True, cwd=folder, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            if test.returncode == 0 or module.split(".")[0] not in test.stdout:
                raise SystemExit(f"Import isolation control failed for {module}")
            print("Project-free environment rejected import", module, flush=True)

        def rebuild(module: str) -> bytes:
            (folder / f"{module}.lean").write_bytes(statement)
            subprocess.run([lean, "-o", module + ".olean", module + ".lean"], check=True,
                           cwd=folder, env=env)
            paths = env["LEAN_PATH"] + os.pathsep + str(folder)
            return subprocess.check_output([exporter, module, "--", *targets],
                                           cwd=folder, env={**env, "LEAN_PATH": paths})

        isolated = rebuild("Challenge")
        renamed = rebuild(fresh)
        env["LEAN_PATH"] = os.pathsep.join(map(str, dirs))
        original = subprocess.check_output([exporter, "Challenge", "--", *targets],
                                           cwd=folder, env=env)
    if isolated != original:
        raise SystemExit("The isolated Challenge export differs from Lake's")
    print("The isolated and Lake-built Challenge exports are byte-identical.")
    print("Bytes", len(original))
    print("SHA-256", sha256(original).hexdigest())
    # The independent name test is stricter than comparing the type alone.
    # Private names and the deliberate hole's source label record the module.
    # This check reads the exports only. Comparator receives no rewritten data.
    label = json.dumps(fresh).encode()
    if renamed.replace(label, b'"Challenge"') != original:
        raise SystemExit("Unexpected difference under a fresh module name")
    print("A third export differs only in", renamed.count(label), "module name fields.")


if __name__ == "__main__":
    main()
