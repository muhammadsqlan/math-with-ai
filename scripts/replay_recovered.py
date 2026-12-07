"""Replay the recovered Lean sources and audit the named declarations."""
import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(command, **kwargs):
    result = subprocess.run(command, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, **kwargs)
    print(result.stdout, end="", flush=True)
    if result.returncode or re.search(r"uses 'sorry'|\bsorryAx\b", result.stdout):
        raise SystemExit(f"Lean check failed for {command}")
    return result.stdout


def audit(name, source, env):
    output = run(["lean", "--stdin"], cwd=source.parent, env=env,
                 input=f"import {source.stem}\n#print axioms {name}\n")
    if f"'{name}' does not depend on any axioms" in output:
        return
    match = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]+)\]", output)
    if not match or set(a.strip() for a in match[1].split(",")) - STANDARD_AXIOMS:
        raise SystemExit(f"Unexpected axiom report for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not re.search(rf"\bversion {re.escape(args.version)}\b", run(["lean", "--version"])):
        raise SystemExit(f"Expected Lean {args.version}")
    cases = [c for c in json.loads((ROOT / "lean/recovered.json").read_text())
             if c["lean"] == args.version]
    if not cases:
        raise SystemExit("No proofs registered for this version")
    libraries = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    for case in cases:
        output = args.output.resolve() / case["id"]
        output.mkdir(parents=True, exist_ok=False)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output), *libraries]))
        for module in case["modules"]:
            source = ROOT / module["path"]
            if hashlib.sha256(source.read_bytes()).hexdigest() != module["sha256"]:
                raise SystemExit(f"Digest mismatch for {source}")
            print(f"Checking {module['path']}", flush=True)
            run(["lean", "-o", str(output / f"{source.stem}.olean"), source.name],
                cwd=source.parent, env=env)
            for name in module["declarations"]:
                audit(name, source, env)
    print(f"Replayed {len(cases)} research entries with Lean {args.version}.")


if __name__ == "__main__":
    main()
