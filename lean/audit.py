"""Build the Lean project and audit transitive axiom dependencies for every public theorem."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess


ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent / "data"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def project_sources():
    return [ROOT / "MoeStraggler.lean", *sorted((ROOT / "MoeStraggler").glob("*.lean"))]


def verify_declarations(files, output):
    declared = set()
    for path in files:
        source = path.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", source):
            raise SystemExit(f"Unexpected proof escape in {path.name}")
        declared.update(
            "MoeStraggler." + name
            for name in re.findall(r"^(?:theorem|lemma) (\w+)", source, re.MULTILINE)
        )

    seen = {}
    for name, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        seen[name] = {dep.strip() for dep in deps.split(",") if dep.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        seen[name] = set()
    if declared != set(seen):
        raise SystemExit(f"Audit coverage mismatch: {declared.symmetric_difference(seen)}")
    for name, deps in seen.items():
        if deps - ALLOWED:
            raise SystemExit(f"Unexpected dependencies for {name}: {deps - ALLOWED}")
    return len(seen)


def replay(files, lake, env, version):
    # Keep each module in its own process. Bulk replay shares imported environments.
    prefix = subprocess.check_output(
        [lake, "env", "lean", "--print-prefix"], cwd=ROOT, env=env, text=True
    ).strip()
    lean = Path(prefix) / "bin" / "lean"
    driver = ROOT / "replay_module.lean"
    replay_env = dict(env, LEAN_NUM_THREADS="1")
    replay_env["LEAN_PATH"] = subprocess.check_output(
        [lake, "env", "printenv", "LEAN_PATH"], cwd=ROOT, env=env, text=True
    ).strip()

    digests = {path: hashlib.sha256(path.read_bytes()).hexdigest() for path in files}

    def check(path):
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        output = subprocess.check_output(
            [lean, driver], cwd=ROOT, env=dict(replay_env, MOE_REPLAY_MODULE=name), text=True
        )
        if f"Kernel replayed {name}" not in output.splitlines():
            raise RuntimeError(f"Missing kernel replay receipt for {name}: {output}")
        print(f"Replayed {name}", flush=True)
        return f"{name}  {digests[path]}"

    with ThreadPoolExecutor(max_workers=2) as workers:
        lines = list(workers.map(check, files))
    if project_sources() != files or any(
        hashlib.sha256(path.read_bytes()).hexdigest() != digests[path] for path in files
    ):
        raise RuntimeError("Lean source changed during replay. Run the audit again.")
    result = f"Kernel replay passed for {len(lines)} project modules."
    (DATA / "lean_kernel_replay.txt").write_text(
        version + "\nlake-manifest.json  " + hashlib.sha256((ROOT / "lake-manifest.json").read_bytes()).hexdigest()
        + "\nModule and SHA-256 of its Lean source\n" + "\n".join(lines) + "\n" + result + "\n"
    )
    print(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also replay each compiled module in a separate Lean kernel process")
    args = parser.parse_args()
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    env = dict(os.environ)
    env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
    DATA.mkdir(parents=True, exist_ok=True)
    files = project_sources()

    subprocess.run([lake, "build"], cwd=ROOT, env=env, check=True)
    output = subprocess.check_output(
        [lake, "env", "lean", "MoeStraggler/Audit.lean"], cwd=ROOT, env=env, text=True
    )
    count = verify_declarations(files, output)
    version = subprocess.check_output(
        [lake, "env", "lean", "--version"], cwd=ROOT, env=env, text=True
    ).strip()
    summary = f"Verified {count} public theorems. Allowed axioms: {sorted(ALLOWED)}"
    (DATA / "lean_audit.txt").write_text(version + "\n" + output + summary + "\n")
    print(summary, flush=True)
    if args.replay:
        replay(files, lake, env, version)


if __name__ == "__main__":
    main()
