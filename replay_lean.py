"""Replay the Lean 4.37.1 proof with lake, leanchecker, lean4export, and nanoda_bin."""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "Mu2Rank11.distance",
    "Mu2Rank11.basis_slice",
    "Mu2Rank11.reciprocal",
    "Mu2Rank11.Frame.threshold",
    "Mu2Rank11.Frame.orbit",
    "Mu2Rank11.no13",
    "Mu2Rank11.no19",
    "Mu2Rank11.fourDiv",
    "Mu2Rank11.bad24",
    "Mu2Rank11.bad28",
    "Mu2Rank11.allOne",
    "Mu2Rank11.codeDirect",
    "Mu2Rank11.mu2_11_ge32",
    "Mu2Rank11.Units.half",
    "Mu2Rank11.Units.gram",
    "Mu2Rank11.Units.defect_bound",
    "Mu2Rank11.Common.splitDefect",
    "Mu2Rank11.Common.compress",
    "Mu2Rank11.Common.fixedRank",
    "Mu2Rank11.Common.compatibility",
    "Mu2Rank11.Common.frameBound",
    "Mu2Rank11.TowerCheck.nine",
    "Mu2Rank11.TowerCheck.twelve",
]


def run(cmd, cwd, env, stdout_file=None):
    kwargs = {"cwd": str(cwd), "env": env}
    if os.name == "nt":
        kwargs["creationflags"] = 0x4000
    if stdout_file is not None:
        with open(stdout_file, "wb") as f:
            proc = subprocess.run(cmd, stdout=f, stderr=subprocess.PIPE, **kwargs)
        if proc.returncode != 0:
            sys.stderr.buffer.write(proc.stderr)
            sys.exit(proc.returncode)
        return ""
    proc = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8",
                          errors="replace", **kwargs)
    if proc.returncode != 0:
        sys.stdout.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        sys.exit(proc.returncode)
    return proc.stdout + proc.stderr


def main():
    parser = argparse.ArgumentParser(description="Build and kernel-check Mu2Rank11.")
    parser.add_argument("--skip-nanoda", action="store_true",
                        help="skip lean4export + nanoda_bin replay")
    parser.add_argument("--project-dir", default=str(Path(__file__).resolve().parent),
                        help="path to the Lean project root")
    args = parser.parse_args()

    root = Path(args.project_dir).resolve()
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")

    ver = run(["lean", "--version"], root, env).strip()
    print(ver)
    if "4.37.1" not in ver:
        sys.exit("Expected Lean 4.37.1")

    build_out = run(["lake", "build", "Mu2Rank11", "Mu2Rank11.Axioms"], root, env)
    print(build_out)
    if "sorryAx" in build_out or "native_decide" in build_out:
        sys.exit("Forbidden axiom or native_decide detected")

    found = {}
    for line in build_out.splitlines():
        m = re.search(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            name = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            found[name] = axs
            if not axs.issubset(STANDARD_AXIOMS):
                sys.exit(f"Non-standard axioms for {name}: {axs}")

    missing = [t for t in EXPECTED_THEOREMS if t not in found]
    if missing:
        sys.exit(f"Missing axiom reports for: {missing}")
    print(f"Axiom check passed for all {len(EXPECTED_THEOREMS)} theorems.")

    run(["lake", "env", "leanchecker", "-v", "--fresh", "Mu2Rank11.Axioms"], root, env)
    print("leanchecker --fresh Mu2Rank11.Axioms: PASS")

    exporter = shutil.which("lean4export") or shutil.which("leanexport")
    if not args.skip_nanoda and shutil.which("nanoda_bin") and exporter:
        with tempfile.TemporaryDirectory(prefix="mu2rank11_nanoda_") as td:
            ex = Path(td) / "mu2rank11.export"
            cfg = Path(td) / "nanoda.json"
            run(["lake", "env", exporter, "Mu2Rank11.Axioms", "--", *EXPECTED_THEOREMS],
                root, env, stdout_file=ex)
            cfg.write_text(json.dumps({
                "export_file_path": str(ex),
                "num_threads": 2,
                "permitted_axioms": sorted(STANDARD_AXIOMS),
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            }), encoding="utf-8")
            out = run(["nanoda_bin", str(cfg)], root, env)
            print(out.strip())
            print("nanoda_bin replay: PASS")

    print("Lean replay complete (EXIT=0)")


if __name__ == "__main__":
    main()
