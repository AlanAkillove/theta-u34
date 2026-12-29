"""Build the paired model in an empty directory and check reported dependencies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf8")
root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
subset = parser.add_mutually_exclusive_group()
subset.add_argument("--move", action="store_true",
                    help="audit only the independent partial labelled injection")
subset.add_argument("--core", action="store_true",
                    help="only the four-path proof, including the direct edge and diagonal")
args = parser.parse_args()


def proof_modules(move=False):
    """Follow the imports of the requested proof independently of examples."""
    seen = set()
    pending = ["Complement"] if move else ["SymmetricGap", "Graphic", "Theorem", "DirectEdge", "Obstruction"]
    while pending:
        name = pending.pop()
        if name in seen or name == "Init":
            continue
        seen.add(name)
        source = (root / (name + ".lean")).read_text(encoding="utf8")
        for line in source.splitlines():
            if line.startswith("import "):
                pending.extend(line.split("--")[0].split()[1:])
        if re.search(r"\bnative_decide\b|\bdecide\s+\+kernel\b", source):
            sys.exit("Review computation in the four-path proof: " + name)
    if "RunExample" in seen:
        sys.exit("Example certificates are outside the four-path proof")
    return seen


lean = os.environ.get("LEAN", "lean")
env = dict(os.environ, LEAN=lean)
with TemporaryDirectory() as build:
    env["LEAN_PATH"] = build
    modules = ("UnionPairs", "ClassCover", "Cyclic", "ClassSum", "BlockSum", "LabelMove", "Complement", "UnionClass", "Product",
               "SupportSplit", "Convolution", "Factors", "Generating", "CentralPaths",
               "ChainCoefficients", "BoundaryChains", "Allocation", "Slots", "Phases", "Bands",
               "Empty", "Inside", "Singleton", "Oriented", "MixedOne", "Layers",
               "Shell", "Packets", "Route", "RowGrid", "RowInterior", "RowSupport", "Range", "Active",
               "CentreTest", "Orbits", "Pointed", "Passive", "Donor", "MixedBound", "BoundaryGoal",
               "TwoFaces", "Double", "Relabel", "PassivePair", "Correction", "Factor", "Ordinary",
               "Reserve", "Slices", "Share", "Rates", "Six", "Permutation", "Closure",
               "AtTwo", "Theorem",
               "Incidence", "GraphicRank", "BinaryCycle", "Duality", "EdgeSets", "Graphic",
               "DirectEdge", "Obstruction",
               "SymmetricGap", "TwoEdge",
               "Scaled", "Drift", "Upper", "Lower", "CubicFloor", "Threshold",
               "Bisection", "Barriers", "Sharp", "Frequencies", "RayModel", "Rays",
               "Return", "Moments", "Variation", "AllRays", "ExactReturn",
               "Chord", "Ascent", "Phase", "Heron", "Geometry",
               "ManyPaths", "PathBudget", "PathWitness", "MovingPaths",
               "MarkedPath", "Adjacent", "DoubleLoss", "PowerPaths", "UniformTools",
               "DirectPowers", "RunExample", "Transfers", "Completion", "HighCorank", "LinearBound",
               "RatioOrder", "TwoProducts", "FullSlope", "Crossing", "UniformLinear",
               "UnitTail", "ExactPatterns", "Classification")
    if set(modules) != {p.stem for p in root.glob("*.lean")}:
        sys.exit("Module list differs from source files")
    core = proof_modules()
    direct = proof_modules(move=True)
    if direct - {"Complement", "LabelMove", "BlockSum", "ClassSum", "Cyclic", "ClassCover", "UnionPairs"}:
        sys.exit("Review new dependencies in the labelled move")
    if {"LabelMove","Complement"} & core:
        sys.exit("The partial labelled move is independent of the main theorem")
    if args.core or args.move:
        selected = direct if args.move else core
        modules = tuple(name for name in modules if name in selected)
    audited = 0
    endpoints = {"four_paths", "graphic_log_concave", "obstruction", "unique_failure", "failure_iff"}
    if args.move:
        endpoints.clear()
    if not args.core:
        endpoints.update({"Paired.Move." + name for name in
                          ("tryMove_spec", "move_spec", "injective", "remaining", "covered",
                           "paired_spec", "paired_inverse", "short_injection", "attempt_spec", "final_gap")})
    for name in modules:
        proc = subprocess.run([lean, "-o", str(Path(build) / (name + ".olean")),
                               name + ".lean"], cwd=root, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf8")
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
        if len(reports) != (root / (name + ".lean")).read_text(encoding="utf8").count("#print axioms"):
            sys.exit("Missing dependency report in " + name)
        audited += len(reports)
        endpoints.difference_update(re.findall(r"\.(\w+)' depends on axioms:", proc.stdout))
        if name in {"LabelMove", "Complement"}:
            endpoints.difference_update(re.findall(r"'(Paired\.Move\.\w+)' depends on axioms:", proc.stdout))
        for report in reports:
            extra = {x.strip() for x in report.split(",") if x.strip()} - {
                "propext", "Classical.choice", "Quot.sound"}
            if extra:
                sys.exit(f"Review dependencies in {name}: {extra}")

    if endpoints:
        sys.exit("Missing four-path statements: " + ", ".join(sorted(endpoints)))
    print(f"Checked {len(modules)} modules and {audited} axiom reports.")
