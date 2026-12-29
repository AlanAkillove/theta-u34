"""Build the paired model in an empty directory and check reported dependencies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf8")
root = Path(__file__).resolve().parent
lean = os.environ.get("LEAN", "lean")
env = dict(os.environ, LEAN=lean)
with TemporaryDirectory() as build:
    env["LEAN_PATH"] = build
    modules = ("UnionPairs", "ClassCover", "Cyclic", "ClassSum", "BlockSum", "UnionClass", "Product",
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
        for report in reports:
            extra = {x.strip() for x in report.split(",") if x.strip()} - {
                "propext", "Classical.choice", "Quot.sound"}
            if extra:
                sys.exit(f"Review dependencies in {name}: {extra}")
