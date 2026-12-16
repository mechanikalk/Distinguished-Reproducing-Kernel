"""Recheck the separate bounded search and its quotient-free representation."""
from pathlib import Path
import json
import os
import tempfile
import subprocess

W = Path(__file__).resolve().parent
L = Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct")
run = (W / "ModelReplay.lean").read_text().split("  let mods :")[0]
run = run.replace("import ModelGeometry", "import CanonicalCode")
run += """  let data ← verifyFamily env [
    `Concise.FieldModel.Codes.same_code,
    `Concise.FieldModel.Codes.stable,
    `Concise.FieldModel.Codes.normalize_eq,
    `Concise.FieldModel.Codes.normalize_rep,
    `Concise.FieldModel.Codes.binary_normalize]
  IO.FS.writeFile "codes.json" data.pretty
"""
with tempfile.TemporaryDirectory(dir=W) as tmp:
    d = Path(tmp)
    env = dict(os.environ, LEAN_PATH=tmp, LEAN_SYSROOT=str(L))
    env.pop("LEAN_SRC_PATH", None)
    (d / "CanonicalCode.lean").write_bytes((W / "CanonicalCode.lean").read_bytes())
    (d / "Check.lean").write_text(run)
    for f in ["CanonicalCode", "Check"]:
        cmd = [str(L / "bin/lean"), "-DwarningAsError=true", "-R", tmp, f + ".lean", "-o", f + ".olean"]
        subprocess.run(cmd, check=True, env=env, cwd=d)
    report = json.loads((d / "codes.json").read_text())
    out = W / "codes.json"
    if out.exists():
        assert report == json.loads(out.read_text())
    else:
        out.write_text(json.dumps(report, indent=2) + "\n")

