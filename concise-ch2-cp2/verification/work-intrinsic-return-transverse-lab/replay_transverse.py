"""Replay all local proofs and the conditional obstruction in an empty Lean kernel."""
import argparse
from pathlib import Path
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent
PRIOR = ROOT.parent / "work-intrinsic-return-contact-projection"
MODULES = ["ReturnTransverseLab" + unit for unit in
           ["Field", "Algebra", "Plane", "Turn", "Geometry", "Obstruction"]]


def digest(data):
    return hashlib.sha256(data.encode()).hexdigest()


def lean(*args, src=None):
    p = subprocess.run(["sh", "lean.sh", "-s", "131072", *args], cwd=ROOT, input=src,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        raise SystemExit(p.stdout[:5000])
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true", help="write fresh verified outputs")
    parser.add_argument("--rebuild", action="store_true", help="recompile each module first")
    args = parser.parse_args()
    roots = []
    files = {}
    for mod in MODULES:
        name = mod + ".lean"
        text = (ROOT / name).read_text()
        files[name] = digest(text)
        roots.extend(re.findall(r"^(?:theorem|def|abbrev|class) (\w+)", text, re.M))
        if args.rebuild:
            lean("-o", mod + ".olean", name)
    if len(roots) != len(set(roots)) or "separation" not in roots:
        raise SystemExit("Invalid local declarations")
    names = ["Concise.TransverseLab." + n for n in roots]
    tail = (PRIOR / "criterion-input.txt").read_text()
    tail = tail[tail.index("/-! Construct a new"):]
    tail = re.sub(r"private def directRoot := .*",
                  "private def directRoot := `Concise.TransverseLab.separation", tail)
    tail = tail.replace('moduleList "forbidden.txt"',
        'moduleList "../work-intrinsic-return-contact-projection/forbidden.txt"')
    tail = re.sub(r"let \(input, _\) ← collectChecked env .* blocked true",
                  "let (input, _) ← collectChecked env [" +
                  ", ".join("`" + n for n in names) + "] blocked true", tail)
    src = "import ReturnTransverseLabObstruction\nimport Lean\n\n"
    src += "".join("#print axioms " + n + "\n" for n in names)
    src += tail
    out = lean("--stdin", src=src)
    rows = [line for line in out.splitlines() if line.startswith("REDUCTION_NAMES ")]
    log = [line for line in out.splitlines() if not line.startswith("REDUCTION_NAMES ")]
    print("\n".join(line for line in log if "does not depend on any axioms" not in line)[:1000])
    if len(rows) != 1 or "Corrupted proof rejected" not in log:
        raise SystemExit("Kernel replay missing or invalid")
    checked = json.loads(rows[0][len("REDUCTION_NAMES "):])
    for n in names:
        if "'" + n + "' does not depend on any axioms" not in log or n not in checked:
            raise SystemExit("Missing axiom check or replay " + n)
    records = {"transverse-replay.log": "\n".join(log)+"\n",
               "transverse-replay.json": json.dumps(dict(source_sha256=files,
                   check_sha256=digest(src), roots=names, checked=checked), indent=2)+"\n"}
    for file, data in records.items():
        if args.save:
            (ROOT / file).write_text(data)
        elif data != (ROOT / file).read_text():
            raise SystemExit("Replay differs " + file)
    print(f"All {len(names)} local declarations replayed with empty axiom lists.")


if __name__ == "__main__":
    main()
