"""Assemble the conditional search replay from the files adjacent to this script."""
from pathlib import Path
from io import BytesIO
from zipfile import ZipFile
import argparse
import gzip
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
JOINT = "Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint."
SC = "Concise.ConstructiveScope."
ORIGINAL = "a77945854b1283715a13fc60b397c38a3626438e8efd40900017d1a8606be13e"
PRODUCT = "16852d3ac79f8f6c978d32bc787e7a0533247195339ec7781d1dbdf69c23eddb"
ROOTS = [JOINT + "bs_" + name for name in
         "scope_decide search_both search_local search_record return_derivation return_complete local_derivation local_complete".split()]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def as_json(doc):
    return json.dumps(doc, ensure_ascii=False, sort_keys=True, indent=1) + "\n"


def targets():
    raw = gzip.decompress((HERE / "original-audit.json.gz").read_bytes())
    require(sha(raw) == ORIGINAL, "historical search audit hash")
    old = json.loads(raw)
    require(old["newly_proved"] == [] and old["control_rejected"] and
            old["imports"] == old["trust"] == 0, "historical evidence")
    rows = old["targets"]
    require([r[:2] for r in rows] == [[SC + name, SC + "scOne_" + name]
            for name in ("complete", "derivation")], "expected two search targets")
    return rows


def read(name):
    return (HERE / name).read_text(encoding="utf-8")


def source():
    script = read("Search.lean")
    require(re.findall(r"^import (.*)$", script, re.M) == ["ReturnProdLine"], "imports")
    require([JOINT + n for n in re.findall(r"^#print axioms (\w+)$", script, re.M)] == ROOTS,
            "root checks in source")
    require([JOINT + n for n in re.findall(r"^theorem (bs_\w+)", script, re.M)] == ROOTS,
            "root declarations in source")
    def names(items):
        return "[" + ",".join("`" + s for s in items) + "]"
    old = ",".join("(`" + n + ",`" + a + "," + json.dumps(t,ensure_ascii=False) + ")"
                   for n, a, t in targets())
    call = "run_cmd runSearch " + names(ROOTS) + " " + names(read("forbidden.txt").splitlines()) + " [" + old + "]\n"
    return script.replace("import ReturnProdLine\n","import ReturnProdLine\nimport Lean\n",1) + "\n" + read("Audit.lean") + "\n" + call


def link_original():
    """Walk the single predecessor chain in memory, checking only the parent and leaf hashes."""
    parent = HERE.parent / "ReturnProduct.zip"
    require(sha(parent.read_bytes()) == PRODUCT, "parent archive hash")
    target = "work-intrinsic-observed-return/search/search-audit.json"
    for _ in range(52):
        with ZipFile(parent) as z:
            if target in z.namelist():
                require(z.read(target) == gzip.decompress((HERE / "original-audit.json.gz").read_bytes()),
                        "historical evidence differs from predecessor")
                return
            prior, = [f for f in z.namelist() if f.count("/") == 1 and f.endswith(".zip")]
            parent = BytesIO(z.read(prior))
    raise ValueError("missing historical audit in predecessor chain")


def run():
    src = source()
    cwd = HERE.parent
    link_original()
    cmd = ["sh", "lean.sh"]
    version = subprocess.check_output(cmd + ["--version"], cwd=cwd, text=True).strip()
    print("Running " + version, flush=True)
    proc = subprocess.run(cmd + ["-s", "131072", "--stdin"], cwd=cwd, text=True,
                          input=src, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = proc.stdout.splitlines()
    report = [line.removeprefix("SEARCH_REPORT ") for line in lines if line.startswith("SEARCH_REPORT ")]
    log = [line for line in lines if not line.startswith("SEARCH_REPORT ")]
    if proc.returncode or len(report) != 1:
        print("\n".join(log)[-6000:])
        raise RuntimeError("Kernel replay failed")
    require(log == ["'" + n + "' does not depend on any axioms" for n in ROOTS] +
            ["Corrupted proof rejected"], "unexpected Lean output")
    audit = json.loads(report[0])
    closure = {k: audit.pop(k) for k in ("entries","closures","source_imports")}
    # Indices address the sorted (name, owner, kind) table. Do not repeat
    # the long qualified names for every root.
    index = {row[0]: i for i, row in enumerate(closure["entries"])}
    closure["closures"] = [[root, [index[n] for n in names]] for root, names in closure["closures"]]
    closure_text = as_json(closure).encode()
    audit.update(lean=version, newly_proved=[], control_rejected=True,
                 input_sha256=sha(src.encode()), original_audit_sha256=ORIGINAL,
                 closure_sha256=sha(closure_text), parent_sha256=PRODUCT)
    return as_json(audit), "\n".join(log)+"\n", closure_text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save",action="store_true",help="write the checked evidence")
    args = parser.parse_args()
    audit, log, closure = run()
    if args.save:
        (HERE/"search-audit.json").write_text(audit)
        (HERE/"search-replay.log").write_text(log)
        (HERE/"closure.json.gz").write_bytes(gzip.compress(closure,mtime=0))
    else:
        require(read("search-audit.json")==audit and read("search-replay.log")==log and
                gzip.decompress((HERE/"closure.json.gz").read_bytes()) == closure,
                "saved and fresh reports differ")
    print("Fresh kernel replay verified.")


if __name__ == "__main__":
    main()
