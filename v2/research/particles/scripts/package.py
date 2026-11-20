#!/usr/bin/env python3
"""Write a cache-free portable ZIP only for the currently verified source set."""
from pathlib import Path
import hashlib
import json
import sys
import tempfile
import zipfile

from verify_sources import ROOT, verify


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 scripts/package.py /absolute/output.zip")
    output = Path(sys.argv[1]).resolve()
    current = verify()
    report = json.loads((ROOT / "verification/last-run.json").read_text())
    if not report.get("success") or report["source_digest"] != current["source_digest"]:
        raise RuntimeError("Run scripts/check.py successfully on this source set first")
    inventory = report["premise_inventory"]
    if hashlib.sha256((ROOT / inventory["path"]).read_bytes()).hexdigest() != inventory["sha256"]:
        raise RuntimeError("Premise inventory changed after verification")
    dependencies = report["proof_dependency_audit"]
    if hashlib.sha256((ROOT / dependencies["path"]).read_bytes()).hexdigest() != dependencies["sha256"]:
        raise RuntimeError("Proof-dependency report changed after verification")
    manifest = json.loads((ROOT / "sources/manifest.json").read_text())
    paths = sorted(set(manifest["files"]) | {"sources/manifest.json",
                   "verification/last-run.json", "verification/build.log", "verification/axioms.log",
                   "verification/premises.json", "verification/premises.log",
                   "verification/proof-dependencies.json", "verification/dependency-guard-tests.log"})
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=output.parent, delete=False) as stream:
        temporary = Path(stream.name)
    try:
        with zipfile.ZipFile(temporary, "w", zipfile.ZIP_DEFLATED) as archive:
            for rel in paths:
                archive.write(ROOT / rel, "particles/" + rel)
        with zipfile.ZipFile(temporary) as archive:
            if archive.testzip() is not None:
                raise RuntimeError("ZIP integrity failed")
            for rel in paths:
                data = archive.read("particles/" + rel)
                if data != (ROOT / rel).read_bytes():
                    raise RuntimeError(f"Archive byte mismatch: {rel}")
                if rel in manifest["files"] and hashlib.sha256(data).hexdigest() != manifest["files"][rel]:
                    raise RuntimeError(f"Archive source hash mismatch: {rel}")
            if json.loads(archive.read("particles/verification/last-run.json")) != report:
                raise RuntimeError("Verification report changed during packaging")
            if json.loads(archive.read("particles/sources/manifest.json")) != manifest:
                raise RuntimeError("Source manifest changed during packaging")
            if hashlib.sha256(archive.read("particles/" + inventory["path"])).hexdigest() != inventory["sha256"]:
                raise RuntimeError("Archived premise inventory differs from verified inventory")
            if hashlib.sha256(archive.read("particles/" + dependencies["path"])).hexdigest() != dependencies["sha256"]:
                raise RuntimeError("Archived proof-dependency report differs from verified report")
        if verify()["source_digest"] != current["source_digest"]:
            raise RuntimeError("Sources changed during packaging")
        temporary.replace(output)
    finally:
        temporary.unlink(missing_ok=True)
    digest = hashlib.sha256(output.read_bytes()).hexdigest()
    output.with_suffix(output.suffix + ".sha256").write_text(f"{digest}  {output.name}\n")
    print(json.dumps({"archive": str(output), "files": len(paths), "sha256": digest}, indent=2))


if __name__ == "__main__":
    main()
