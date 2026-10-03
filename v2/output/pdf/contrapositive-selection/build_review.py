#!/usr/bin/env python3
"""Package the separately checked alternative route as a review PDF."""
from pathlib import Path
import hashlib
import io
import json
import re
import subprocess
import zipfile

from pypdf import PdfReader, PdfWriter

root = Path(__file__).resolve().parents[3]
folder = Path(__file__).resolve().parent
temp = root / "tmp/pdfs/contrapositive-selection"
checks = root / "tmp/contrapositive-selection"
record = json.loads((folder / "verification.json").read_text())
assert record["passed"]
for name, expected in record["source_hashes"].items():
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == expected, name

temp.mkdir(parents=True, exist_ok=True)
for _ in range(2):
    result = subprocess.run(
        ["/Library/TeX/texbin/pdflatex", "-interaction=nonstopmode", "-halt-on-error",
         f"-output-directory={temp}", str(folder / "review.tex")],
        cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    (temp / "build.log").write_text(result.stdout)
    if result.returncode:
        raise SystemExit(result.stdout)
texlog = (temp / "review.log").read_text()
assert not re.search(r"Overfull|Missing character|^!", texlog, re.M)

archive = io.BytesIO()
sources = [
    "Drk/Papers/NoFreeParameters/ContrapositiveSelection.lean",
    "checks/ContrapositiveSelectionChecks.lean",
    "checks/ContrapositiveMatrixBridge.lean.inc",
    "scripts/check_contrapositive_matrix_bridge.py",
    "papers/no-free-parameters/contrapositive-selection.md",
    "output/pdf/kernel-state-tests/IsotropicSelection.lean",
    "output/pdf/contrapositive-selection/review.tex",
    "output/pdf/contrapositive-selection/build_review.py",
    "output/pdf/contrapositive-selection/verification.json",
]
with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED) as bundle:
    for name in sources:
        bundle.write(root / name, name)
    for name in ["checks.log", "matrix-bridge.log", "make-check.log"]:
        bundle.write(checks / name, f"verification-logs/{name}")

writer = PdfWriter()
writer.clone_document_from_reader(PdfReader(temp / "review.pdf"))
writer.add_attachment("contrapositive-selection-sources.zip", archive.getvalue())
writer.add_attachment("verification.json", (folder / "verification.json").read_bytes())
writer.add_metadata({"/Title": "DRK: a shorter contrapositive selection route",
                     "/Author": "DRK / FPL v2 review",
                     "/Subject": "Separate conditional kernel-defect selection proof; original route preserved"})
output = root / "output/pdf/drk-contrapositive-selection.pdf"
with output.open("wb") as stream:
    writer.write(stream)
reader = PdfReader(output)
assert len(reader.pages) == 3
assert len(reader.outline) == 3
assert len(reader.attachments) == 2
text = "\n".join(page.extract_text() for page in reader.pages)
for label in ["A.1", "A.2", "A.3", "A.4"]:
    assert text.count(f"FOL {label}") == 1, label
assert text.count("English.") == 4
summary = {
    "path": str(output.relative_to(root)), "pages": 3, "bookmarks": 3,
    "attachments": list(reader.attachments), "fol_english_pairs": 4,
    "sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
    "visual_review": "Pending final-file render; inspect all three pages before delivery."
}
(folder / "pdf-verification.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
