"""Build the manuscript: ReportLab cover, LaTeX mathematics, pypdf assembly."""
from pathlib import Path
import subprocess
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pypdf import PdfReader, PdfWriter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TMP = ROOT / "tmp/pdfs/kernel-state-tests"
TMP.mkdir(parents=True, exist_ok=True)
OUT = ROOT / "output/pdf/drk-kernel-state-evolution-tests.pdf"
for name, file in [
    ("MSBody", "Times New Roman.ttf"),
    ("MSBold", "Times New Roman Bold.ttf"),
    ("MSItalic", "Times New Roman Italic.ttf"),
    ("MSSans", "Arial.ttf"),
    ("MSSansBold", "Arial Bold.ttf"),
]:
    pdfmetrics.registerFont(TTFont(name, "/System/Library/Fonts/Supplemental/" + file))
pdfmetrics.registerFontFamily("MSBody", normal="MSBody", bold="MSBold", italic="MSItalic", boldItalic="MSBold")

ink, teal, muted = map(HexColor, ["#203341", "#196D72", "#53616B"])
c = canvas.Canvas(str(TMP / "cover.pdf"), pagesize=(612,792))
c.setTitle("Kernel Reproduction, Evolving States, and a Dimension-Sensitive Euler Test")
c.setFillColor(teal)
c.setFont("MSSansBold", 10)
c.drawString(55, 736, "DRK / FPL v2")
c.setFillColor(muted)
c.setFont("MSSans", 9)
c.drawRightString(557,736,"WORKING MANUSCRIPT  |  26 SEPTEMBER 2026")
c.setStrokeColor(teal)
c.setLineWidth(1.2)
c.line(55,722,557,722)

def para(text, y, size=11.5, leading=16, font="MSBody", color=ink, width=502):
    p = Paragraph(text, ParagraphStyle("p",fontName=font,fontSize=size,leading=leading,textColor=color))
    _, h = p.wrap(width, 700)
    p.drawOn(c,55,y-h)
    return y-h

y = para("Kernel Reproduction,<br/>Evolving States, and a<br/>Dimension-Sensitive Euler Test", 686,
         size=29, leading=33.5, font="MSBold")
y = para("Exact state and array experiments on complex hyperbolic balls", y-19,
         size=12.5, leading=17, color=muted)
y = para("ABSTRACT", y-34, size=9, leading=13, font="MSSansBold", color=teal)
abstract = (
    "We collect explicit tests of exact kernel reproduction and evolving carried content in the "
    "DRK / FPL framework. With a fixed canonical Bergman kernel and its reproducing measure, "
    "we evaluate constant states, half-turn symmetry, asymmetric and prime-valued samples, "
    "evolving matrices of sizes two through five, and arrays with three and four indices. "
    "An idempotent projection permits no changing content on a predecessor-closed domain, "
    "whereas determinant-one kernel symmetries give recursive evolution with periodic or "
    "aperiodic discrete orbits. These positive examples extend to higher complex dimensions. "
    "A separate calculation tests a two-term Euler return with one distinguished phase rate "
    "and a common, trace-balanced rate on the full horizontal complement. This return "
    "preserves the kernel in complex dimension two and produces an explicit, nonconstant "
    "kernel defect in every higher complex dimension. We give exact dimension-three and "
    "dimension-four values and the checked bridge from the existing Euler algebra to its "
    "matrix representation. Lean bridges now construct the canonical return's inverse and "
    "local charts, prove kernel, section and fixed-distance preservation, and connect verified "
    "whole-state formulas to recursive admitted covering through the datum's predecessors. "
    "An input audit identifies the remaining construction needed for a complete CH2 cover "
    "of an arbitrary state's intrinsic evaluation geometry."
)
y = para(abstract,y-9,size=11.4,leading=15.6)

y -= 25
c.setFillColor(HexColor("#EFF5F5"))
c.rect(55,y-75,502,75,fill=1,stroke=0)
c.setFillColor(teal)
c.rect(55,y-75,2,75,fill=1,stroke=0)
p = Paragraph(
    "<b>Verification</b><br/>Exact rational checks, two Lean companions, and three geometry modules. "
    "The analytic arguments, verified statements, and hypotheses are identified separately. "
    "No post-evaluation scalar normalization is used.",
    ParagraphStyle("box",fontName="MSBody",fontSize=10.8,leading=14.5,textColor=ink)
)
_,h = p.wrap(476,70)
p.drawOn(c,68,y-11-h)
y -= 98
para("Reading order: setup and static tests, pp. 2-4; evolving states and arrays, pp. 5-8; "
     "Euler defect and selection, pp. 9-12; geometry, covering bridges and input audit, pp. 13-18; "
     "verification and sources, pp. 19-20.",
     y,size=9.6,leading=13,color=muted)
c.setStrokeColor(HexColor("#D8E1E3"))
c.setLineWidth(.4)
c.line(55,49,557,49)
c.setFillColor(muted)
c.setFont("MSSans",8)
c.drawString(55,35,"Mathematical working draft  /  For review and further formalization")
c.drawRightString(557,35,"1")
c.save()

for i in range(2):
    r = subprocess.run(["/Library/TeX/texbin/pdflatex","-interaction=nonstopmode","-halt-on-error",
                        "-output-directory",str(TMP),str(HERE/"manuscript.tex")],
                       cwd=HERE,text=True,capture_output=True)
    (TMP/f"latex-run-{i+1}.txt").write_text(r.stdout+r.stderr)
    if r.returncode:
        print((r.stdout+r.stderr)[-6000:])
        raise SystemExit(r.returncode)

writer = PdfWriter()
writer.clone_document_from_reader(PdfReader(TMP/"manuscript.pdf"))
writer.insert_page(PdfReader(TMP/"cover.pdf").pages[0],index=0)
writer.add_outline_item("Title and abstract",0)
writer.add_metadata({"/Title":"Kernel Reproduction, Evolving States, and a Dimension-Sensitive Euler Test",
                     "/Author":"DRK / FPL v2 working manuscript",
                     "/Subject":"Exact state tests; kernel defects; verified covering bridges and remaining spatial identification",
                     "/Keywords":"DRK, FPL, Bergman kernel, complex hyperbolic space, Euler return, Lean",
                     "/Creator":"ReportLab and LaTeX; assembled with pypdf"})
for name in ["IsotropicEulerDefect.lean","IsotropicSelection.lean","check_exact.py","exact-checks.json","verification.json"]:
    file = HERE/name
    if file.exists():
        writer.add_attachment(name,file.read_bytes())
for relative in [
    "Drk/Papers/NoFreeParameters/GeometricReturn.lean", "checks/GeometricReturnChecks.lean",
    "Drk/Papers/NoFreeParameters/KernelGeometryCover.lean", "checks/KernelGeometryCoverChecks.lean",
    "checks/kernel-geometry-cover-verification.json",
    "Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean", "checks/KernelGeometryBridgeChecks.lean",
    "checks/kernel-geometry-bridge-verification.json",
    "papers/no-free-parameters/kernel-geometry-cover.md",
    "papers/no-free-parameters/kernel-geometry-bridge.md",
]:
    file = ROOT/relative
    writer.add_attachment(file.name,file.read_bytes())
with OUT.open("wb") as f:
    writer.write(f)
reader = PdfReader(OUT)
print(f"Created {OUT} ({len(reader.pages)} pages)")
log = (TMP/"manuscript.log").read_text()
for line in log.splitlines():
    if "Overfull" in line or "Underfull" in line or "Warning" in line:
        print(line)
