"""Regenerate the three included vector figures with python3 and reportlab."""
from math import atan2, degrees
from pathlib import Path
import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

OUT = Path(__file__).resolve().with_name("figures")
OUT.mkdir(exist_ok=True)
W = 486.72
INK, TEAL, RUST = "#172E42", "#00675D", "#A24820"
FAINT, SLATE = "#CFDCDC", "#455E70"
for face, file in (("V", "Vera"), ("B", "VeraBd"), ("I", "VeraIt")):
    pdfmetrics.registerFont(TTFont(face, str(Path(reportlab.__file__).parent / "fonts" / (file + ".ttf"))))


def chart(name, title, h):
    c = Canvas(str(OUT / (name + ".pdf")), pagesize=(W, h), invariant=True)
    c.setTitle(title)
    c.setAuthor("Karl J. Kreder III")
    c.setLineJoin(1)
    c.setLineCap(1)
    return c


def line(c, x, y, x1, y1, col=FAINT, width=.6):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(width)
    c.line(x, y, x1, y1)


def put(c, x, y, t, col=INK, font="V", size=9, align="left"):
    c.setFont(font, size)
    c.setFillColor(HexColor(col))
    {"left": c.drawString, "right": c.drawRightString, "center": c.drawCentredString}[align](x, y, t)


def dot(c, x, y, r, col):
    c.setFillColor(HexColor(col))
    c.circle(x, y, r, stroke=0, fill=1)


def arrow(c, x, y, dx, dy, col, width, head):
    c.saveState()
    c.translate(x, y)
    c.rotate(degrees(atan2(dy, dx)))
    length = (dx*dx + dy*dy)**.5
    line(c, 0, 0, length-.6*head, 0, col, width)
    c.setFillColor(HexColor(col))
    p = c.beginPath()
    p.moveTo(length, 0)
    p.lineTo(length-head, head*.45)
    p.lineTo(length-head, -head*.45)
    p.close()
    c.drawPath(p, stroke=0, fill=1)
    c.restoreState()


def readings():
    c = chart("readings", "Self-comparisons on a complex line", 158)
    X = lambda r: 36+640*r
    Y = lambda k: 34+126*(k-1)
    put(c, 1, 147, "Self-comparison", SLATE, "B", 9.4)
    for j in range(5):
        v = 1 + j*.2
        line(c, X(0), Y(v), X(.5), Y(v))
        put(c, X(0)-9, Y(v)-3, f"{v:.1f}", SLATE, "V", 9, "right")
    for j in range(6):
        r = j/10
        line(c, X(r), Y(1), X(r), Y(1.8))
        put(c, X(r), 19, f"{r:.1f}", SLATE, "V", 9, "center")
    put(c, X(.25), 3.5, "Distance from the origin in chart coordinates", SLATE, "V", 9, "center")
    for sign, col, name, val in [(1, TEAL, "Positive sign", "25/16"), (-1, RUST, "Negative sign", "16/9")]:
        p = c.beginPath()
        p.moveTo(X(0), Y(1))
        for j in range(1, 251):
            r = j/500
            y = Y((1+sign*r*r)**(2*sign))
            p.lineTo(X(r), y)
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(2)
        if sign < 0:
            c.setDash(5, 3)
        c.drawPath(p, stroke=1, fill=0)
        c.setDash()
        dot(c, X(.5), y, 3, col)
        line(c, X(.5)+6, y, 369, y, col, .8)
        put(c, 375, y-3, name, col, "B", 9.1)
        put(c, W-1, y-3, val, col, "V", 9.1, "right")
    dot(c, X(0), Y(1), 2.2, INK)
    c.save()


def shift():
    c = chart("bounds", "The two tests give disjoint requirements for the same magnitude", 59)
    x0, x1, x2 = 22, W/2, W-22
    line(c, x0, 25, x2, 25, "#9FB1B7", 1)
    line(c, x0, 25, x1, 25, TEAL, 4)
    put(c, (x0+x1)/2, 41, "Allowed by the unit anchor", TEAL, "B", 9.6, "center")
    put(c, W-4, 41, "Required by a third direction", RUST, "B", 9.6, "right")
    for x, col, value in [(x0, TEAL, "0"), (x1, TEAL, "1/2"), (x2, RUST, "1")]:
        dot(c, x, 25, 4.4, col)
        put(c, x, 5, value, col, "B", 10, "center")
    c.save()


def cycle():
    c = chart("frame-cycle", "The two ordered frame directions over four events", 86)
    for k, label in enumerate(("(u, b)", "(-b, u)", "(-u, -b)", "(b, -u)", "(u, b)")):
        x, y = 36.36+103.5*k, 49
        line(c, x-25, y, x+25, y)
        line(c, x, y-25, x, y+25)
        c.circle(x, y, 22)
        c.saveState()
        c.translate(x, y)
        c.rotate(-90*k)
        arrow(c, 0, 0, 22, 0, TEAL, 2.4, 6.7)
        arrow(c, 0, 0, 0, 22, RUST, 2, 6.7)
        dot(c, 0, 0, 1.6, INK)
        c.restoreState()
        put(c, x, 5, label, INK, "I", 10.3, "center")
        if k < 4:
            arrow(c, x+35, y, 33.5, 0, SLATE, .85, 4.6)
            put(c, x+51.75, y+6, "Q", SLATE, "I", 9.2, "center")
    c.save()


if __name__ == "__main__":
    readings()
    shift()
    cycle()
