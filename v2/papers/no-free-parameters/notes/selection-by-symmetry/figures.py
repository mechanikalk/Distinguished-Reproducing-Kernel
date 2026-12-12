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


def reversal():
    c = chart("double-reversal", "Only the two perpendicular axes reverse", 112)
    for center, sign in [(104, 1), (W-104, -1)]:
        y = 54
        for dx, dy in [(59,0),(-18,40),(-39,-26)]:
            line(c,center-dx,y-dy,center+dx,y+dy,FAINT,.83)
        arrow(c,center,y,59,0,TEAL,2.5,7)
        put(c,center+66,y-4,"u",TEAL,"I",11)
        arrow(c,center,y,-18*sign,40*sign,RUST,2.4,6.8)
        arrow(c,center,y,-39*sign,-26*sign,SLATE,1.9,6.6)
        if sign==1:
            put(c,center-23,y+45,"a",RUST,"I",11,"center")
            put(c,center-46,y-30,"c",SLATE,"I",11,"right")
        else:
            put(c,center+28,y-48,"-a",RUST,"I",11,"center")
            put(c,center+45,y+26,"-c",SLATE,"I",11)
        dot(c,center,y,2.3,INK)
    arrow(c,W/2-36,54,72,0,INK,1.05,6)
    put(c,W/2,66,"Reverse a and c",INK,"B",9.5,"center")
    put(c,W/2,36,"Keep u fixed",TEAL,"V",9.3,"center")
    c.save()


def moments():
    c = chart("moments","An average on the unit ball determines each coefficient",118)
    # In the squared moduli of two complex coordinates, volume is uniform
    # on s,t >= 0, s+t < 1. A vertical strip has height 1-s.
    x,y,w,h=34,20,132,84
    tri=c.beginPath()
    tri.moveTo(x,y)
    tri.lineTo(x+w,y)
    tri.lineTo(x,y+h)
    tri.close()
    c.setFillColor(HexColor("#E1F0ED"))
    c.drawPath(tri,fill=1,stroke=0)
    t=.4
    xt=x+w*t
    line(c,xt,y,xt,y+h*(1-t),RUST,3.6)
    line(c,x,y,x+w+4,y,SLATE,1)
    line(c,x,y,x,y+h+3,SLATE,1)
    line(c,x,y+h,x+w,y,TEAL,1.4)
    put(c,x-8,y-4,"0",SLATE,"V",9.6,"right")
    put(c,x-8,y+h-3,"1",SLATE,"V",9.6,"right")
    put(c,x+w,y-14,"1",SLATE,"V",9.6,"center")
    put(c,xt,y-14,"t",RUST,"I",10.2,"center")
    put(c,x-14,y+h/2-2,"q",SLATE,"I",10.8,"center")
    line(c,xt-5,y+.5*h*(1-t),xt-15,y+.5*h*(1-t),RUST,.7)
    put(c,xt-18,y+.5*h*(1-t)-3,"1 - t",RUST,"I",10,"right")
    left=241
    cols=[267,342,437]
    for pos,label in zip(cols,["Power k","Average of t", "Coefficient"]):
        put(c,pos,98,label,SLATE,"B",9.25,"center")
    put(c,374,103,"k",SLATE,"B",6.25)
    for row,(k,avg,coeff) in enumerate([("0","1","1"),("1","1/3","3"),("2","1/6","6"),("3","1/10","10")]):
        yy=77-20*row
        line(c,left,yy+13,W-3,yy+13,FAINT,.7)
        for key,pos,value in zip(range(3),cols,(k,avg,coeff)):
            put(c,pos,yy,value,TEAL if key==2 else INK,"B" if key==2 else "V",10.2,"center")
    line(c,left,10,W-3,10,FAINT,.7)
    c.save()


if __name__ == "__main__":
    reversal()
    cycle()
    moments()
