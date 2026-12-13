"""Regenerate the included vector figures with python3 and reportlab."""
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
    for k, label in enumerate(("(e, f)", "(-f, e)", "(-e, -f)", "(f, -e)", "(e, f)")):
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
            put(c, x+51.75, y+6, "J", SLATE, "I", 9.2, "center")
    c.save()


def patterns():
    c=chart("patterns","A fork and a rectangle as common entries in two rows",130)
    for j,name in enumerate(["A fork", "A rectangle"]):
        x=4+j*249
        put(c,x+112,115,name,INK,"B",11,"center")
        for i,label in enumerate(["x","y"]):
            cy=83-i*53
            put(c,x+4,cy-3,label,SLATE,"I",11)
            for k in range(j+1):
                line(c,x+24,cy,x+96,56.5 if not j else 83-k*53,TEAL if k==0 else RUST,1.6)
            dot(c,x+24,cy,4.3,INK)
            put(c,x+143,cy-3,label,SLATE,"I",10,"center")
        for k in range(j+1):
            cx=x+96
            cy=56.5 if not j else 83-k*53
            col=TEAL if not k else RUST
            dot(c,cx,cy,4.4,col)
            put(c,cx+11,cy-3,"zw"[k],col,"I",11)
            tx=x+181+(k-.5*j)*38
            put(c,tx,99,"zw"[k],col,"I",10,"center")
            for yy in [83,30]:
                put(c,tx,yy-3,"yes",col,"B",10,"center")
        line(c,x+153,98,x+153,15)
        line(c,x+134,95,x+223,95)
        line(c,x+134,56.5,x+223,56.5)
        put(c,x+24,5,"Rows",SLATE,"V",8.6,"center")
        put(c,x+96,5,"Columns",SLATE,"V",8.6,"center")
        put(c,x+181,5,"Entries",SLATE,"V",8.6,"center")
    line(c,W/2,2,W/2,126,FAINT,.8)
    c.save()


def grid():
    c=chart("grid","Transferring height to the first axis",134)
    x0,y0=47,24
    def pt(x,y):
        return x0+x*43,y0+y*29
    for i in range(5):
        line(c,*pt(i,0),*pt(i,3.36))
    for j in range(4):
        line(c,*pt(0,j),*pt(5.1,j))
    line(c,*pt(0,0),*pt(5.1,0),SLATE,1)
    line(c,*pt(0,0),*pt(0,3.36),SLATE,1)
    line(c,*pt(0,0),*pt(3.43,3.43),SLATE,1.25)
    arrow(c,*pt(4,2),0,-57,TEAL,1.65,6)
    arrow(c,*pt(4,2),-86,0,RUST,1.65,6)
    arrow(c,*pt(2,2),0,-57,RUST,1.65,6)
    for a,b,txt,dx,dy,col in [(0,0,'o',-11,-14,INK),(1,0,'e',0,-15,INK),
            (0,1,'f',-13,-3,INK),(1,1,'corner',-15,9,SLATE),(2,0,'b',0,-15,RUST),
            (4,0,'a',0,-15,TEAL),(2,2,'D',-10,7,RUST),(4,2,'P',9,7,INK)]:
        dot(c,*pt(a,b),3.05,col)
        px,py=pt(a,b)
        put(c,px+dx,py+dy,txt,col,"I",10,"center")
    put(c,298,102,"Read the column",TEAL,"B",10.5)
    put(c,298,86,"Match P on the first axis.",INK,"V",9.6)
    put(c,298,59,"Transfer the height",RUST,"B",10.5)
    put(c,298,43,"Match P on the second axis at D.",INK,"V",9.6)
    put(c,298,28,"Read the first label of D.",INK,"V",9.6)
    c.save()


def arithmetic():
    c=chart("arithmetic","Two ways to combine the labels 2 and 3",142)
    for j in range(2):
        x,y=34+252*j,21
        put(c,x+79,128,["Addition","Multiplication"][j],INK,"B",10.6,"center")
        dx,dy,n,m=[(32,22,5,4),(68,14,2,6)][j]
        def pos(a,b):
            return x+a*dx,y+b*dy
        for a in range(n+1):
            line(c,*pos(a,0),*pos(a,m+.36),FAINT if a else SLATE)
        for b in range(m+1):
            line(c,*pos(0,b),*pos(n+.36,b),FAINT if b else SLATE)
        if j==0:
            line(c,*pos(.72,4.28),*pos(5,0),TEAL,1.5)
            arrow(c,*pos(2,3),96,-66,TEAL,2,7)
            dot(c,*pos(2,3),3.7,INK)
            dot(c,*pos(5,0),3,TEAL)
            put(c,*pos(2.32,3.15),"(2, 3)",INK,"V",9.6)
            labels=[(0,0,"0"),(2,0,"2"),(0,3,"3"),(5,0,"5")]
        else:
            line(c,*pos(0,0),*pos(2,6),RUST,1.6)
            arrow(c,*pos(1,3),68,42,RUST,2,7)
            dot(c,*pos(1,3),3.7,INK)
            dot(c,*pos(2,6),3,RUST)
            put(c,*pos(.3,3.45),"(1, 3)",INK,"V",9.6)
            put(c,*pos(2.12,5.79),"(2, 6)",RUST,"B",9.6)
            labels=[(0,0,"0"),(1,0,"1"),(2,0,"2"),(0,3,"3"),(0,6,"6")]
        for a,b,txt in labels:
            px,py=pos(a,b)
            put(c,px-(12 if b else 0),py-(3.3 if b else 14),txt,SLATE,"V",9.7,"center")
    line(c,241,5,241,135,FAINT)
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
            put(c,center-23,y+45,"p",RUST,"I",11,"center")
            put(c,center-46,y-30,"c",SLATE,"I",11,"right")
        else:
            put(c,center+28,y-48,"-p",RUST,"I",11,"center")
            put(c,center+45,y+26,"-c",SLATE,"I",11)
        dot(c,center,y,2.3,INK)
    arrow(c,W/2-36,54,72,0,INK,1.05,6)
    put(c,W/2,66,"Reverse p and c",INK,"B",9.5,"center")
    put(c,W/2,36,"Keep u fixed",TEAL,"V",9.3,"center")
    c.save()


if __name__ == "__main__":
    patterns()
    grid()
    arithmetic()
    cycle()
    reversal()
