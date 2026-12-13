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


from check_examples import (ROWS, COLS, YES, PAIRING, CUBIC, EDGES, REBUILT,
                            BITS, check, pairing, turn)
ICE = "#E1F1EC"
PEACH = "#FFE9D8"
MIST = "#F3F7F8"
WHITE = "#FFFFFF"


def tile(c, x, y, w, h, fill, edge=None):
    c.setFillColor(HexColor(fill))
    if edge:
        c.setStrokeColor(HexColor(edge))
        c.setLineWidth(1.15)
    c.rect(x, y, w, h, fill=1, stroke=int(bool(edge)))


def center(c, x, y, t, color=INK, face="V", size=10.3):
    put(c, x, y-.345*size, t, color, face, size, "center")


def matrix(c, x, top, rows, cols, entries, corner="", *,
           green=(), selected=None, w=46, h=21.5, number=10):
    """Keep the headings in the same order for all views of the example."""
    y = top - h
    l = x + 31
    right = l + len(cols)*w
    tile(c, x, y, right-x, h, MIST)
    tile(c, x, y-len(rows)*h, 31, h*len(rows), MIST)
    center(c, x+15.5, y+h/2, corner, SLATE, "B", 10)
    for j, name in enumerate(cols):
        col = RUST if selected and selected[1]==j else INK
        center(c, l+(j+.5)*w, y+h/2, str(name), col, "I" if str(name).isalpha() else "B", 10.5)
    for i,name in enumerate(rows):
        col = RUST if selected and selected[0]==i else INK
        center(c, x+15.5, y-(i+.5)*h, str(name), col, "I" if str(name).isalpha() else "B", 10.5)
        for j, entry in enumerate(entries[i]):
            ax,ay = l+j*w,y-(i+1)*h
            hit=(i,j) in green
            target=(i,j)==selected
            ink = RUST if target else TEAL if hit else SLATE
            if hit or target:
                tile(c,ax+.7,ay+.7,w-1.4,h-1.4, PEACH if target else ICE)
            if isinstance(entry, bool):
                symbol(c, ax+w/2, ay+h/2, entry, target, min(h*.218,4.5))
                continue
            v=str(entry).replace("-", "−")
            fs=min(number, (w-6)/pdfmetrics.stringWidth(v, "B", 1))
            center(c,ax+w/2,ay+h/2, v, ink, "B" if hit or target else "V",fs)
    bottom=y-h*len(rows)
    for i in range(len(rows)+1):
        line(c,x,y-i*h,right,y-i*h,SLATE if i==0 else FAINT,.68 if i==0 else .52)
    for j in range(len(cols)+1):
        line(c,l+j*w,bottom,l+j*w,top,SLATE if j==0 else FAINT,.68 if j==0 else .52)
    if selected:
        i,j=selected
        c.setLineWidth(1.25)
        c.setStrokeColor(HexColor(RUST))
        c.rect(l+j*w+1,y-(i+1)*h+1,w-2,h-2,stroke=1,fill=0)


def symbol(c, x, y, yes, highlight=False, radius=4.25):
    """Open and filled marks retain their meaning without colour."""
    if yes:
        dot(c, x, y, radius, RUST if highlight else TEAL)
    else:
        c.setLineWidth(1.25 if highlight else 1)
        c.setStrokeColor(HexColor(RUST if highlight else SLATE))
        c.setFillColor(HexColor(WHITE))
        c.circle(x, y, radius-.5, stroke=1, fill=1)


def graph(c, positions, edges, *, accent=(), r=10, emphasized=()):
    """Use different vertex shapes for the two copies of the point set."""
    for a,b in sorted(edges):
        assert a in ROWS and b in COLS
        changed=(a,b) in accent
        line(c,*positions[a],*positions[b],RUST if changed else TEAL,
             2.75 if changed else 1.7)
    for a,(x,y) in positions.items():
        if a in ROWS:
            tile(c,x-r,y-r,2*r,2*r,RUST if a in emphasized else INK)
            ink=WHITE
        else:
            ink=RUST if a in emphasized else TEAL
            c.setLineWidth(1.3)
            c.setStrokeColor(HexColor(ink))
            c.setFillColor(HexColor(PEACH if a in emphasized else ICE))
            c.circle(x,y,r,fill=1,stroke=1)
        center(c,x,y,a,ink,"I",10.5 if r<10 else 11.3)


def incidence():
    c=chart("answers","One table and the eight edges of its incidence graph",164)
    center(c,116,153,"The comparison table",INK,"B",10.9)
    center(c,369,153,"The same answers as a graph",INK,"B",10.9)
    matrix(c,1,134,list(ROWS),list(COLS),YES,"Q",selected=(0,4),w=39.5,h=21.5)
    line(c,242,4,242,160,FAINT,.8)
    pos={"A":(265,120), "u":(316,120), "P":(367,120), "w":(418,120), "S":(469,120),
         "v":(367,69), "D":(367,18), "t":(418,18), "B":(469,18), "e":(265,18)}
    graph(c,pos,EDGES,emphasized=("P","e"),r=10.8)
    c.save()


def window():
    hits={(i,j) for i in range(5) for j in range(5) if YES[i][j]}
    states = [
        ("pairing", "The same pairs, now measured by the pairing", "h", PAIRING,
         ("Read the shaded cells", "Each filled circle gives −1.", "All other values differ from −1."),
         ("Row P, column e", "The first label of P is 2.", "The pairing reads out 2.")),
        ("cubic", "The scalar labels of the point table", "K+", CUBIC,
         ("Read the shaded cells", "Each −1 has become zero.", "Each zero gives an edge."),
         ("Row P, column e", "Add 1 to 2 and cube.", "The axis label is 27."))]
    for name,title,corner,data,one,two in states:
        c=chart(name,title,145)
        matrix(c,2,141,list(ROWS),list(COLS),data,corner,green=hits,selected=(0,4),w=49,h=22.5)
        for dy,(heading,a,b),ink in ((110,one,TEAL),(46,two,RUST)):
            line(c,307,dy+9,307,dy-30,ink,1.8)
            put(c,318,dy,heading,ink,"B",10.3)
            put(c,318,dy-16,a,INK,"V",9.6)
            put(c,318,dy-29,b,INK,"V",9.6)
        c.save()


def patterns():
    c=chart("patterns","The path becomes a four-cycle when A meets w",108)
    for k,head in enumerate(["Three filled circles", "One extra edge"]):
        x=k*250+4
        center(c,x+113,98,head,INK,"B",10.45)
        entries=[[YES[list(ROWS).index(a)][list(COLS).index(b)] for b in "uw"] for a in "PA"]
        entries[1][1]=bool(k)
        matrix(c,x,80,"PA","uw",entries,"Q",selected=(1,1),w=37,h=24)
        pos={"u":(x+143,69),"P":(x+209,69),"A":(x+143,19),"w":(x+209,19)}
        edges={(a,b) for i,a in enumerate("PA") for j,b in enumerate("uw") if entries[i][j]}
        graph(c,pos,edges,accent={("A","w")},r=9.6)
    line(c,W/2,3,W/2,105,FAINT,.9)
    c.save()


def truth():
    c=chart("truth","From the same relation to truth values and binary signals",147)
    center(c,115,136,"The original marks",INK,"B",10.7)
    center(c,370,136,"The incidence indicator",INK,"B",10.7)
    for x,entries,corner in [(2, YES, "Q"),(257,BITS,"I")]:
        matrix(c,x,121,list(ROWS),list(COLS),entries,corner,selected=(0,4),
               green={(i,j) for i,row in enumerate(YES) for j,v in enumerate(row) if v},
               w=39.4,h=19.5)
    arrow(c,234,60,18,0,SLATE,.85,4.4)
    c.save()


def restored():
    """Compute the right panel independently after turning both headings."""
    after=[[((1+pairing(turn(x),turn(y)))**3 == 0) for y in COLS.values()]
           for x in ROWS.values()]
    assert after == REBUILT == YES
    c=chart("restored","Original and regenerated marks after a quarter turn",139)
    for x,entries,corner,head in [(2,YES,"Q","Original comparisons"),
                                  (257,after,"Q'","Recovered after one turn")]:
        center(c,x+114,129,head,INK,"B",10.7)
        matrix(c,x,114,list(ROWS),list(COLS),entries,corner,selected=(0,4),
               w=39.4,h=18.4)
    line(c,W/2,2,W/2,136,FAINT,.9)
    c.save()

def coordinates():
    c=chart("labels","Reading a pair of labels from the marked axes",143)
    def at(a,b):
        return (28+51*a,21+32*b)
    for j in range(4):
        line(c,*at(j,0),*at(j,3.62),SLATE if not j else FAINT)
        line(c,*at(0,j),*at(4.2,j),SLATE if not j else FAINT)
    line(c,*at(0,0),*at(3.53,3.53),SLATE,1.25)
    arrow(c,*at(2,3),0,-96,TEAL,1.7,6.4)
    arrow(c,*at(2,3),51,0,RUST,1.7,6.4)
    arrow(c,*at(3,3),0,-96,RUST,1.7,6.4)
    for a,b,name,dx,dy,ink in (
        (0,0,"o",-11,-11,INK),(1,0,"e",0,-12,INK),(0,1,"f",-12,0,INK),
        (1,1,"corner",-17,13,SLATE),(2,3,"P",-7,11,INK),(2,0,"A",0,-12,TEAL),
        (3,3,"D",11,-11,RUST),(3,0,"B",0,-12,RUST)):
        x,y=at(a,b)
        dot(c,x,y,3,ink)
        center(c,x+dx,y+dy,name,ink,"I",10.3)
    put(c,267,116,"First label",TEAL,"B",10.5)
    put(c,267,99,"P matches A on the first axis.",INK,"V",9.7)
    put(c,267,72,"Second label",RUST,"B",10.5)
    put(c,267,55,"P matches D on the second axis.",INK,"V",9.7)
    put(c,267,40,"D matches B on the first axis.",INK,"V",9.7)
    put(c,267,14,"We can now call P the pair (A, B).",INK,"B",9.6)
    c.save()


def arithmetic():
    for j,name in enumerate(["addition","multiplication"]):
        c=chart(name,"A drawing computes the entry at row 2, column 3",154)
        x,y=25,23
        dx,dy,n,m=[(34,26,5,4),(79,17.8,2,6)][j]
        def pos(a,b):
            return x+a*dx,y+b*dy
        for a in range(n+1):
            line(c,*pos(a,0),*pos(a,m+.28),FAINT if a else SLATE)
        for b in range(m+1):
            line(c,*pos(0,b),*pos(n+.34,b),FAINT if b else SLATE)
        if j==0:
            line(c,*pos(.72,4.28),*pos(5,0),TEAL,1.35)
            arrow(c,*pos(2,3),3*dx,-3*dy,TEAL,2,7)
            dot(c,*pos(2,3),3.6,INK)
            dot(c,*pos(5,0),3.5,RUST)
            put(c,*pos(2.23,3.1),"P = (2, 3)",INK,"V",9.6)
            put(c,*pos(4.97,.39),"S",RUST,"I",10)
            labels=[(0,0,"0"),(2,0,"2"),(0,3,"3"),(5,0,"5")]
        else:
            line(c,*pos(0,0),*pos(2,6),TEAL,1.6)
            arrow(c,*pos(1,3),dx,3*dy,TEAL,2,7)
            dot(c,*pos(1,3),3.6,INK)
            dot(c,*pos(2,6),3.5,RUST)
            put(c,*pos(.27,3.32),"(1, 3)",INK,"V",9.8)
            put(c,*pos(1.34,6.18),"(2, 6)",RUST,"B",9.8)
            labels=[(0,0,"0"),(1,0,"1"),(2,0,"2"),(0,3,"3"),(0,6,"6")]
        for a,b,txt in labels:
            px,py=pos(a,b)
            center(c,px-(11 if b else 0),py-(0 if b else 12),txt,SLATE,"V",9.6)
        line(c,232,9,232,141,FAINT,.8)
        v=list(range(4))
        data=[[a*b if j else a+b for b in v] for a in v]
        matrix(c,256,142,v,v,data,["+", "×"][j],green=[(3,2)],selected=(2,3),w=48.5,h=24)
        c.save()


def triangle():
    c=chart("triangle","Original and projected vertices in separate scales",126)
    center(c,111,115,"Original vertices",INK,"B",10.6)
    center(c,370,115,"Projected vertices",INK,"B",10.6)
    line(c,240,3,240,123,FAINT,.8)
    for x,y,base,height,ink,shade in ((205,37,-180,30,TEAL,ICE),(309,82,112,-56,RUST,PEACH)):
        f=c.beginPath()
        f.moveTo(x,y)
        f.lineTo(x+base,y)
        f.lineTo(x+base,y+height)
        f.close()
        c.setFillColor(HexColor(shade))
        c.drawPath(f,stroke=0,fill=1)
        line(c,x,y,x+base,y+height,ink,1)
        line(c,x+min(0,base)-12,y,x+max(0,base)+12,y,SLATE,.66)
        arrow(c,x,y,base,0,ink,1.7,6)
        arrow(c,x+base,y,0,height,ink,1.7,6)
        dot(c,x,y,2.7,ink)
        dot(c,x+base,y+height,2.7,ink)
    center(c,205,22,"2",TEAL,"B")
    center(c,25,22,"−4",TEAL,"B")
    center(c,52,82,"(−4, 1)",TEAL,"V")
    line(c,115,32,115,46,SLATE,.8)
    center(c,115,22,"−1",SLATE,"V")
    center(c,309,95,"2/3",RUST,"B")
    center(c,421,95,"4/3",RUST,"B")
    center(c,405,11,"(4/3, −1/3)",RUST,"V")
    center(c,10,54,"1",TEAL,"V")
    center(c,443,53,"−1/3",RUST,"V")
    c.save()


def projective():
    """X2 = 0, real coordinates. Both panels use the same scale."""
    c=chart("projective","Lines through the origin and the ball in a real slice",124)
    line(c,W/2,3,W/2,120,FAINT,.85)
    for x,head in [(119,"Adding the missing direction"),(367,"Selecting the negative lines")]:
        center(c,x,115,head,INK,"B",10.45)
        line(c,x-107,80,x+107,80,SLATE,.85)
        line(c,x,7,x,90,FAINT,.8)
        line(c,x-107,28,x+107,28,FAINT,.85)
        put(c,x-107,85,"height 1",SLATE,"V",8.8)
        put(c,x-29,14,"O",INK,"I",9.5,"right")
    line(c,12,28,226,28,RUST,1.85)
    put(c,221,13,"height 0",RUST,"V",9.15,"right")
    for a in (-.6,1.33):
        line(c,119-19*a,9,119+70*a,98,TEAL,1.6)
        dot(c,119+52*a,80,3.4,TEAL)
    put(c,130,87,"X",TEAL,"I",10.2)
    line(c,141,89,181,82,TEAL,.6)
    for a in (-1,1):
        c.setDash(3,2)
        line(c,367-19*a,9,367+71*a,99,SLATE,.85)
        c.setDash()
        center(c,367+52*a,67, "−1" if a<0 else "1",SLATE,"V",9.3)
    for a in (-.62,.48):
        line(c,367-19*a,9,367+63*a,91,TEAL,1.35)
    line(c,315,80,419,80,TEAL,3.2)
    for x in (315,419):
        dot(c,x,80,4,TEAL)
        dot(c,x,80,2.55,WHITE)
    center(c,367,97,"|a| < 1",TEAL,"I",10)
    for x in (119,367):
        dot(c,x,28,3.2,INK)
    c.save()


if __name__ == "__main__":
    check()
    incidence()
    window()
    patterns()
    truth()
    restored()
    projective()
    coordinates()
    arithmetic()
    triangle()
    cycle()
