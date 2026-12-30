"""Typeset the eleven spoken scenes of ../squared-length.md on macOS.
Run with Python 3, ReportLab and rsvg-convert. No audio files are touched.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from xml.sax.saxutils import escape
import re
import subprocess
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

BASE = Path(__file__).resolve().parent
OUT = BASE / 'output/pdf/From the table to Pythagoras.pdf'
OUT.parent.mkdir(exist_ok=True, parents=True)
TMP = BASE / '.build/tmp/pdfs'
TMP.mkdir(exist_ok=True, parents=True)
W,H = A4
L = 46
MAXW = W-2*L
ink, navy, soft, teal, pale, rule = [
    colors.HexColor(c) for c in ('#182542','#0E1E34','#485F76','#006A65','#E9F5F2','#C7D6DD')]
font_dir = Path('/System/Library/Fonts/Supplemental')
for name in ['Georgia','Arial']:
    for suffix in ('',' Bold',' Italic',' Bold Italic'):
        pdfmetrics.registerFont(TTFont(name+suffix,str(font_dir/(name+suffix+'.ttf'))))
    pdfmetrics.registerFontFamily(name,normal=name,bold=name+' Bold',italic=name+' Italic',boldItalic=name+' Bold Italic')

def prose(source):
    s=re.sub(r'\[([^\]]+)\]\([^)]+\)',r'\1',source)
    s=re.sub(r'\$([^$]+)\$',lambda m:m[1].replace('^2','²').replace('=',' = ').replace('+',' + '),s)
    return re.sub(r'\*\*(.+?)\*\*',r'<b>\1</b>',escape(s))

def display(s):
    if 'underbrace' in s: return 'OA² + AC² = OC²               0.25 + 0.25 = 0.5'
    if 'tfrac' in s: return 'R(½ E, ½ E)    ↔    R(E, ½ × ½ E)'
    if 'qquad' in s: return 'R(x, x)   ↔   R(E, z)       for every admissible R'
    if 'longleftrightarrow' in s:
        c='A' if 'A' in s else 'Y'
        return f'R(C, {c})    ↔    R({c}, {c})'
    if 'longrightarrow' in s:
        return ('A + Y      →      A + D      →      D + D' if 'A+Y' in s
                else 'D + D      →      D + P      →      P + P')
    return {'OC^2=N(C)=0.5.':'OC² = N(C) = 0.5',r'\boxed{N(X+Y)=N(X)+N(Y)}.':'N(X + Y) = N(X) + N(Y)',
            r'\boxed{a^2+b^2=c^2}.':'a² + b² = c²'}[s[2:-2].strip()]

def sentence(c, src, top, scale=1):
    cue=src.startswith('*') and not src.startswith('**')
    if cue:src=src[1:-1]
    sz=(10.6 if cue else 12.15)*scale
    if '≈' in src:src=src.replace('≈ ','about ')
    st=ParagraphStyle('speech',fontName='Arial Italic' if cue else 'Georgia',
                      fontSize=sz,leading=sz*1.37, textColor=soft if cue else ink,splitLongWords=False)
    box=Paragraph(prose(src),st)
    _,h=box.wrap(MAXW-(14 if cue else 0),1000)
    if c:
        if cue:
            c.setStrokeColor(teal); c.setLineWidth(1.55)
            c.line(L+1,top-1.2,L+1,top-h+1.2)
        box.drawOn(c,L+(14 if cue else 0),top-h)
    return top-h-7*scale

def table(c,text,top,f):
    rows=[[v.strip() for v in s.strip('|').split('|')] for s in text.splitlines() if '---' not in s]
    sizes={2:[.5,.5],3:[.34,.33,.33],4:[.31,.22,.22,.25],5:[.32,.17,.17,.17,.17]}[len(rows[0])]
    if 'Question in' in text:sizes=[.4,.44,.16]
    dy=24*f
    top-=3
    for j,row in enumerate(rows):
        y=top-dy
        if c:
            c.setFillColor(navy if j==0 else pale if j==len(rows)-1 else colors.HexColor('#F4F7F9'))
            c.rect(L,y,MAXW,dy,fill=1,stroke=0)
            x=L
            for i,(width,v) in enumerate(zip(sizes,row)):
                w=MAXW*width;xc=x+w/2
                if v in ('○','●'):
                    c.setStrokeColor(teal if v=='●' else soft);c.setLineWidth(1.1);c.setFillColor(teal)
                    c.circle(xc,y+.5*dy,3.75*f,fill=int(v=='●'),stroke=1)
                else:
                    words=prose(v).replace('<b>','').replace('</b>','')
                    face='Arial Bold' if j==0 or '**' in v else 'Arial'
                    n=(10.3 if j==0 else 11.6)*f
                    n=min(n,n*(w-14)/pdfmetrics.stringWidth(words,face,n))
                    c.setFillColor(colors.white if j==0 else soft if v=='hidden' else ink)
                    c.setFont(face,n);c.drawCentredString(xc,y+dy/2-.34*n,words)
                x+=w
            c.setStrokeColor(rule);c.setLineWidth(.45);c.line(L,y,W-L,y)
        top=y
    return top-11*f

src=(BASE.parent/'squared-length.md').read_text().split('\n---\n')[0]
blocks=re.split(r'(?m)^## \d+\. ',src)
scenes={}
for i,b in enumerate(blocks[1:],1):
    h,tail=b.split('\n',1)
    scenes[i]=[('title',str(i).zfill(2)+'    '+h)]+[('body',s) for s in tail.strip().split('\n\n')]
assert len(scenes)==11
pivot=next(i for i,(_,s) in enumerate(scenes[9]) if s.startswith('Now use the copying'))
pages=[scenes[1]+scenes[2],scenes[3]+scenes[4],scenes[5],scenes[6],
       scenes[7],scenes[8],scenes[9][:pivot],[('title','09    Change one step at a time')]+scenes[9][pivot:],
       scenes[10],scenes[11]]
pages[0].insert(0,('intro',blocks[0].strip().split('\n\n')[-1]))
pages[0].insert(1,('body','*The revised scene at 2:20 begins on page 3.*'))
pages[3].append(('paths',''))
pages[6].insert(5,('bridge',''))
pages[9].insert(-3,('triangle',''))
pages[9].insert(-2,('figure','direct-length.svg'))
parts=['A question on the diagonal','How the table measures','The shortcut','Two equal steps','Perpendicularity',
       'One row, two squares','A shared test','Adding the readings','Arbitrary steps','The theorem']
def layout(c,page,f,imgs):
    y=H-64
    if page==0:
        if c:
            c.setFillColor(navy);c.setFont('Georgia',28);c.drawString(L,y-27,'The length of a yes')
            c.setFont('Arial Bold',12.5);c.setFillColor(teal);c.drawString(L,y-49,'From a table of relationships to Pythagoras')
        y-=65
    for kind,s in pages[page]:
        if kind=='title':
            num,t=s.split('    ',1)
            if y<H-64:y-=8*f
            size=min(22*f,22*(MAXW-40)/pdfmetrics.stringWidth(t,'Georgia',22))
            if c:
                c.setFillColor(teal);c.setFont('Arial Bold',13);c.drawString(L,y-size,num)
                c.setFillColor(navy);c.setFont('Georgia',size);c.drawString(L+33,y-size,t)
            y-=size+15*f
        elif kind=='paths':
            if c:
                for i in range(2):
                    x=L+45+i*254
                    c.setLineWidth(3.2);c.setStrokeColor(teal)
                    c.line(x,y-96,x+76,y-96)
                    c.setStrokeColor(colors.HexColor('#725591'));c.line(x+76,y-96,x+76*(2-i),y-96+76*i)
                    if i:
                        c.setStrokeColor(navy);c.setLineWidth(1.4);c.line(x,y-96,x+76,y-20)
                    c.setFont('Georgia Italic',11.5);c.setFillColor(ink)
                    for a,dx,dy in [('O',0,112),('A',76,112),('C' if i else 'E',76*(2-i),112-76*i-28*i)]:
                        c.drawCentredString(x+dx,y-dy,a)
                    c.setFont('Arial Bold',11);c.setFillColor(teal)
                    c.drawCentredString(x+76,y-138,['OE² = 1','OC² = 0.5'][i])
            y-=148
        elif kind=='bridge':
            if c:
                x=L+42; base=y-119; side=99
                c.setStrokeColor(soft);c.setLineWidth(1.15)
                c.line(x,base,x+side,base);c.line(x,base,x,base+side)
                c.setDash(3,3)
                c.line(x,base+side,x+side,base+side);c.line(x+side,base,x+side,base+side)
                c.setDash();c.setStrokeColor(teal);c.setLineWidth(2)
                c.line(x,base,x+side,base+side)
                for n,u,v,dx,dy in [('O',0,0,-8,-13),('E',1,0,0,-14),('A',.5,0,0,-14),
                                    ('P',.25,0,0,-14),('G',0,1,-11,-3),('Y',0,.5,-11,-4),
                                    ('D',.25,.25,-9,4),('C',.5,.5,-10,5),('J',1,1,10,0)]:
                    px=x+side*u;py=base+side*v
                    c.setFillColor(teal if n in 'DCJ' else ink)
                    c.circle(px,py,3,stroke=0,fill=1)
                    c.setFont('Georgia Italic',12);c.drawCentredString(px+dx,py+dy,n)
                tx=L+215
                for j,(t,u) in enumerate([('The shared axis','O, D, C and J lie on the same line.'),
                                           ('Row C','A, Y and D give the same reading.'),
                                           ('Row E','D matches P, the quarter mark.')]):
                    c.setFont('Arial Bold',10.5);c.setFillColor(teal);c.drawString(tx,y-28-j*41,t)
                    c.setFont('Georgia',11.4);c.setFillColor(ink);c.drawString(tx,y-44-j*41,u)
            y-=149
        elif kind=='triangle':
            if c:
                x=L+98;z=y-101;u=12
                pts=[(0,0),(3,0),(3,4)]
                for i,(a,b) in enumerate(pts):
                    r,t=pts[(i+1)%3]; dx=t-b;dy=a-r
                    p=c.beginPath();p.moveTo(x+u*a,z+u*b)
                    for v,w in [(r,t),(r+dx,t+dy),(a+dx,b+dy)]:
                        p.lineTo(x+u*v,z+u*w)
                    p.close()
                    c.setFillColor([colors.HexColor('#FFF0CE'),colors.HexColor('#EAE5F8'),pale][i])
                    c.setStrokeColor(navy);c.setLineWidth(1);c.drawPath(p,stroke=1,fill=1)
                    c.setFont('Georgia Bold',12);c.setFillColor(ink)
                    c.drawCentredString(x+u*(a+r+dx)/2,z+u*(b+t+dy)/2-4,['9','16','25'][i])
                c.setFillColor(teal);c.setFont('Georgia',18);c.drawString(L+232,y-62,'3² + 4² = 5²')
                c.setFillColor(ink);c.setFont('Arial',12)
                c.drawString(L+232,y-88,'Squared direct length      25 square units')
                c.drawString(L+232,y-109,'Direct length                     5 units')
            y-=151
        elif kind=='figure' or s.startswith('!['):
            name=s if kind=='figure' else 'direct-length.svg'
            ratio=396/1080 if name.startswith('direct') else 500/1040
            w=MAXW*min(1,f*1.035)
            if c:c.drawImage(imgs[name],(W-w)/2,y-w*ratio-3,width=w,height=w*ratio,mask='auto')
            y-=w*ratio+15
        elif s.startswith('|'):
            y=table(c,s,y,f)
        elif s.startswith('$$'):
            m=display(s)
            strong='boxed' in s or '0.5' in m
            dy=(49 if strong else 37)*f
            if c:
                c.setFillColor(teal if strong else pale);c.rect(L,y-dy,MAXW,dy,stroke=0,fill=1)
                c.setFillColor(colors.white if strong else teal)
                face='Arial' if any(k in m for k in '↔→') else 'Georgia'
                sz=(19 if strong else 15)*f
                if 'a²' in m:sz=24
                c.setFont(face,sz);c.drawCentredString(W/2,y-dy/2-.31*sz,m)
            y-=dy+10*f
        else:y=sentence(c,s,y,f)
    return y

def make():
    with TemporaryDirectory(dir=TMP) as tmp:
        imgs={}
        for name in ['direct-length.svg']:
            dest=Path(tmp)/(name+'.png')
            subprocess.run(['rsvg-convert','-w','2000',str(BASE.parent/name),'-o',str(dest)],check=True)
            imgs[name]=str(dest)
        c=Canvas(str(OUT),pagesize=A4)
        c.setTitle('The length of a yes | From a table of relationships to Pythagoras')
        c.setAuthor('Row matching tutorial')
        for i,part in enumerate(parts):
            f=1.10
            while layout(None,i,f,imgs)<55:f-=.01
            print('page',i+1,'scale',round(f,2),'bottom',round(layout(None,i,f,imgs)))
            assert f>=.80
            c.bookmarkPage('p'+str(i));c.addOutlineEntry(part,'p'+str(i))
            c.setFillColor(teal);c.setFont('Arial Bold',9.4);c.drawString(L,H-34,'THE LENGTH OF A YES')
            c.setFillColor(soft);c.setFont('Arial',10.5);c.drawRightString(W-L,H-34,part)
            c.setStrokeColor(rule);c.line(L,H-46,W-L,H-46);c.line(L,45,W-L,45)
            c.setFont('Arial',9.1);c.drawString(L,28,'Narration and visual directions     /     From the table to Pythagoras')
            c.drawRightString(W-L,28,f'{i+1}   /   {len(parts)}')
            layout(c,i,f,imgs)
            c.showPage()
        c.save()
if __name__=='__main__': make()
