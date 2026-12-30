"""Rebuild the tutorial window with Python 3 and rsvg-convert, using exact arithmetic."""
from fractions import Fraction
from pathlib import Path
from xml.sax.saxutils import escape
import csv
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]
# Real coordinates scaled by 4. Each point is i^phase times this real pair.
base = [(4,0),(0,4),(4,4),(2,0),(8,0),(2,2),(0,8),(0,2),(2,4),(4,2),(8,4),(4,8)]
names = ['E','G','J','A','B','C','D','N','K','H','L','M']
points = [(('','i','−','−i')[k]+name,x,y,k)
          for k in range(4) for name,(x,y) in zip(names,base)]
points.insert(1,('O',0,0,0))
points.extend([('P',1,0,0),('R',16,0,0)])

def contact(p,q):
    _,x,y,k = p
    _,u,v,l = q
    # i^(k-l) times a nonnegative real equals 1 only when the phases agree.
    return int(k == l and x*u+y*v == 16)

def rank(rows):
    a = [list(map(Fraction,row)) for row in rows]
    i = 0
    for col in range(len(a[0])):
        pivot = next((j for j in range(i,len(a)) if a[j][col]),None)
        if pivot is None:
            continue
        a[i],a[pivot] = a[pivot],a[i]
        for j in range(i+1,len(a)):
            if a[j][col]:
                scale = a[j][col]/a[i][col]
                a[j] = [u-scale*v for u,v in zip(a[j],a[i])]
        i += 1
    return i

def coord(n,k):
    if n==0:
        return '0'
    a = str(Fraction(n,4))
    if k%2:
        a = ('i' if n==4 else 'i/4' if n==1 else 'i/2' if n==2 else a+'i')
    return ('-' if k>=2 else '')+a

def save_csv(filename, rows):
    with (ROOT/filename).open('w',newline='',encoding='utf-8') as out:
        csv.writer(out).writerows(rows)

full = [[contact(p,q) for q in points] for p in points]
def window(n):
    return [row[:n] for row in full[:n]]
table = window(50)
ranks = [0] + [rank(window(n)) for n in range(1,52)]
assert ranks[1:5]==[1,1,2,3] and ranks[49:]==[48,48,50]
assert [sum(map(sum,window(n))) for n in (49,50,51)] == [136,136,138]
assert [j+1 for j,row in enumerate(table) if not any(row)]==[2,50]
assert len(set(map(tuple,table))) == 49
assert [j+1 for j,c in enumerate(full[50]) if c] == [50]
key = [(j,name,coord(x,k),coord(y,k)) for j,(name,x,y,k) in enumerate(points,1)]
save_csv('incidence-50.csv',table)
save_csv('incidence-50-key.csv',[('index','name','coordinate_1','coordinate_2')]+key[:50])

W,H = 1512,1740
paper,ink,soft,yes,blue,gold = '#0a1121','#fbf6ec','#bdcde4','#57edd0','#8bcbff','#ffca73'
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" aria-labelledby="title desc">',
       '<title id="title">A 50 by 50 window into Q</title>',
       '<desc id="desc">Each row and column refers to the same list of 50 points. The 136 filled cells mean yes. Rows 2 and 50 look blank, but an additional test at (4,0) distinguishes them.</desc>']
def box(x,y,w,h,fill,opacity=1):
    svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}" opacity="{opacity}"/>')
def label(x,y,t,size,fill=ink,align='start',bold=False,title=False):
    face = 'Georgia,DejaVu Serif,serif' if title else 'Avenir Next,DejaVu Sans,sans-serif'
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}" font-family="{face}" font-weight="{600 if bold else 400}" text-anchor="{align}" fill="{fill}">{escape(str(t))}</text>')
def dot(x,y,on,r,stroke='#4e617d'):
    style = f'fill="{yes}"' if on else f'fill="none" stroke="{stroke}" stroke-width="1.6"'
    svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" {style}/>')
box(0,0,W,H,paper)
label(56,79,'A 50 × 50 window into Q',58,title=True)
dot(1192,61,True,12)
label(1216,71,'Yes',30)
dot(1336,61,False,8,soft)
label(1360,71,'No',30)
label(59,133,'50 names     /     136 yeses     /     49 distinct visible rows     /     rank 48 over the rationals',29,soft)
step = 27
left,top = 103,221
side = step*50
def center(n):return (n-.5)*step
for i,color in [(2,blue),(50,gold)]:
    box(left-53,top+(i-1)*step,side+56,step,color,.135)
    box(left+(i-1)*step,top-39,step,39,color,.135)
for j in (0,13,25,37,49,50):
    box(left+j*step-1,top,2,side,'#40536d')
    box(left,top+j*step-1,side,2,'#40536d')
for i in range(1,51):
    col = {2:blue,50:gold}.get(i,soft)
    label(left+center(i),top-13,i,18,col,'middle',i in (2,50))
    label(left-26,top+center(i)+6.5,i,19,col,'middle',i in (2,50))
svg.append('<g id="entries">')
for i,row in enumerate(table,1):
    for j,value in enumerate(row,1):
        dot(left+center(j),top+center(i),value,9.7 if value else 4.1,{2:blue,50:gold}.get(i,'#4c607d'))
svg.append('</g>')
label(58,1644,'02    O = (0, 0)',31,blue,bold=True)
label(58,1691,'No point can give this row a yes.',28,soft)
label(748,1644,'50    P = (¼, 0)',31,gold,bold=True)
label(748,1691,'Its first yes appears when we add (4, 0).',28,soft)
svg.append('</svg>')
svgfile = ROOT/'incidence-50.svg'
svgfile.write_text('\n'.join(svg),encoding='utf-8')
subprocess.run(['rsvg-convert','-z','2',str(svgfile),'-o',str(svgfile.with_suffix('.png'))],check=True)
template = Path(__file__).with_name('incidence_window.html')
if template.exists():
    data = dict(key=key, ranks=ranks, q=full)
    (ROOT/'incidence-window.html').write_text(template.read_text().replace('/* DATA */',json.dumps(data,ensure_ascii=False)),encoding='utf-8')
