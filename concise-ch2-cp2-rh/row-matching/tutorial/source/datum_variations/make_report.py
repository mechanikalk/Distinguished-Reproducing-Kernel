"""Render the 18-page tutorial. macOS fonts, reportlab >= 4. No external assets."""
import math, os, json
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.utils import simpleSplit
from reportlab import rl_config
rl_config.warnOnMissingFontGlyphs=1
root=Path(__file__).resolve().parent
target=Path(os.environ.get('REPORT_OUT',root.parents[1]/'output/pdf/what-must-survive.pdf'))
target.parent.mkdir(exist_ok=True,parents=True)
for alias,name,i in [('Body','Avenir Next.ttc',5),('Book','Avenir Next.ttc',7),('Bold','Avenir Next.ttc',2),('Heavy','Avenir Next.ttc',0),('Serif','Supplemental/Georgia.ttf',0),('It','Supplemental/Georgia Italic.ttf',0),('Mono','Menlo.ttc',0),('MonoB','Menlo.ttc',1)]:
    fm.registerFont(TTFont(alias, '/System/Library/Fonts/'+name,subfontIndex=i))
W,H=612,792
L,R=47,565
M=W/2
B=R-L
ink='#102C3B'; text='#223C48'; dim='#455F6A'; muted='#4C6872'; teal='#006D68'; ocean='#245B91'
warm='#A34217'; amber='#C15C22'; light='#E2F3EF'; pale='#F1F6F7'; cream='#FFF0E0'; linecol='#C8D9DC'; white='#FFFFFF'
c=canvas.Canvas(str(target),pagesize=(W,H),pageCompression=1,invariant=0)
c.setTitle('What must survive? A study of the relational reproduction datum')
c.setAuthor('FPL | Row matching tutorial')
c.setCreator('Row matching tutorial | ReportLab')
c.setSubject('What exact return forbids, how symmetry can emerge, and what the Lean premises supply')
page=0
y=0
warn=[]
def length(s,f,sz):return fm.stringWidth(s,f,sz)
def label(x,t,s,f='Body',sz=11,col=ink,align='left',maxw=None):
    s=str(s)
    if maxw and length(s,f,sz)>maxw+.15:warn.append((page,'wide',round(length(s,f,sz)-maxw),s))
    if any(ord(a) not in fm.getFont(f).face.charToGlyph for a in s): warn.append((page,'missing glyph',f,[a for a in s if ord(a) not in fm.getFont(f).face.charToGlyph]))
    c.setFillColor(HexColor(col));c.setFont(f,sz)
    {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[align](x,H-t,s)
def rect(x,t,w,h,bg,r=0):
    c.setFillColor(HexColor(bg));c.roundRect(x,H-t-h,w,h,r,fill=1,stroke=0)
def line(x,t,u,v,col=linecol,w=.8,dash=False):
    c.saveState();c.setStrokeColor(HexColor(col));c.setLineWidth(w)
    if dash:c.setDash([4,3])
    c.line(x,H-t,u,H-v);c.restoreState()
def dot(x,t,r,col=teal,filled=True,stroke=1.2):
    c.setFillColor(HexColor(col));c.setStrokeColor(HexColor(col));c.setLineWidth(stroke)
    c.circle(x,H-t,r,stroke=int(not filled),fill=int(filled))
def arrow(x,t,u,v,col=teal,w=1.45):
    a=math.atan2(v-t,u-x);line(x,t,u,v,col,w)
    for b in [a-.52,a+.52]:line(u,v,u-7*math.cos(b),v-7*math.sin(b),col,w)
def lines(s,w,f,sz):return simpleSplit(s,f,sz,w)
def para(x,t,s,w=B,sz=11.45,ld=16.3,f='Body',col=text):
    for ss in lines(s,w,f,sz):
        label(x,t+sz,ss,f,sz,col,maxw=w);t+=ld
    return t
def p(s,sz=11.45,ld=16.3,gap=11,col=text,f='Body'):
    global y
    y=para(L,y,s,B,sz,ld,f,col)+gap
def head(s,gap=2):
    global y
    y+=gap;label(L,y+14,s,'Bold',14,ink,maxw=B);y+=23
def tag(x,t,s,col=teal,align='left'):
    label(x,t,s,'Heavy',8.6,col,align)
def eq(s,sz=13,gap=11,col=teal):
    global y
    label(M,y+sz+1,s,'MonoB',sz,col,'center',B)
    y+=sz+6+gap
def note(title,s,accent=teal,bg=light,sz=11.05):
    global y
    h=36+len(lines(s,B-34,'Body',sz))*15.1
    rect(L,y,B,h,bg,5);rect(L,y,3,h,accent)
    label(L+16,y+17,title,'Bold',11.6,accent,maxw=B-25)
    para(L+16,y+23,s,B-32,sz,15.1)
    y+=h+12
def table(headings,rows,widths,high=None,sz=10.75,ld=14.2,gap=13):
    global y
    assert sum(widths)==B
    rect(L,y,B,24,ink,3);x=L
    for val,w in zip(headings,widths):
        label(x+9,y+15.8,val,'Bold',9.7,white,maxw=w-16);x+=w
    y+=24
    for i,row in enumerate(rows):
        assert len(row)==len(widths)
        fonts=['Bold']+['Body']*(len(row)-1)
        h=11+ld*max(len(lines(str(v),w-18,f,sz)) for v,w,f in zip(row,widths,fonts))
        if i==high:rect(L,y,B,h,light)
        elif i%2==0:rect(L,y,B,h,pale)
        x=L
        for j,(v,w,fo) in enumerate(zip(row,widths,fonts)):
            para(x+9,y+4.2,str(v),w-18,sz,ld,fo,teal if j==0 else text)
            x+=w
        line(L,y+h,R,y+h,linecol,.44);y+=h
    y+=gap
def begin(section,title,sub=None):
    global y,page
    page+=1;c.bookmarkPage('p'+str(page));c.addOutlineEntry(title,'p'+str(page))
    tag(L,32,'FPL    /    THE RELATIONAL DATUM');tag(R,32,section.upper(),dim,'right')
    line(L,43,R,43)
    sz=min(27.6,27.6*B/length(title,'Serif',27.6))
    label(L,82,title,'Serif',sz,ink,maxw=B)
    y=98
    if sub:y=para(L,y,sub,B,12.4,17.7,'Body',teal)+14
def end(foot=''):
    global y
    print('page',page,'last baseline area',round(y,1))
    if y>725:warn.append((page,'long',y))
    if foot: label(L,727,foot,'Book',8.55,dim,maxw=B)
    line(L,742,R,742);label(L,761,'WHAT MUST SURVIVE?     /     ROW MATCHING TUTORIAL','Bold',8.2,dim)
    label(R,761,'%02d    /    18'%page,'Mono',9,teal,'right')
    c.showPage()
def matrix(cx,t,rows,names='AD',size=23,hi=(),colnames=None,mono=False):
    cn=colnames or names
    x0=cx-len(cn)*size/2
    lsz=min(10.4,size*.50)
    rect(x0,t+size*.72,size*len(cn),size*len(rows),white,3)
    for j,v in enumerate(cn):
        label(x0+(j+.5)*size,t+lsz,v,'Bold',lsz,dim,'center')
    for i,row in enumerate(rows):
        yy=t+size*(1.22+i)
        label(x0-size*.46,yy+lsz*.32,names[i],'Bold',lsz,dim,'center')
        for j,v in enumerate(row):
            xx=x0+(j+.5)*size
            if (i,j) in hi:rect(xx-size*.46,yy-size*.46,size*.92,size*.92,cream,2)
            col=amber if (i,j) in hi else teal
            if mono: label(xx,yy+lsz*.36,v,'MonoB',lsz,ink,'center')
            elif v=='?':label(xx,yy+size*.19,'?','Bold',size*.54,warm,'center')
            else:dot(xx,yy,size*.18,col if v=='1' or (i,j) in hi else muted,v=='1',1.1)
    return t+size*(.72+len(rows))
def cap(x,t,s,sz=10.4,col=dim):label(x,t,s,'Bold',sz,col,'center')
def matrixrow(mats,titles,names='AD',size=24,high=None,arrows=False,cols=None):
    global y
    n=len(mats);step=B/n;largest=max(map(len,mats));h=(largest+.72)*size+45
    rect(L,y,B,h,pale,6)
    for k,m in enumerate(mats):
        x=L+step*(k+.5)
        matrix(x+4,y+10+(largest-len(m))*size/2,m,names[:len(m)],size,hi=high[k] if high else (),colnames=cols)
        cap(x,y+h-13,titles[k])
        if arrows and k:
            x=L+step*k
            arrow(x-16,y+h*.46,x+16,y+h*.46)
    y+=h+13
def section(s,t,sz=11.35):
    head(s);p(t,sz)
def jump(x,t,w,h,num):
    c.linkRect('', 'p'+str(num),(x,H-t-h,x+w,H-t),relative=0,thickness=0)
def guide(x,t,title,num):
    label(x,t,title,'Bold',10.4,teal);label(R,t,'%02d'%num,'MonoB',10,teal,'right')
    jump(x,t-13,R-x,19,num)
# 1
begin('Research summary','What must survive?')
label(L,117,'Can relationships change while their rule of comparison stays the same?','Body',14.1,teal,maxw=B)
y=141
p('Yes. A relationship can disappear while the next table still determines exactly the same rule and unit. The harder question is which changes can happen together.',13,18.8,14)
matrixrow([['11','10'],['11','00'],['11','00']],['A starting table','One answer changes','The rule returns'],size=30,high=[[(1,0)],[(1,0)],[]],arrows=True)
p('Read across a row. Filled means yes. Open means no. In this example, keep a yes only when its row also says yes to itself. D loses its yes to A. The two columns become identical. The next comparison returns the same answer table. A is still the unique self-yes. This is one possible interpretation.',11.45,16.3,13)
head('Three findings')
for i,(title,s) in enumerate([
 ('Exact return forbids a merger of different rules.','Every state along a valid history must independently reveal the same rule and unit. A common future would identify the rules of both starting states.'),
 ('Joint change can be forced.','On four two-name tables, three additional conditions force both directed answers to flip together. A third name already lets one answer change alone.'),
 ('Symmetry has a precise source in the Lean work.','A shared record and a reversed lookup explain why reciprocal entries agree. The shorter requirement leaves the choice of this comparison open.')]):
    label(L,y+14,'0'+str(i+1),'MonoB',11,teal)
    label(L+35,y+14,title,'Bold',11.9,ink,maxw=B-35)
    y=para(L+35,y+20,s,B-35,11.1,15.6)+12
line(L,y+1,R,y+1);y+=22
for title,num in [('The four-table experiment',4),('Where the Lean requirements enter',13),('Interpretations and results at a glance',16)]:
    guide(L,y,title,num);y+=20
end('Read the examples as tests of an interpretation. Only the indicated results use the stronger Lean hypotheses.')
# 2
begin('01   /   The premise','What is supposed to return?','A state supplies a rule. Its successor must supply the same rule again, from its own relationships.')
p('Write Q for the whole table and K(Q) for the comparison rule it expresses. Include the unit in K. The unit is the reference used to compare answers. It might be a common scale or an entity recoverable from the table. We specify which one in each test.',f='Body')
eq('Q → Q′      implies      K(Q′) = K(Q)')
p('The arrow leaves evaluation unspecified. Equality can rule out a step. Even if it passes, we still need to show that applying the rule can produce that step.')
head('Four readings of the word “same”')
table(['Reading','What must agree','What can still change'],[
 ('Instruction','The procedure acting on any specified input.','The input state and the answers obtained on it.'),
 ('Complete comparison','Every answer at corresponding inputs, in the same unit.','The relationships encoding those answers, if several encodings exist.'),
 ('Old record','Every old cell after a specified embedding into the new table.','New rows and columns. Exact recovery of the rule needs its own proof.'),
 ('Whole state','Every relationship after one consistent identification of names.','Names can change. A genuinely different table is excluded.')],[123,197,198],sz=10.6)
head('An example that separates two readings')
p('Suppose the instruction is “look up the reverse entry.” On a directed table this replaces Q by its transpose. The instruction stays fixed. A yes in one direction can become a no, and transposing twice brings back the original. If the rule means the complete table of current readings, the first step fails at fixed names whenever Q is asymmetric.')
note('Convention for this investigation','Use exact equality of the specified rule and unit. A short phrase such as “the same rule” needs a choice of inputs before it can decide a proposed change. We flag each additional choice as it enters.')
end('Sources  /  STEP.md, line 3  •  LOCAL.md, lines 3-7  •  reproduce-the-rule.md, lines 3-9')
# 3
begin('01   /   The premise','A test for any proposed transformation','Start with every possible relationship table on a chosen set of names. Group together the tables that express exactly the same rule and unit.')
def cluster(x,t,col,bg,sym):
    rect(x,t,245,105,bg,6)
    tag(x+15,t+20,'RULE '+sym,col)
    for d,v in enumerate(['a','b','c']):
        px=x+42+d*78
        dot(px,t+62,14,col)
        label(px,t+66,v if sym=='I' else 'def'[d],'Bold',11,white,'center')
        if d:arrow(px-60,t+62,px-20,t+62,col)
cluster(L,y,teal,light,'I');cluster(L+273,y,ocean,'#E6EFF9','II')
y+=117
p('Each dot is a complete state. The arrows illustrate possible histories. Any genuine reproduction step must stay inside one group. Nothing in this test says that two states in the same group must be reachable from one another.')
section('1    A common future is a decisive test','If two histories reach the same state U, follow the equalities along each path. Both starting rules equal K(U). The paths can have different lengths and may have branched along the way.')
section('2    What information must survive?','Any property that can be read from K must survive. Conversely, if a property has the same value on every pair with equal K, its value depends only on K. To see this, choose any table expressing a given rule. Every other choice gives the same value.')
section('3    Why this is the exact limit of equality alone','For a proposed network of moves, erase the arrowheads temporarily. Equality passes along a connection in either direction. The rule must be constant on each connected piece. Conversely, assigning one rule per piece satisfies every proposed equality. Distinct pieces can also carry the same rule.')
note('A consequence for the original hunch','If every single cell could be flipped independently at every table of a fixed size, one could walk from any table to any other. The same rule would then have to govern them all. This says nothing about the reversibility of time.')
end('Scope  /  These statements concern equality on an agreed input space. A change of names needs a specified correspondence.')
# 4
begin('02   /   Four tables','Can just one change be forbidden?','Fix A’s self-answer at yes and D’s at no. Keep the two cross-answers free. The first digit is A’s answer to D. The second is D’s answer to A.')
rect(L,y,B,210,pale,6)
for i,(code,x,v) in enumerate([('00',L+94,49),('10',R-94,49),('11',R-94,150),('01',L+94,150)]):
    a,b=code
    matrix(x,y+v-31,['1'+a,b+'0'],size=20.8)
    cap(x,y+v+39,'Table '+str(i+1)+'   /   '+code,10.1,ink)
for off in [48,149]:
    line(L+145,y+off,R-145,y+off,teal,1.7)
    rect(M-43,y+off-10,86,20,pale)
    cap(M,y+off+3,'Same rule',10.1,teal)
line(L+158,y+74,L+158,y+126,warm,1.7,True)
line(R-158,y+74,R-158,y+126,teal,1.7)
cap(L+107,y+104,'Different?',10.1,warm);cap(R-103,y+104,'Same rule',10.1,teal)
y+=224
p('Follow the top, right and bottom. If the first three steps preserve the rule, Tables 1 and 4 have the same rule. Calling that last comparison different gives a contradiction. The same proof works around any closed path.')
eq('K(1) = K(2) = K(3) = K(4)',12)
table(['Number of sides with different rules','0','1','2','3','4'],[
 ('Groupings of the four tables','1','0','6','4','4'),('Distinct patterns on the sides','1','0','6','4','1')],[258,52,52,52,52,52],sz=10.5)
p('There are 15 ways to group four states by equality of their rules. Only 12 of the 16 possible marks on the four sides are consistent. The four failures each have exactly one different side. When all sides differ, opposite corners may still agree.')
note('What the square eliminates','Exactly one rule-changing side is impossible. A direct move can still be unavailable between equal-rule states. Actual moves require more than this check.')
end('Finite check  /  The four tables are hypothetical whole states. The fixed diagonal is a choice for this example.')
# 5
begin('02   /   Four tables','When both answers must change','Can reproduction force two relationships to change together? On the four tables, the answer is yes under three additional assumptions.')
def pairgraph(cx,t,pairs,caption,keep=False):
    col=teal if keep else ocean
    pts=[(cx-42,t+22),(cx+42,t+22),(cx+42,t+78),(cx-42,t+78)]
    for a,b in pairs:line(*pts[a],*pts[b],col,1.7)
    for i,(x,v) in enumerate(pts):
        rect(x-17,v-10,34,20,light if keep else '#E6EFF9',5)
        label(x,v+3.5,['00','10','11','01'][i],'MonoB',10,col,'center')
    cap(cx,t+108,caption,10.1,col)
table(['Additional assumption','What it rules out'],[
('At least two rules occur.','A single rule shared by all four tables.'),
('Every table can change.','A state with no distinct successor inside this square. Staying put may also be possible.'),
('Reversing all arrows respects moves.','A permitted step whose transposed copy is forbidden. Transpose both endpoint tables together.')],[210,308],sz=10.8)
section('First, there must be two pairs','A table needs a different successor with the same rule. Each group therefore has at least two members. Four tables and more than one group leave exactly two groups of two. Here are all three ways to pair them.')
for cx,pairs,name,yes in [(L+84,[(0,1),(3,2)],'Horizontal',False),(M,[(0,3),(1,2)],'Vertical',False),(R-84,[(0,2),(1,3)],'Opposite corners',True)]:
    pairgraph(cx,y,pairs,name,yes)
y+=126
section('Next, reverse every arrow','Transposing a table exchanges 10 and 01 while fixing 00 and 11. A horizontal move from 00 to 10 would therefore require a vertical move from 00 to 01. That would give 00 two distinct partners. The vertical pairing fails by the same argument.')
note('Only opposite corners survive','The pairs must be {00, 11} and {10, 01}. Every genuine step changes both cross-answers together. This allows a jump from one one-way relationship to its reverse. It does not force every state to be symmetric.')
p('Reversing all arrows exchanges the two directions of contact. Renaming A and D would also move the diagonal yes. These are different operations.',10.9,15.5)
end('Conditional theorem  /  Exact return is required on every permitted branch. The proof does not assume deterministic motion.')
# 6
begin('02   /   Four tables','How far does that result travel?','We can exhibit the rule, remove the assumptions one at a time, and then give the table a third name.')
head('An actual pair of rules')
p('At 00 or 11, recover “flip both cross-answers.” At 10 or 01, recover “reverse all arrows.” These instructions disagree on 00. Each preserves the condition that selected it. A remains the reference.')
eq('00 ↔ 11                  10 ↔ 01',14.2)
p('Always using “flip both” gives the same motion. The history alone cannot tell these accounts apart.')
table(['Assumption removed','Counterexample with exact return'],[
('Different rules occur','Use one rule allowing either single-bit flip everywhere. All states can move and reversal respects every choice.'),
('Every table can move','Each state chooses the constant operation returning that very state. There are four rules and only self-loops.'),
('Reversal respects moves','Keep the second bit and flip the first. Recover the instruction that writes the current second bit as a constant and negates the first input bit.')],[172,346],sz=10.55)
head('Three names allow a single change')
p('Call the unique self-yes A. Read b from the source, a yes if A has any cross-contact in either direction. Freeze b in the chosen instruction. On any input keep the diagonal and all contacts of its unique self-yes. For the remaining pair, flip both bits if equal. If unequal, write b into both. The two instructions differ here.')
matrixrow([['100','001','000'],['100','000','000'],['100','001','010']],['One directed yes','One cell changes','Both cells change'],names='ABC',size=17,high=[[(1,2)],[(1,2)],[(1,2),(2,1)]],arrows=True)
p('The bit b stays fixed. All three assumptions still hold. Of 192 labelled three-name tables with exactly one self-yes, 96 change one cell under this example and 96 change two.',10.7,14.7)
end('Finite check  /  Each of the 192 updates also commutes with every renaming and with transposition.')
# 7
begin('03   /   Transformations','A group appears without geometry','There is a difference between a change that works once and a change that preserves the rule wherever we try it.')
p('Allow every assignment of bits to a fixed set of cells. A mask m marks each cell to flip with 1. Call it universal if flipping those bits always preserves the rule and unit.')
eq('K(q ⊕ m) = K(q)     for every q',12.6)
p('The circled plus flips exactly the marked bits. Two flips cancel. Combining three masks gives the same result however we group them, since each bit counts only odd or even flips.')
head('Why universal masks form a group')
table(['Operation','Reason'],[
('Do nothing','Flipping no cells leaves the state unchanged.'),
('Combine two masks','Each mask works at every input, including the output of the other. Their combination works too.'),
('Undo a mask','Use it twice. Every marked bit returns to its first value.')],[163,355],sz=10.8)
head('The two-bit calculation')
table(['Universal masks, written as bits','Consequence','Groupings'],[
('00 only','No uniform nonzero flip works everywhere.','11'),
('00 and 10','Only the second bit carries rule information.','1'),
('00 and 01','Only the first bit carries rule information.','1'),
('00 and 11','Only agreement versus disagreement matters.','1'),
('All four masks','All four states have the same rule.','1')],[179,261,78],high=3,sz=10.25,ld=13.4)
p('A universal joint flip pairs 00 with 11 and 10 with 01. A nonconstant rule distinguishes the pairs.')
note('What kind of symmetry has appeared?','They preserve the rule across tables. Reciprocity within a table and reversibility in time remain separate questions.')
end('Generalization  /  The same argument applies to any number of independently variable binary cells.')
# 8
begin('03   /   Transformations','If the answers become the next table','A stronger interpretation makes the entire successor equal to the recovered table of comparisons. Call that table F(Q).')
p('Keep the input names and unit aligned. The next state is F(Q), and exact return requires')
eq('F(F(Q)) = F(Q).',15.4)
p('This is idempotence. Every output must be fixed. A genuine change can happen once, after which the table stays put. In particular, the requirement that every table can change on page 5 is incompatible with this reading.')
head('All the possibilities on the four-state square')
p('Choose the r tables that stay fixed. Send each remaining table to one of those r tables. This counts every idempotent map exactly once. A stays the unique self-yes throughout.')
table(['Number of fixed tables','1','2','3','4','Total'],[
('Idempotent maps','4','24','12','1','41')],[218,58,58,58,58,68],sz=10.7)
p('Every partition occurs. Pick a representative in each group and send all its members there. The cover example keeps A’s entire outgoing row and erases D’s. It is idempotent, depends on the input, and can output an asymmetric table.')
head('A narrower choice does force symmetry')
p('Suppose each answer can consult only that cell and its reverse, with the same Boolean test at every position. Suppose equal input bits stay as they are. Only the results on 10 and 01 are free.')
table(['Test','Result on a one-way pair','Exact after one step?'],[
('Keep the original','The arrow stays directed.','Yes'),
('Reverse the pair','The arrow changes direction.','No, it alternates.'),
('Require both yeses','Erase the one-way arrow.','Yes, symmetric output.'),
('Accept either yes','Supply the missing arrow.','Yes, symmetric output.')],[145,198,175],sz=10.55)
p('Among these four local tests, requiring some change and exact one-step return leaves just the last two. Forbid creating a yes and only the “both” test remains. Forbid erasing a yes and only “either” remains.',11.1,15.6)
end('Scope  /  The local inputs and the treatment of equal bits are explicit additional assumptions.')
# 9
begin('04   /   Relational information','What does “only relationships” add?','If the letters contain no information, changing the spelling of every name should change only the spelling of the answer. This is called equivariance.')
eq('K(πQ) = πK(Q)',14.5)
p('Here π renames both rows and columns together and acts on any names in the output. If renaming leaves the whole input unchanged, the same renaming must preserve its uniquely recovered rule. This applies to the unit too, if the unit is a name.')
matrixrow([['10','01'],['10','00'],['11','00']],['No preferred name','Unique self-yes at A','Same reference, extra yes'],size=24,high=[[],[(0,0)],[(0,0)]])
section('Can a name be picked without a label?','In the first table, exchanging A and D changes nothing. A unique, internally selected name would have to stay fixed under this exchange. Neither candidate does. This objection disappears if the unit is a common answer scale rather than a named entity.')
section('Does this force the rule to vary?','On a fixed carrier with a common scale, the comparison “are these the same input?” can ignore the table entirely and return the identity matrix. It commutes with renaming and reproduces itself. If equality of names is also excluded, a constant all-yes comparison still passes the abstract test.')
section('What if a unique unit must be recovered internally?','Restrict to tables with exactly one self-yes. Keep just that loop. This prescription uses no labels, preserves the named unit, and is unchanged when reapplied. Every arrow between different names can vanish, and all output tables of the same size have the same shape.')
note('Conclusion','A unique internal reference can force the rule to track a particular role. That alone does not force sensitivity to the other relationships. Page 17 gives an exact test for possible changes when renaming and idempotence are both imposed.')
end('Assumption  /  We work with a family closed under simultaneous renaming. A fixed external mark would change its symmetries.')
# 10
begin('04   /   Relational information','Can a distinction disappear?','It depends on what is being compared. A raw entry, a pattern in the whole table and an answer of the recovered rule are three different objects.')
matrixrow([['10','10'],['10','00'],['10','00']],['Matching rows','Different rows','Stable answer table'],size=27,arrows=True,high=[[(1,0)],[(1,0)],[]])
head('A row distinction can appear')
p('Use the mutual-contact example. A yes survives only if the reverse entry is also yes. Initially A and D give identical rows, yet their columns differ. The first comparison eliminates D’s one-way yes. The rows separate. The mutual comparison table stays the same on both sides of the step.')
head('A distinction made by the complete rule must survive')
p('Fix the roles of A and D and all the comparison contexts available to K. A context means a question with every other input fixed. If any context gives different answers, it witnesses a distinction. If every context agrees, the two roles are indistinguishable for that test family.')
eq('A ~ D    iff    K(A,p) = K(D,p) for all p',11.9)
p('Exact equality of the complete rule preserves each witness and every agreement. This relation is reflexive and symmetric. It is transitive because agreement passes through a middle role one question at a time. With a two-input comparison, test both slots if both roles matter.')
head('Two traps in reading a growing table')
p('First, an exchange of names may preserve a table even when those names have different rows. In the identity table, exchanging both names does nothing, yet the first column separates them. Second, matching every visible column does not settle an unseen question.')
note('What has to be identified across time','If A and D name changing entities, the short statement gives no tracking map. The invariance proof concerns aligned inputs of the full rule. It does not freeze rows or require old entities to remain present.')
end('Lean comparison  /  Directions.lean, lines 7-20, defines complete row agreement and proves recovery from all directional tests.')
# 11
begin('04   /   Relational information','Must both possibilities appear?','Suppose exchanging A and D preserves everything supplied at the start, including any marked unit. A new question E accepts A and rejects D.')
matrixrow([['10','01'],['101','010','001'],['1010','0101','0010','0001']],['Interchangeable roles','E favors A','E and F form a pair'],names='ADEF',size=21,high=[[],[(0,2),(1,2)],[(0,2),(1,2),(0,3),(1,3)]])
head('What equal treatment can force')
p('If renaming carries allowed extensions to allowed extensions, swapping A and D gives another possibility favoring D. It could be a different successor. If there is a unique extension up to renaming only fresh names, the swap must extend to that same successor. It must carry E to a different question F with the reverse answers. An exchange of A with D and E with F works in the right-hand example.')
head('Does every implied question need its own column?')
p('Look at the right-hand table. A and D each say yes to someone who says no back. E and F do not. The resulting pattern 1100 is determined by those relationships, yet no column displays it. We have identified a fact about the table. To show the rule asks that question requires a separate argument.')
head('A limit that even an infinite table cannot escape')
p('Demand a column for every yes/no property of the existing names. Ask of x, “Does x say no to itself?” If a column d represents this question, look at its own diagonal entry.')
eq('Q(d,d) = 1  if and only if  Q(d,d) = 0',11.9,col=warm)
p('This is impossible for a two-valued square table, finite or infinite. Adding a column that answers only for earlier names avoids the contradiction. So does restricting which questions need a representative.')
end('Scope  /  The paired example assumes that a new asymmetric question exists. No principle here forces its first appearance.')
# 12
begin('05   /   Growing the table','Does A’s link to D settle its link to E?','For this experiment, keep every old cell and reproduce a role in both its row and column. These are additional conditions on extensions.')
matrixrow([['111','011','001'],['1110','0110','0010','0111'],['1110?','01100','00100','01110','?1101']],['Original A, B, C','D takes A’s role','Shift A to D, D to E'],names='ABCDE',size=20,high=[[],[(0,3),(3,0)],[(0,4),(4,0)]])
head('The gap of two steps is still free')
p('Start with A, B, C. Adding D to play A against B and C leaves the two directed cells between A and D open. Choose 00. On adding E, advance A to D and D to E together. The answers between D and E must be 00 as well. Neither missing corner is tested by that shift.')
table(['Tests on the same five-name extension','Choices for AE and EA'],[
('Only the simultaneous shift','00, 01, 10, 11'),
('Also keep A fixed while D advances to E','00 only'),
('Instead extend the old A and D exchange while fixing E','00 only')],[340,178],sz=10.4)
p('The last test works because the extended exchange carries the A,E cell to D,E and the E,A cell to E,D. For the shift alone choose any pair of answers at each new gap. Use it at every pair of positions that far apart. This works indefinitely.')
head('Unbounded growth can keep an asymmetric order')
p('Another test asks whether the yeses of one row include all the yeses of another. It always gives a reflexive, transitive relation. Applying it to that relation returns the same relation. Transitivity gives one direction, and testing the second name against itself gives the other.')
p('A finite linear order of any length passes and has no nonidentity simultaneous renaming. Extending it at one end gives arbitrarily long examples, with a fixed top available as a reference. The extension schedule is extra. Iterating the comparison itself fixes each order.',10.95,15.7)
end('Finite checks  /  repeating_roles.py, role_shapes.py and growing_comparisons.py. These examples do not claim full Lean return.')
# 13
begin('06   /   The Lean development','Where symmetry actually enters','The project proves an exact result for a more specific form of return. It works with any set of names and does not require a finite table.')
head('Give two lookups the same intermediate record')
p('Write H(k,r) when r is a record for k. Suppose the answer at (k,t) is yes exactly when k and some z share a record r and t says yes to z. The final lookup has the arguments in reverse order.')
eq('Q(k,t)  ↔  ∃ r,z.  H(k,r) ∧ H(z,r) ∧ Q(t,z)',11.8)
rect(L,y,B,80,pale,6)
for x,s in [(L+61,'k'),(M,'record r'),(R-61,'z')]:
    w=85 if x==M else 44
    rect(x-w/2,y+13,w,29,light,6);label(x,y+32,s,'MonoB',11,teal,'center')
arrow(L+91,y+28,M-49,y+28);arrow(R-91,y+28,M+49,y+28)
cap(M,y+64,'Reconstruction of Q(k,t) ends with a lookup of Q(t,z).',10.5,dim)
y+=93
section('Why the reverse entry must be a yes','Start with a yes at (k,t). Reconstruction supplies some z with a yes at (t,z). Reconstructing that yes supplies a record for t. To rebuild (t,k), let t share its record with itself. The required final lookup is exactly the original yes at (k,t). Hence t says yes to k.')
head('The exact equivalence')
p('The theorem shared_record_iff proves both directions. The displayed return holds precisely when all three conditions hold together.')
table(['Condition','Content'],[
('Symmetry','Every yes is reciprocated.'),
('Coverage','Every row containing a yes has at least one record.'),
('Agreement','Two names sharing a record have identical complete rows.')],[140,378],sz=10.55)
p('For the converse, a live k can reuse its own record and symmetry supplies the reversed lookup. Any witness in the other direction gives the required yes by symmetry and agreement. Equal rows need not share a record.',11.05,15.5)
p('Why reversal matters. Give each name its own record and look up Q(z,t) instead. Reconstruction now works for every directed table. The project uses a pair ending in a blank as the record, with ActiveLink identifying which names can use it.',10.8,15.2)
end('Lean source  /  row-matching/RHRowMatching.lean, lines 14-55. The choice of this reconstruction is an added premise.')
# 14
begin('06   /   The Lean development','What does a single yes force?','Under the short statement a one-cell yes can reproduce itself. Under the active first return it cannot. The difference is visible in the first missing witness.')
head('The two explicit requirements in the active formalization')
p('A blank is a row of all noes. The first return must reconstruct every cell from every start via a blank and two ActiveLink steps. The second requires one local reader to work across all tables with the same views. A lone yes supplies no blank.')
matrixrow([['1'],['10','00'],['1001','0000','0011','1010']],['One yes','Supply a blank O','One partial survivor'],names='EOFJ',size=20)
head('A finite search with progressively stronger tests')
p('Fix E’s self-yes, O’s blank and the implied symmetry. Recompute the links in all 32 four-name candidates. Exchanging F and J leaves 20 shapes.')
table(['Test on the four-name tables','Shapes passing'],[
('Recover the original yes starting at E.','6'),
('Recover all eight tests with start, row and column in E or O.','1'),
('Also require the entire second equality.','1'),
('Require both equalities everywhere.','0')],[396,122],sz=10.5)
p('Starting at F loses E’s self-yes. Add P linked only to J, then T linked only to P, in both directions. The old tests pass 8, then 6, then 8 times while every old cell stays fixed.')
note('What the apparent minimum measures','It measures the first size that passes a chosen set of partial tests. The datum gives no order in which a growing table must discharge those tests.')
end('Sources  /  polar_select, lines 46-51  •  one-yes.md  •  seed_return.py  •  return_persistence.py')
# 15
begin('06   /   The Lean development','What the Lean results establish','The project uses specific tests for point recognition, reading a question through another table, and reconstructing a relation. Each has its own hypotheses.')
head('Recognition and exact substitution')
p('The direction of k consists of names whose rows equal k’s or share no yes with it. The point test P asks if x lies there and agrees with k there. Its third application equals its second. With a blank, the second equals the first exactly when P recognizes equal rows. Without one a four-name example merges different rows.')
p('SameViews preserves the available rows and columns in each direction. ReadThrough finds a matching complete row in Q and uses that name for lookup. Giving the prescribed answers on Q and respecting copied questions characterize this reader within the family. With nonempty entry return, no original row represents agreement with the blank.')
head('The full rule can recover the original table')
p('At a self-contacting reference e, polar_select uniquely identifies the ordered pair of comparison tables C and B on the given relation. The second table recovers the input through the Links relation.')
eq('Q(x,y)  ↔  Links B x y',13.3)
p('On aligned names the same complete selected pair therefore forces identical contacts. Preserving an instruction alone gives no such conclusion.')
head('Why finite windows still help')
p('The thermal_return theorem gives a new row class outside any nonempty finite union of complete row classes in a full solution. Taking all classes would contradict finiteness. The repeat results find two distinct child row classes for each reached parent compared with the unit, inside a fixed solution.')
rect(L,y,B,61,pale,5)
for i,a in enumerate([1,2,4,8]):
    x=L+64+i*130
    label(x,y+29,str(a),'Serif',22,teal,'center')
    cap(x,y+47,'row class' if a==1 else 'row classes',9.4)
    if i:arrow(x-94,y+25,x-36,y+25)
y+=73
p('A witness for a child may use a name outside the current window. This proves growth of accessible rows. It leaves the construction of a whole solution from an isolated seed open.',10.9,15.5)
end('Sources  /  RHStepPoint, RHStepExample, RHRowMatching, RHPolarSelection, ThermalReturn and REPEAT.md. See page 18.')
# 16
begin('07   /   Synthesis','Which reading answers which question?','Each row changes a premise. Read across a row before combining its conclusion with any other result. Page numbers link to the arguments.')
entries=[
('Same recovered rule','A rule-changing step or a merger of distinct rules is forbidden.','Which raw cells survive.','03'),
('Same instruction','An instruction can operate on a changing state.','Equality of today’s and tomorrow’s readings.','02'),
('Every old answer kept','Old witnesses to row differences remain in the record.','Stable reconstruction or a unique extension.','14'),
('Four tables, real motion, reversal and two or more rules','Only joint flips can change the table.','Three names permit a single flip.','05'),
('Complete answers become the next table','Every trajectory stabilizes after one step.','Reciprocal answers.','08'),
('Uniform local pair test plus genuine change','With equal bits retained and one-step return, outputs are symmetric.','Which of the two tests to use.','08'),
('No information in names','Every symmetry of a table preserves its recovered rule.','A distinct rule for every distinct table.','09'),
('Renaming plus unique extension over old names','A new profile breaking an old swap needs its partner.','The existence of any fresh profile.','11'),
('Every question represented','Full same-domain closure contradicts the diagonal test.','Failure of restricted or staged closure.','11'),
('Shared record and reversed lookup','Exact return forces symmetry, coverage and row agreement.','Why this lookup is required.','13'),
('Full Lean input','The selected rule recovers contacts. Accessible row classes grow.','An algorithm that grows the whole state from one yes.','15')]
top=y
table(['Interpretation','Result','What it leaves out','Page'],entries,[146,182,148,42],sz=9.85,ld=12.95,gap=10)
pos=top+24
for row in entries:
    hh=11+12.95*max(len(lines(v,w-18,f,9.85)) for v,w,f in zip(row,[146,182,148,42],['Bold','Body','Body','Body']))
    jump(L,pos,B,hh,int(row[-1]));pos+=hh
note('The next question','When two names use the same intermediate record, what forces the second lookup to exchange the two roles? Page 13 shows exactly what that reversal supplies. Proving that the short datum requires it would need a reason to exclude the asymmetric example on page 1.')
end('A guide to the assumptions  /  The versions are alternatives. They do not form one chain of increasingly strong axioms.')
# 17
begin('Appendix   /   Arguments','Two exact tests of possibility','These arguments separate obstructions forced by a premise from the extra structure used to realize a particular evolution.')
head('A. Every grouping can be realized by actual instructions')
p('Work on a finite set of states with a common unit and no constraints on the form of the instructions. Choose any partition into groups. Pick any deterministic motion T that stays in its own group at every state. Can we make each state recover an instruction that actually performs the proposed step?')
p('Yes. For each group G, choose a representative g. Assign the following complete instruction to all members of G.')
eq('I_G(X) = T(X)  if X belongs to G,  and g otherwise.',10.9)
p('Its image lies in G. Different groups therefore give different instructions. On a state Q in G, applying the recovered instruction gives T(Q), another member of G, so the successor recovers exactly the same instruction. This proves the claim for that model. A fixed choice of representatives need not respect renaming.')
head('B. An exact test with idempotence and renaming')
p('Now take all tables on a fixed set with a common external answer scale. Require a single update F that commutes with every renaming and satisfies F(F(Q)) = F(Q). A move from Q to a different R is possible for some such F exactly when both conditions below hold.')
table(['Necessary and sufficient','Reason it is necessary'],[
('R is not a renaming of Q.','F fixes R. Commuting with renaming fixes every copy of R, so a distinct copy cannot move into R.'),
('Every symmetry of Q also preserves R.','Apply a symmetry to both sides of F(Q) = R. The input stays Q, so the output stays R.')],[193,325],sz=10.55,ld=13.8)
p('For sufficiency, send every renamed copy of Q to the corresponding renamed copy of R. The second condition ensures that two ways to name the same input give the same output. Fix every other table. The first condition ensures that all outputs are fixed. The construction commutes with renaming.')
p('With two names, 196 of 256 ordered pairs pass this test including unchanged inputs. With three names, 215,672 of 262,144 pass. A new requirement on a named unit would need its own check.',10.85,15.3)
end('Proof scope  /  A treats rules as instructions. B treats the recovered answer table itself as the successor.')
# 18
begin('Appendix   /   Evidence','Sources and reproducibility','The argument uses the working sources in concise-ch2-cp2-rh. The paths below are relative to that directory. They identify a local snapshot, independent of Git tracking.')
head('Reading guide to the formal results')
table(['Source and lines','What to check'],[
('STEP.md 3, 81  /  LOCAL.md 3-7','The shorter question and the version requiring old answers.'),
('Directions.lean 7-20  /  profiles/RHViews.lean 10-33','Rows, directions, agreement, SameViews, ActiveLink and ReadThrough.'),
('RHStepPoint.lean 11-55  /  RHStepExample.lean 8-18','Point recognition, stabilization, and failure without the blank hypothesis.'),
('row-matching/RHRowMatching.lean 14-83','Shared records, exact reading of copied questions and the blank-row obstruction.'),
('polarization/RHPolarSelection.lean 46-65  /  profiles/README.md 53-59','Formal inputs, pair selection, contact recovery and the unresolved foundation.'),
('thermodynamics/ThermalReturn.lean 20-32','A row outside any given nonempty finite union of row classes.'),
('RHRepeatBranches.lean 71-75  /  RHRepeatPartition.lean 22-28  /  REPEAT.md 58-62','Two children per row and the scope of the fixed ambient table.')],[248,270],sz=9.7,ld=12.8)
head('Finite checks repeated for this report')
p('The companion folder is row-matching/tutorial/source/datum_variations. Run the following there with standard Python 3.10 or later. The first check is independent of Lean.',10.85,15.2)
eq('python3 -B check_variations.py',11.7)
p('The program compares all 15 partitions with 256 deterministic maps and checks all 65,536 directed relations, loops included. Of these, 504 allow genuine change everywhere and respect transpose. Eight support multiple rule classes. Each has the same four genuine moves, with optional loops constrained by transpose.',10.7,14.85)
p('Run verify_all.py to repeat the six earlier table experiments and the new checks. The source index records hashes. The new results are supported by mathematical arguments and finite computations. The Lean statements were inspected in source. No fresh Lean kernel replay was performed.',10.7,14.85)
end('Verification  /  The comparison of interpretations is independent of a choice of geometry or an external classification theorem.')
if page!=18:raise RuntimeError(page)
if warn:print('Layout audit',warn)
c.save()
