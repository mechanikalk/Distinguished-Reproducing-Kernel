"""Render the 96-page investigation. macOS fonts, reportlab >= 4. No external assets."""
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
target=Path(os.environ.get('REPORT_OUT',root/'output/pdf/logic-must-reproduce.pdf'))
target.parent.mkdir(exist_ok=True,parents=True)
for alias,name,i in [('Body','Avenir Next.ttc',5),('Book','Avenir Next.ttc',7),('Bold','Avenir Next.ttc',2),('Heavy','Avenir Next.ttc',0),('Serif','Supplemental/Georgia.ttf',0),('It','Supplemental/Georgia Italic.ttf',0),('Mono','Menlo.ttc',0),('MonoB','Menlo.ttc',1)]:
    fm.registerFont(TTFont(alias, '/System/Library/Fonts/'+name,subfontIndex=i))
W,H=612,792
L,R=47,565
M=W/2
B=R-L
ink='#102C3B'; text='#223C48'; dim='#455F6A'; muted='#4C6872'; teal='#006D68'; ocean='#245B91'
warm='#A34217'; amber='#C15C22'; light='#E2F3EF'; pale='#F1F6F7'; cream='#FFF0E0'; linecol='#C8D9DC'; white='#FFFFFF'
c=canvas.Canvas(str(target),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('Logic must reproduce | What does the rule force?')
c.setAuthor('FPL | Row matching tutorial')
c.setCreator('Row matching tutorial | ReportLab')
c.setSubject('When does changing one relationship require distinguishing its circumstances?')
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
    line(L,742,R,742);label(L,761,'LOGIC MUST REPRODUCE     /     FOUNDATIONS','Bold',8.2,dim)
    label(R,761,'%02d    /    96'%page,'Mono',9,teal,'right')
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
data=json.loads((root/'results.json').read_text())
assert data['theorems']==299 and data['imported_theorems']==64
def node(x,t,s,color=teal,r=13):
    dot(x,t,r,color)
    label(x,t+3.9,s,'Bold',11.3,white,'center')
def chain(xs,t,ss,color):
    for u,v in zip(xs,xs[1:]): arrow(u+16,t,v-16,t,color)
    for u,s in zip(xs,ss):node(u,t,s,color)
def pairseq(a,b,titlea,titleb):
    global y
    rect(L,y,B,94,pale,6)
    line(M,y+14,M,y+80)
    for x,seq,ttl,col in [(L+B/4,a,titlea,teal),(R-B/4,b,titleb,warm)]:
        chain([x-72,x,x+72],y+37,seq,col)
        cap(x,y+76,ttl,10.7,col)
    y+=109
def ring(cx,cy,n,marked=0,rad=29):
    dot(cx,cy,rad,dim,False,1.35)
    for j in range(n):
        a=math.pi*2*j/n-math.pi/2
        x=cx+math.cos(a)*rad;t=cy+math.sin(a)*rad
        dot(x,t,7.5,white)
        dot(x,t,6.8,amber if j==marked else teal,j==marked,1.8)
    # Arrow tangent midway down the right side.
    arrow(cx+rad-1,cy-5,cx+rad,cy+4,dim,1.3)
def rings():
    global y
    rect(L,y,B,126,pale,5)
    for k in range(4):
        x=L+64+k*130
        ring(x,y+55,3,k%3)
        cap(x,y+109,('Start','One step','Two steps','Return')[k])
        if k<3:arrow(x+44,y+55,x+84,y+55)
    y+=141
def tiny(s):p(s,10.65,14.9,10)
# 1
begin('Findings','Where do the rules of logic come from?','“Logic must produce logic to be logical.” When does a change need a condition?')
p('Suppose there is only one state, A. Consider two proposals for what it can do next.',13,18.6,11)
rect(L,y,B,106,pale,6)
line(M,y+15,M,y+91)
chain([L+78,L+182],y+36,'AA',teal)
node(M+78,y+36,'A',warm)
line(M+96,y+36,M+169,y+36,amber,1.3,True)
line(M+170,y+24,M+170,y+48,warm,2.7)
cap(L+B/4,y+73,'Every destination is possible',10.8,teal)
cap(L+B/4,y+91,'A can produce A.',10,dim)
cap(R-B/4,y+73,'No destination is possible',10.8,warm)
cap(R-B/4,y+91,'A cannot continue.',10,dim)
y+=119
p('We can see which proposal works. But look inside the first picture. A produces A. What part of this event requires A to represent the second picture?')
note('Can a change matter even if it is always possible?','Yes. Imagine that B can always change and C can change only when B says yes. Changing B affects what can happen next. It is the permission for C that has to distinguish the two situations.')
head('What has to survive?')
p('A table can keep applying the same restriction while losing a pair of answers. If it has to keep those pairs visible and every move has a path back, whole readings survive.')
for s,t in [('The rule, the first exclusion and the first “no”',2),('Must a system recognize a return?',9),('Can a rule pass on its own condition?',15),('Which parts can be used independently?',22),('When can two changes trade places?',30),('Can a fixed rule give us new options?',38),('Deriving ReadThrough within a family of views',48),('How two answers recover a whole reading',53),('When does a change require a distinction?',62),('Keeping the pairs involved in a loss',67),('The two return laws and the geometry',81),('Checks, proofs and sources',87)]:
    guide(L,y+10,s,t);y+=18.0
end('Tenth investigation   /   299 standalone Lean proofs, 64 proofs using the constructed system and 16 finite searches')
# 2
begin('01    /    The starting point','What has to come back?','A test can reject a proposed rule without telling us how to build the first one.')
head('First try. Let the rule return itself')
eq('r  produces  r')
p('One rule and one event already pass this test. An arrow can record this event even though there are no two states to tell apart and no yes/no decision procedure.')
head('Give the rule something to act on')
p('Take an oriented ring with three places. Its instruction is to follow one arrow. A state carries the ring and one movable mark. Erasing the mark recovers the same ring at every step.')
rings()
p('The marked place changes. The instruction and its carrier survive. A ring with one place also works, as does a ring with five. These examples show why simple structural renewal alone cannot select a period. Reading the arrows is an interpretation we supplied.')
head('The manuscript asks for more')
eq('T_B(Λ) = (B, Λ′)       B ⊊ Λ       B ⊊ Λ′',13.6)
p('B is the basis, including the rules. Each whole state carries B and something more. The next state must again be admissible. The manuscript asks for the basis, operation and admissible domain to be determined together. It allows a stationary or repeating state.')
note('A beginning and a solution are different questions','If every finite derivation needs an earlier derivation and there is no starting case, there is no first finite derivation. A loop can still solve simultaneous equations. The loop by itself gives no proof of logical authority.',warm,cream)
end('Logicality, no-growth revision, lines 36–44, 108–122, 195–269.   •   Renewal.lean, no_first_step')
# 3
begin('02    /    The smallest example','Does carrying the rule force two states?','Let the result carry the very rule that produced it. Does the difference between the rule and its carrier already give us two incompatible demands?')
head('1. Give the rule one whole state to work on')
p('Call the only state S. There is just one possible event. S produces S. This example tests a universal claim. If every reproducing rule had to create a conflict, this one would too.')
rect(L,y,B,126,pale,6)
for k,x0 in enumerate([L+17,R-202]):
    rect(x0,y+13,185,98,white,6)
    label(x0+12,y+33,['Input S','Produced S'][k],'Bold',11,ink)
    rect(x0+12,y+42,161,27,light,4)
    label(x0+92.5,y+59,'Rule r     S → S','MonoB',11,teal,'center')
    rect(x0+12,y+75,161,24,cream,4)
    label(x0+92.5,y+91,'An extra mark','Bold',10.4,warm,'center')
arrow(M-39,y+64,M+39,y+64)
cap(M,y+48,'apply r',10.3,teal)
y+=139
head('2. Check all the structural requirements together')
p('The basis consists of the rule r. The whole state carries that rule plus a mark. The event returns the same basis together with S. The output is admitted, has a predecessor, has exactly one next state and can reproduce again. The mark gives strict containment on both sides.')
eq('basis = {r}     S carries {r, mark}     S → S',12.7)
head('3. Count the differences carefully')
p('There is a structural difference between the basis and the whole state. The basis alone cannot properly contain itself. If it is offered as a candidate of the right type, it fails that test. There is still only one admitted whole state.')
p('Even if outsiders can fail admission, every permitted move from an admitted state stays inside. The test “Will the next state be admitted?” still gives the same answer everywhere inside.')
note('What this settles','The structural clauses allow zero conflicts within the admitted domain. The example uses a stipulated rule to test those clauses. It makes no claim to derive its own logical authority or to instantiate the full Logicality construction.',warm,cream)
end('Renewal.lean   /   proper_roles, literal_carriage, carried_loop, admission_uniform.   •   Logicality, lines 185–269')
# 4
begin('03    /    The first exclusion','What does the first “no” reject?','Begin with just one requirement. Whenever a state is admitted, there must be a possible continuation that carries the rule forward.')
head('1. Test the whole claim')
p('Suppose every proposal could count as reproduction. Then even the proposal “A is admitted and has no possible continuation” would have to count. Yet admitting A requires a continuation. This proposal contradicts the requirement it claims to meet.')
eq('A is admitted   ⇒   A cannot have zero possible next steps',11.8)
p('This uses no method for finding the next state. We only used the promise that there is one. A history that we stopped watching would give no evidence that the system had run out of moves.')
head('2. Keep the move fixed and change the rule that returns')
p('Return to the one-state example. Let r allow A to produce A. Let s allow no step at all. Compare two claims about exactly the same proposed destination.')
table(['Proposed output from A','Destination','Returned rule','Does it reproduce r?'],[
('The pair (r, A)','A','r','Yes. The ability survives.'),
('The pair (s, A)','A','s','No. It has disappeared.')],[153,88,106,171],0)
p('Exact return excludes the second pair. If we record only where A went, both proposals say A. The failed proposal is an alternative we can describe in the proof. It need never occur inside the system.')
head('3. Ask whether the “no” is already a logical operation')
p('A refutation explains why a particular proposal would contradict a requirement. A general operation of negation would have to work on statements inside the system. Our refutation uses the logic of the proof to reason about the system.')
note('A precise limit','The rule can impose an obligation while allowing every destination. If we define a meaningful rule as one that rejects a particular move, we put the desired “no” into the definition.',warm,cream)
end('Renewal.lean   /   no_dead_end, first_exclusion, all_destinations_wrong_basis.   •   Logicality, lines 217–225, 259–278')
# 5
begin('04    /    Starting from one yes','Can a yes ever force a missing step?','Take the proposed admitted states as given for this test. Require a possible future and a possible past for each one. Allow several possible outcomes.')
p('A filled dot marks a required move. An open circle forbids that move. A question mark leaves it open. Each row gives the starting state. Each column gives a proposed destination.')
matrixrow([['1?','??'],['11','11'],['11','10']],['Start with one yes','Allow every step','Remove only B to B'],names='AB',size=27,high=[[(0,0)],[(1,1)],[(1,1)]])
head('1. Fill every undecided position with yes')
p('The middle proposal works. Both states have a future and a past. This construction works at any size. Adding possible steps between admitted states cannot destroy an existing predecessor or successor. So any collection of required yeses alone permits an all-yes completion.')
head('2. What if we already have some noes?')
p('The same construction gives an exact test. No step can be both required and forbidden. Every row and every column needs at least one unblocked position. If those conditions hold, allow every unblocked step. If a whole row or column is blocked, renewal is impossible.')
head('3. Compare the last two proposals')
p('Both work. B can still go to A and A can still produce B. Yet they disagree about B to B. If the rule promises to reproduce its entire set of permitted moves on these fixed names, returning the last proposal in place of the middle one breaks that promise.')
note('Which assumption is doing the work?','We compared candidate rules on one domain. Exact preservation of their entire sets of moves is an optional stronger test. Reproducing a basis may allow individual relationships to change.')
end('Renewal.lean   /   completion_iff, positives_never_force_no, renewal_upward, viable_substitute.   •   Counts on page 94.')
# 6
begin('05    /    The effect of a rule','What does allowing everything do?','A rule can have a recognizable effect even when it rejects no destination. To see it, put two rules in succession and ask only which endpoints are possible.')
head('1. First try the instruction “stay here”')
p('Let F exchange A and B. Put a step that stays where it is before F or after F. From A we still end at B. Starting from B we still end at A. Staying put leaves the effect of F unchanged.')
head('2. Replace “stay here” with “anywhere”')
rect(L,y,B,152,pale,6)
for j in range(2):
    x=L+23+j*262
    cap(x+106,y+21,['Exchange, then anywhere','Anywhere, then exchange'][j],10.7,teal)
    h=y+77
    node(x+20,h,'A',ink)
    if j==0:
        node(x+106,h,'B')
        arrow(x+36,h,x+90,h)
        for d,v in [(-25,'A'),(25,'B')]:
            node(x+192,h+d,v,warm)
            arrow(x+122,h,x+176,h+d,warm)
    else:
        for d,v,w in [(-25,'A','B'),(25,'B','A')]:
            node(x+106,h+d,v,warm)
            node(x+192,h+d,w)
            arrow(x+36,h,x+90,h+d,warm)
            arrow(x+122,h+d,x+176,h+d)
    cap(x+106,y+139,'Both endpoints are possible.',10.1,dim)
line(M,y+13,M,y+139)
y+=165
p('This works with any rule F that gives every state a predecessor and a successor. If “anywhere” is last, take a step of F and then go wherever you want. If it comes first, go to a predecessor of the desired destination and then take the step of F.')
eq('F then anywhere  =  anywhere  =  anywhere then F',12.3)
head('3. Could another rule have that same property?')
p('Suppose a reproducing rule stays unchanged when combined on either side with every reproducing rule. Combine it with “anywhere.” The result must be the original rule. By step 2 it also allows every destination. This characterizes “anywhere” uniquely.')
note('What survives the two steps?','This is the absorbing element for composition of these relations. It removes all dependence of the possible endpoints on the start. With only one state, “stay here” and “anywhere” coincide.')
end('Renewal.lean   /   via_renewing, identity_in_sequence, unrestricted_in_sequence, absorbing_iff_open')
# 7
begin('06    /    A retained answer','How can the “no” get inside?','It is one thing for us to describe a failed proposal. How could the system itself encounter a question with two different answers?')
head('1. Look at the difference the manuscript already contains')
p('A whole state properly contains its basis. If the basis contains a rule r, there is an item inside the basis and something extra, say m, outside it. Both belong to the whole state. Asking “Is this part of the basis?” gives yes for r and no for m.')
p('Strict containment supplies this membership difference. To use it as an internal question, the system must be able to recognize membership. And two items inside one state still give us only one state.')
head('2. Distinguish describing a rule from obeying it')
p('Imagine that two admitted states carry descriptions. One describes a rule that continues. The other describes a rule that permits no step. Ask whether the described rule can reproduce. The two answers differ. The carrier of a description can continue even when the described rule cannot.')
p('This illustration adds a representation of both proposals. If each description instead had to govern its carrier, the silent proposal could have no admitted carrier at all.')
head('3. Require this answer to survive every step')
rect(L,y,B,88,pale,6)
for xx,ss,col in [(L+96,'YES',teal),(R-96,'NO',warm)]:
    rect(xx-48,y+20,96,46,col,5)
    label(xx,y+49,ss,'Bold',13,white,'center')
for v in [34,54]:
    line(M-103,y+v,M+103,y+v,dim,1.2,True)
    arrow(M+(88 if v==34 else -88),y+v,M+(106 if v==34 else -106),y+v,dim)
line(M-9,y+26,M+9,y+62,warm,2.3)
line(M+9,y+26,M-9,y+62,warm,2.3)
y+=101
p('Any move from yes to no, or from no to yes, would change the answer. Both moves are forbidden. Conversely, allowing all moves within each answer class gives a reproducing rule, since each state can still produce itself.')
note('The two ingredients','A question with two answers supplies the difference. Preserving its answer turns that difference into forbidden moves. Keeping an answer everyone shares rules out no move by itself.')
end('Renewal.lean   /   strict_internal_contrast, mentioned_proposals, enacting_excludes_silence, carried_no, largest_preserving')
# 8
begin('07    /    A concrete witness','Where does our Lean model say no?','Keep one fixed construction throughout. First change the proposed output. Then change an input. Finally compare two inputs that are both admitted.')
head('1. A rejected output')
p('Start at an admitted state and keep its actual successor. Claim the returned basis is zero. The claim fails. The actual basis is a kernel whose value at the origin is one. The move remains possible with the correct basis.')
head('2. A rejected input')
p('Now replace the basis stored inside the starting state with zero. This altered candidate fails admission. Applying the specified update any number of times cannot make that candidate admissible.')
head('3. A forbidden move between two admitted states')
p('Use the same basis, phase and direction. Store the same nonzero function in different numbered slots. Ask a single question in both states. Is the function in slot 0 identically zero?')
table(['State','Slot 0','Slot 1','Is slot 0 zero?'],[
('A','Constant one','Zero','No'),
('B','Zero','Constant one','Yes')],[80,142,142,154],1)
p('Both states reproduce. The construction transports the functions by an invertible operation. Zero stays zero, and a nonzero function cannot become zero. The answer at A is always no. The answer at B is always yes.')
eq('A can continue.     B can continue.     A cannot reach B.',11.7)
p('No future state reached from A can coincide with any future state reached from B. A direct move between the two histories in either direction would contradict the preserved answer.')
note('What made this possible?','The construction supplies separate content slots, a test of equality and transport that keeps its answer. These supply a real example of the mechanism on page 7. Bare reproduction leaves their origin open.',warm,cream)
end('SelectedDistinction.lean   /   output_and_admission, native_answers, native_orbits_separated.   •   Sources on page 94.')
# 9
begin('08    /    Recognizing a return','Must A know that it reproduced?','Go back to a single yes. A produces A, carrying the same rule. Where, in that event, would a judgement about failure have to appear?')
rect(L,y,B,105,pale,6)
chain([L+48,L+122,L+196],y+39,'AAA',teal)
line(M,y+14,M,y+91)
cap(L+B/4,y+81,'What happens',10.6,teal)
node(M+54,y+39,'A',teal)
arrow(M+73,y+39,M+109,y+39)
node(M+127,y+39,'A',teal)
rect(M+153,y+21,85,36,cream,5)
cap(M+195,y+43,'“It worked”',10.5,warm)
cap(R-B/4,y+81,'A possible extra message',10.6,warm)
y+=119
head('1. Remove the message')
p('The left-hand loop still supplies the rule, the next state and another opportunity to apply the rule. Page 3 even lets the state contain a literal copy of the rule. A message about what happened plays no part in satisfying those requirements.')
head('2. Ask exactly what has failed')
table(['Claim','What it means','Can A still reproduce?'],[
('“That output is wrong.”','A proposed pair fails the return conditions.','Yes, with a correct pair.'),
('“This input is rejected.”','The candidate never qualifies as an input.','The test stops at admission.'),
('“A cannot reproduce.”','A is admitted, but no valid return from A exists.','This defeats the claimed guarantee for A.')],[154,191,173],0,10.55,14)
head('3. Try sending the last message through A’s own return')
p('Receiving a message by a valid return from A gives an example of such a return. The message “There is no valid return from A” would refute the event that delivered it. A working return can still report a failed proposal, an earlier attempt or a different input.')
note('The subject matters','A system can report its own mistakes. The carrier of a sound report must succeed in some respect that the report leaves intact. This argument requires no second observer and no rule for finding a return.')
end('Renewal.lean   /   no_negative_self_status, report_subject, other_subject.   •   Logicality, lines 426–476')
# 10
begin('09    /    Which candidates count?','What would force two different records?','Take the same loop. Now we, as investigators, put a second candidate B beside A. Nothing produces B, and B has no valid return.')
rect(L,y,B,116,pale,6)
for j,(rows,title) in enumerate([(['1'],'One admitted state'),(['10','00'],'Two proposals to compare')]):
    cx=L+B*(.25+.5*j)
    matrix(cx+3,y+(22 if j==0 else 11),rows,'AB'[:len(rows)],26)
    cap(cx,y+100,title,10.8,teal if j==0 else warm)
line(M,y+13,M,y+103)
y+=129
p('A filled dot is a valid return. An open circle rules one out. The two tables give exactly the same successful history. The larger table raises a new question about a candidate that never occurs in that history.')
head('1. Suppose A and B share a single record, X')
p('Suppose the next step depends only on X. To keep the return from A possible, X must have a next step. To keep B from acquiring a spurious return, the very same X must have no next step. Those demands cannot both be met.')
eq('Exact records + different return status   ⇒   distinct records',11.95)
head('2. Identify the extra demand')
p('We supplied B and required the exact set of possible successor records for every proposal, even when that set is empty. A rule that only carries successful moves forward may keep X and its loop. If we give it only admitted inputs, every input has a return and one record still works for this comparison.')
head('3. How much must a record tell us?')
p('For the single question “Is some return possible?”, the exact test is simple. Any two proposals with the same record must agree on that question. Conversely, call a record positive if some proposal with that record can return. Agreement makes this correct for every proposal.')
note('Read the implication in the right direction','The requirement to handle both proposals forces the difference. The loop alone never asks for B. A proof that an answer depends only on a record still leaves open who can read it and how.',warm,cream)
end('Renewal.lean   /   reads_status_iff, one_record_limit, one_sided_limits, exact_forces_status, exact_on_success')
# 11
begin('10    /    Repeating the comparison','Can more than two groups emerge?','Suppose we include rejected candidates. Try to tell candidates apart using only whether every step of one can be matched by a step of the other, in both directions.')
head('1. Start with a table and ignore all the labels')
rect(L,y,B,134,pale,6)
matrix(L+76,y+12,['010','100','000'],'ABC',25)
for i,(x,s) in enumerate([(L+186,'A'),(L+260,'B')]):
    node(x,y+48,s)
arrow(L+204,y+42,L+242,y+42)
arrow(L+242,y+54,L+204,y+54)
node(L+223,y+95,'C',warm)
arrow(L+294,y+67,L+337,y+67,dim)
rect(L+356,y+18,141,42,light,4)
rect(L+356,y+75,141,42,cream,4)
cap(L+426,y+43,'A, B can continue',10.4,teal)
cap(L+426,y+100,'C has no return',10.4,warm)
y+=147
p('A and B exchange places. C has no step. On the first comparison, A can do something that C cannot match. So can B. At the next comparison, A and B each lead back into the same group. Repeating the test never separates them.')
head('2. Prove this for arbitrarily many proposals')
p('Assume each valid return lands somewhere that can return again. For any two candidates that can continue, take any step from the first. The second has a step too. Both destinations can continue, so they match under the proposed grouping. The same argument works in reverse.')
p('Two candidates without any return match because neither poses a challenge. A candidate with a return can never match one without. This proves that agreement on the existence of a return gives the coarsest grouping that passes the test.')
note('What repeated matching can recover','With both kinds present and ordinary yes/no answers, exactly two groups suffice. On admitted states alone one group suffices. Finer comparisons can survive if we supply more distinctions. No internal naming of either group follows.')
head('3. Try dropping the assumption about destinations')
p('Let A return to itself and B go to C, with C stranded. A and B both move, but only A can move twice. A difference appears on the second comparison. Here a raw step can lead to failure, which a valid reproductive event was required to avoid.')
end('Renewal.lean   /   matching_requires_status, coarsest_status, status_without_closure.   •   Finite check on page 93.')
# 12
begin('11    /    The selected construction','Can a perfect cycle fool us?','Watch the phase, direction and every content section forever. Is that enough to recognize a valid return in the Logicality construction?')
head('1. Change just the stored kernel')
p('Take any admitted state S. Make a second candidate Z by setting its stored kernel to zero. Leave all other fields exactly as they were. The required kernel K has value one at the origin, so Z fails admission.')
rect(L,y,B,161,pale,6)
for j in range(5):
    x=L+148+78*j
    cap(x,y+21,'Start' if j==0 else ('Return' if j==4 else 'Step '+str(j)),9.6,dim)
    for k,col in enumerate([teal,warm]):
        v=y+55+50*k
        dot(x,v,17,white)
        dot(x,v,17,dim,False,.8)
        a=-math.pi/2+j*math.pi/2
        arrow(x,v,x+13*math.cos(a),v+13*math.sin(a),ink,1.65)
        if j<4:line(x+22,v,x+56,v,muted,.95,True)
for k,(lab,col) in enumerate([('S carries K',teal),('Z carries 0',warm)]):
    label(L+16,y+59+k*50,lab,'Bold',11.3,col)
cap(M,y+146,'Each arrow shows the computed direction. The starting direction points up.',10.1,dim)
y+=175
head('2. Follow the same calculation on both candidates')
p('The phase and direction determine the matrix that moves the frame and content. Changing the kernel leaves that matrix alone. Transporting the zero kernel keeps it zero. So erasing the kernel before a step gives exactly the same result as erasing it afterwards.')
eq('stepⁿ(Z) = eraseKernel(stepⁿ(S))',12.6)
p('This works at every step. At step four S returns to S, so Z returns to Z as well. With content indexed by natural numbers, every native additive equation agrees at corresponding steps.')
head('3. Check which returns actually count')
p('The full test is a valid frame and a stored kernel equal to K. Only S passes. Even the entire history of the three visible fields cannot distinguish them.')
note('A calculation can repeat outside the admitted domain','Z fails admission. Its sequence contains no valid events. Every admitted state in this construction reproduces.',warm,cream)
end('SelectedDistinction.lean   /   erase_orbit, matched_cycles, no_record_reader, full_test, equations_agree')
# 13
begin('12    /    An internal example','How can a working state say “no”?','Use a functioning state to carry a claim about a proposed input. The construction already provides arithmetic registers and formulas. What information should we give them?')
head('1. Let a single number specify the proposal')
p('Start with an admitted state S. Keep its kernel, direction and content. Put the natural number n in the phase field of a separate candidate. A valid phase has absolute value one. Among the natural numbers, only 1 qualifies.')
eq('candidate with phase n reproduces   ⇔   n = 1',12.1)
head('2. Put n into the working state’s registers')
p('Extend S with arithmetic registers, keeping its valid phase. Give it n as data and use the same native formula each time, “Does register zero equal 1?” Its negation says that the proposal fails. The reporter reproduces in every row.')
table(['Proposed phase','Reporter reproduces','Register 0 = 1','Candidate reproduces'],[
('0','Yes','False','No'),
('1','Yes','True','Yes'),
('2','Yes','False','No')],[120,138,105,155],1)
p('The Lean proof covers every natural n. It proves both that the prepared reporter has a valid return and that the appropriate formula holds there. Preparing that state is a construction we supplied. The ordinary successor has no obligation to invent it.')
head('3. Can a cleverer formula detect the hidden kernel?')
p('Give both candidates on page 12 registers based only on their identical visible histories. The registers must agree. Every native arithmetic formula on a prepared state depends for its truth only on those register values. No fixed formula can now classify both sources correctly.')
note('What the extra information bought us','In the phase example the number describes the proposal. The formula tests it. In the hidden-kernel example the missing fact never reaches the registers. Requiring that a formula also have an actual return checks admission separately.')
end('SelectedDistinction.lean   /   no_prepared_test, phase_criterion, phase_report.   •   ReproductiveSatisfaction.lean 22–46')
# 14
begin('13    /    Waiting for a verdict','When does silence mean failure?','Suppose a signal arrives when a valid return occurs. After waiting a while, can we turn the absence of a signal into the first “no”?')
head('1. Stop watching at any finite time')
rect(L,y,B,121,pale,6)
for k,lab in enumerate(['No signal ever','One late signal']):
    v=y+44+k*42
    label(L+15,v+4,lab,'Bold',10.5,ink)
    for j in range(8):
        xx=L+154+j*42
        if j<7:line(xx+7,v,xx+35,v,linecol,1.1)
        signal=k==1 and j==6
        dot(xx,v,5.4,teal if signal else muted,signal,1.1)
        if signal:cap(xx,v+22,'return',9.4,teal)
line(L+385,y+22,L+385,y+104,warm,1.3,True)
cap(L+270,y+17,'What we have seen so far',9.8,dim)
cap(L+450,y+17,'Later',9.8,warm)
y+=134
p('The two records agree up to the dashed line. The signal could always come one observation later. A known deadline for every possible return would change the answer. Waiting by itself supplies no such deadline. Even the clock and the signal were extra assumptions.')
head('2. Separate truth from a way to decide it')
p('Give A a loop. Give B a loop exactly when a proposition P holds. These are the only possible moves. Every actual result can continue. Now B has a return precisely when P is true.')
p('Even claiming a correct yes/no value exists for B in every such system gives “P or not P” for arbitrary P. Classical logic accepts this principle. It supplies no algorithm for deciding arbitrary P. The phase test on page 13 has a simple algorithm because the proposals have a specific form.')
head('3. What about a logic that must express its own conditions?')
p('The manuscript asks how claims about membership and equality acquire authority inside the solution. Taking that demand seriously makes representation a goal. A successful return witnesses a positive instance. It supplies no description of every unsuccessful alternative.')
note('The question for the next section','Which proposed alternatives must a solution be able to express in order to use its own rule? If the rule has to handle a rejected proposal alongside a success, and it has to preserve the options of each, page 10 forces a distinction. What would make those two obligations unavoidable?',warm,cream)
end('Renewal.lean   /   optional_return, boolean_cost, late_signal, no_finite_silence.   •   Logicality 217–225, internal-authority.md 630–632')
# 15
begin('14    /    Applicability','Can a rule reproduce its own condition?','Try a rule that really does exclude something. Can it pass on exactly when it applies, generation after generation, while carrying only cases that work?')
head('1. Give the rule just two possible moves')
rect(L,y,B,103,pale,5)
for j,t in enumerate(['00','11','00','11']):
    x=L+66+129*j
    rect(x-32,y+18,64,39,teal,5)
    label(x,y+44,t,'MonoB',16,white,'center')
    cap(x,y+81,['Start','First return','Second return','Third return'][j],10.25,dim)
    if j<3:arrow(x+40,y+37,x+88,y+37)
y+=116
p('Think of 0 and 1 as two marks. Each input is a pair. The complete rule sends 00 to 11 and 11 to 00. We have specified two positive relationships. We have given the rule no instructions for answering a yes/no question.')
head('2. Read the condition from the moves')
p('Which pairs ever serve as inputs? Exactly 00 and 11. Which pairs come back as outputs? Exactly the same two. With two available marks, this says that the marks match. Equality here is our description of the pattern after inspecting the arrows.')
eq('can start a move   ⇔   can be returned by a move',12.4)
head('3. Give every result a copy of the condition')
p('Let a result carry the rule, its condition and the new pair. The next result can carry precisely the same rule and condition with the other pair. The condition applies to the pair in every result. Neither 01 nor 10 ever occupies that position.')
p('The complete rule already implies that 01 fails. In that sense the exclusion is implicit. A separate claim would be that the system can put 01 in the input position. Which operation could do that?')
note('Yes, in the structural sense','A genuine restriction can reproduce with only successful instances. The example tests whether reproduction forces a negative example. It does not derive these two moves, or their logical authority, from the short datum.')
end('Renewal.lean   /   condition_exists_iff, same_condition, range_of_returns, literal_condition, alternating_condition, selective_carriage')
# 16
begin('15    /    Making proposals','Where could the first failed case come from?','Both marks needed for 01 are already present. Try two ways of reusing them. The difference is what may be taken apart.')
head('1. Copy a whole pair')
p('Starting with 00, either keep it or follow the rule. Every finite sequence of those operations gives 00 or 11. Even going backwards along a genuine arrow cannot get us out. The same argument works in any system whose possible inputs are exactly its returned cases.')
head('2. Copy the two positions independently')
rect(L,y,B,136,pale,6)
for x,s in [(L+55,'00'),(L+205,'11')]:
    for j,v in enumerate(s):
        xx=x+33*j
        rect(xx-13,y+15,26,27,teal if (x==L+55)==(j==0) else white,3)
        label(xx,y+34,v,'MonoB',14,white if (x==L+55)==(j==0) else dim,'center')
for x,dest,v in [(L+55,L+130,'0'),(L+238,L+163,'1')]:
    arrow(x,y+48,dest,y+74,teal)
    rect(dest-13,y+79,26,27,cream,3)
    label(dest,y+98,v,'MonoB',14,warm,'center')
cap(L+146,y+124,'The new proposal is 01',10.35,warm)
line(L+285,y+14,L+285,y+122)
matrix(L+401,y+12,['10','01'],'01',26,hi=((0,1),(1,0)))
cap(L+400,y+106,'Row = first mark',10,dim)
cap(L+400,y+122,'Column = second mark',10,dim)
y+=149
p('The two filled dots mark applicable pairs. The open circles mark pairs we can now propose even though the rule cannot act on them. Here the table is about the parts of one input. Its cells do not describe transitions between inputs.')
head('3. Find the exact dividing line')
p('List every first part and every second part appearing in successful pairs. Independent reuse makes every combination of those lists available in one round. Further rounds add no new parts. A rejected combination appears exactly when a cell in that product is missing.')
note('What was added?','We added permission to combine parts as proposals. We did not require the mixed pair to be a successful result. If every combination already works, even this extra permission forces no failure.',warm,cream)
end('Renewal.lean   /   formation_safe, generation_iff, returns_only, crossed_pairs, alternating_cross.   •   Counts on page 92.')
# 17
begin('16    /    Identifying a condition','Can the two successes tell us the rule?','Now take away the description of the rule. Keep only its answers on the cases available to the system. Could we recover its exact boundary from those answers?')
table(['Proposed condition','00','11','01','10'],[
('The two marks agree','Yes','Yes','No','No'),
('Also allow 01','Yes','Yes','Yes','No'),
('Every pair is allowed','Yes','Yes','Yes','Yes')],[212,76,76,77,77],0)
p('If we can ask only about 00 and 11, all three conditions give the same answers. Seeing a million more successful alternations changes nothing. On page 15 we knew the complete list of moves. Here we have observations and no promise that they exhaust the list.')
head('1. Compare with “allow everything”')
p('Any case on which the two conditions disagree must be a failure of the original. To exhibit a difference through examples alone, the system must be able to present at least one such failure.')
head('2. Compare with every more permissive condition')
p('Pick a particular rejected pair, say 01. Consider a rival that accepts just this one extra pair. The only example that can expose the difference is 01 itself. Repeat the argument for each rejected pair. Conversely, if each failure is available, any genuine expansion changes an available answer.')
eq('Expose every expansion   ⇔   represent every rejected case',11.7)
head('3. Could that rival reproduce too?')
p('Yes, under the structural conditions. Add a loop from 01 to itself. It supplies both a past and a future for 01. Every old successful state has exactly the same predecessors and successors as before. No observation confined to the old moves detects the change.')
note('What the proof assumes','This comparison allows rival rules. It uses only answers on represented cases as evidence. A known formula, a restriction on the rivals or a guarantee that the positive list is complete can give more information.',warm,cream)
end('Renewal.lean   /   exposes_iff, identification_iff, only_successes, each_condition_possible, unseen_extension')
# 18
begin('17    /    The returned basis','Can the rule itself be the failed case?','Return to the manuscript. We do not have to look far for a candidate. A successful event already hands back two things, the basis B and a whole state S.')
rect(L,y,B,133,pale,6)
rect(L+45,y+20,158,91,white,5)
label(L+57,y+39,'Whole state S','Bold',11,ink)
rect(L+57,y+53,83,39,light,4)
cap(L+98,y+77,'Basis B',11.2,teal)
dot(L+170,y+72,6,warm)
cap(L+170,y+104,'extra',9.2,warm)
arrow(L+214,y+45,L+266,y+45,teal)
arrow(L+214,y+88,L+266,y+88,warm)
label(L+282,y+41,'Offer S as the whole','Bold',11.45,teal)
label(L+282,y+58,'S contains B and something more.','Body',10.85,text)
label(L+282,y+85,'Offer B as the whole','Bold',11.45,warm)
label(L+282,y+102,'B has nothing beyond itself.','Body',10.85,text)
y+=145
head('1. Try the basis in the other position')
p('An admitted whole must properly contain B. If B itself can be presented for that job, it fails immediately. This is a specific negative case obtained from the very same successful output. No search through alternative worlds is needed.')
head('2. Check whether the substitution is meaningful')
p('A rule and a whole state may be different kinds of thing. In the active Lean construction the basis is a kernel. A whole state also has a phase, a direction and content. Reading the kernel out of a state does not automatically fill these other fields.')
head('3. Can the kernel alone pick a valid direction?')
p('Suppose a way to turn the kernel into a single state respects reversal of both coordinate axes. The selected kernel is unchanged by that reversal. Its chosen state would therefore have to be unchanged too. Its direction would equal its own negative, so it would be zero. Admission requires a unit direction.')
note('A precise conditional result','A conversion that respects even this reversal produces a rejected candidate. Filling the missing fields with zeros is one example. The conversion is an extra operation. Selecting a direction with additional information escapes this argument.')
end('Renewal.lean   /   basis_as_candidate.   •   SelectedDistinction.lean   /   no_neutral_lift, empty_frame_example')
# 19
begin('18    /    A working example','Can one return specify the whole test?','Take any successful state S of the selected construction. We can recover the exact applicability condition from three measurements of S.')
head('1. Measure a single successful result')
table(['What we read','Value on every success','Can this field change?'],[
('Stored kernel','The selected kernel K','The kernel stays fixed.'),
('Absolute value of the phase','1','Different phases can qualify.'),
('Squared length of the direction','1','The direction can rotate.')],[184,146,188],1)
p('Compare a proposed state with S on these three quantities. The proposal is admitted if and only if they agree. We can replace S by any later return and get exactly the same test, even on proposals we have never seen.')
p('The construction supplies the measurements and the use of equality. We have yet to derive either from the bare datum. The proof gives no algorithm for comparing arbitrary kernels.')
head('2. Try mixing the parts of successful states')
p('Take the kernel from one success, the phase from another and the whole direction from a third. Choose any content. All three conditions still hold.')
head('3. Split a direction into two coordinates')
table(['Direction','Where its parts came from','Squared length','Admitted?'],[
('(1, 0)','An actual input','1','Yes'),
('(0, −1)','Its immediate return','1','Yes'),
('(1, −1)','First part of input, second of return','2','No'),
('(0, 0)','First part of return, second of input','0','No')],[88,222,112,96],None,10.65,13.7)
note('The same issue as 00 and 11','The two coordinates must satisfy a joint condition on their squared length. Reusing them separately exposes two failures, with the other fields kept valid.',warm,cream)
end('SelectedDistinction.lean   /   profile_iff, condition_from_return, whole_fields, coordinate_cross')
# 20
begin('19    /    A condition stored inside','Can the test itself travel with the state?','On page 13 we supplied a formula to the reader. Now put the actual code of that formula inside the working state, beside the argument it tests.')
head('1. Use a family where the exact condition is simple')
p('Start from a valid source. Consider proposals that replace its phase by a natural number n and keep everything else. Their full condition of applicability is n = 1. A separate, valid state can carry both the formula and a proposed n in its registers. We call this a packet.')
rect(L,y,B,132,pale,5)
for j in range(3):
    x=L+21+j*173
    cap(x+64,y+22,['Start','After one return','Every later return'][j],10.2,ink)
    for k,(what,val,col,bg) in enumerate([('Test code','85',teal,light),('Argument','1',ocean,white)]):
        t=y+34+38*k
        rect(x,t,128,32,bg,4)
        label(x+9,t+20,what,'Bold',10.3,col)
        label(x+116,t+21,val,'MonoB',13,col,'right')
    if j<2:arrow(x+134,y+67,x+166,y+67)
cap(M,y+122,'The rest of the source state continues to evolve.',9.8,dim)
y+=145
head('2. Follow the designated argument')
p('The selected encoding gives the formula “argument equals 1” the number 85. Every ordinary return keeps the code and its argument intact. Starting at 1, no later return can be a packet with a different argument, even if we allow its underlying source to change.')
head('3. Check what the stored formula means')
p('For every natural n the carrier has a valid return. The stored formula holds there exactly when the proposed phase n gives a state that reproduces. This correspondence covers every n, while a particular history can continue to carry just 1.')
note('What has actually been shown','The system stores a real condition for this family and can keep one successful case indefinitely. Other arguments can be written in the language. The claim concerns the designated argument on this history. General admission of an arbitrary source remains a separate question.')
end('SelectedDistinction.lean   /   phase_criterion, stored_phase_condition, packet_orbit_only_one, phase_code.   •   FormulaWitness.lean')
# 21
begin('20    /    Reusing a description','What if the rule can try its own code?','Start with the successful packet from page 20. The code and the proposed phase are both stored as numbers. Try copying the code into the argument position.')
rect(L,y,B,122,pale,5)
for j,(a,b,ttl,col) in enumerate([('85','1','Original packet',teal),('85','85','After copying',warm)]):
    x=L+39+j*278
    cap(x+82,y+20,ttl,10.7,col)
    for k,(v,tagline) in enumerate([(a,'Code'),(b,'Argument')]):
        xx=x+k*88
        rect(xx,y+46,77,39,teal if k==0 else col,4)
        label(xx+38.5,y+72,v,'MonoB',16,white,'center')
        cap(xx+38.5,y+102,tagline,10,dim)
line(L+77,y+46,L+77,y+32,teal,1.35)
line(L+77,y+32,R-75,y+32,teal,1.35)
arrow(R-75,y+32,R-75,y+44,teal)
arrow(M-31,y+68,M+31,y+68,dim)
y+=136
head('1. Use only what was handed back')
p('The copied number 85 fails the condition n = 1. The state carrying the test still reproduces. The rejected proposal is already expressible using a value in the successful state. The new step is permission to use that value in the other position. The formula tests a numerical phase. It makes no statement about the truth of its own syntax.')
head('2. Change the numbering')
p('We could choose a numbering where this formula has code 1. But “n = 1” and “1 = n” are two different expressions of the same condition. If both are available and different expressions have different codes, at least one code differs from 1. Copying that one suffices.')
head('3. Compare a calculation with a return')
p('There is a second route. Add the successful argument to itself to make 2. Both copying and doubling are available register calculations. Each gives the same result whether done before or after an ordinary return. Neither result could be reached by ordinary returns alone from this packet.')
note('The next question','Which parts of a returned result must be reusable as inputs? The current construction permits the two calculations. The structural datum has yet to explain why a system must permit either one. Requiring every proposed input to succeed would remove the very distinction we are looking for.',warm,cream)
end('SelectedDistinction.lean   /   copy_code, copied_case, two_presentations, twice_packet, extra_calculation')
# 22
begin('21    /    The next input','Which parts have to come back?','A rule gives us a basis B and a new whole T. The next event uses B as its rule and T as its input. What if we look inside T?')
head('1. Follow a part to the next input')
p('If T carries a mark, the mark occurs inside a working input. This gives no way to detach it. Even mixing two returned pairs (B, T) and (B, U) gives us nothing new. Taking B from the first and U from the second just recovers (B, U).')
head('2. Let either mark become the next whole input')
p('Try a stronger example. One rule handles single marks and pairs. A single mark produces a pair starting with itself and ending with the other mark. From a pair we can take either mark and use it alone. Here are all the arrows.')
rect(L,y,B,124,pale,5)
for k,(a,b) in enumerate([('0','01'),('1','10')]):
    xx=L+74+233*k
    node(xx,y+38,a,ink,15)
    node(xx+82,y+38,b,teal,16)
    arrow(xx+20,y+38,xx+61,y+38)
    for v,dx in [('0',-41),('1',41)]:
        arrow(xx+82+dx*.30,y+54,xx+82+dx*.77,y+75,ocean)
        node(xx+82+dx,y+91,v,ocean,13)
line(M,y+15,M,y+109)
y+=136
p('Read from top to bottom, then feed the blue mark back at the top. Both 0 and 1 really work on their own. Both pairs return. Yet we never get 00, even though its first 0 occurs in 01 and its second 0 occurs in 10.')
head('3. Which cases can the system try?')
p('We can allow just the four working inputs, or also let the system propose 00. Both choices accept every return and keep the same six arrows. To build 00 from the two pairs, we need their marks available together and permission to pair them in those positions.')
note('What reproduction forces','When the inputs with a step are exactly the returned wholes, those wholes form the smallest set of proposals that accepts every return. Using either part on its own still leaves open which combinations we can try and which will work.')
end('Renewal.lean   /   returns_as_input, outer_pair, minimal_menu, two_menus, split_balanced, separate_inputs')
# 23
begin('22    /    Reading one mark','Does each mark have a rule of its own?','Go back to 00, 11, 00 on page 15. Cover either mark. The mark you see flips every time.')
rect(L,y,B,129,pale,5)
for j,(nm,values,col) in enumerate([('Whole',['00','11','00','11'],ink),('First mark','0101',teal),('Second mark','0101',ocean)]):
    yy=y+24+j*40
    label(L+18,yy+4,nm,'Bold',11.6,col)
    chain([L+155+104*i for i in range(4)],yy,values,col)
y+=142
head('1. Ask for every possible next value')
p('On the two available wholes, a single mark tells us exactly what can happen to that mark. Every local option occurs, and every actual step obeys the local rule. Nevertheless, 01 never appears. We could even let the two marks be two readings of one switch.')
head('2. Now let every combination work')
p('Keep the same candidates as on page 22. This time, flip both marks in every pair. The pairs 00 and 11 exchange places, as do 01 and 10. Each mark works with every partner. Still, no arrow begins or ends at a single mark. Even complete freedom to replace either part in its slot does not make it a whole input.')
head('3. Locate the hidden change in the question')
p('Could we have forced all four pairs? Require that each mark alone predicts its exact next options on every proposed pair, even a rejected one. A failed case has no options. Starting from a single success, change just the second mark. The first mark still predicts a next value, so the mixed case must work. Now keep its second mark and change the first.')
eq('Change one slot at a time      00  →  01  →  11',11.7)
note('Why that stronger reading forces all pairs','The existence of a next step now depends on the first mark alone and also on the second alone, everywhere on the product. One success forces every pair to succeed. Applying this argument only to successful wholes would skip the very cases at issue.',warm,cream)
end('Renewal.lean   /   synchronized_parts, paired_balanced, all_pairs_without_single_marks, exact_raw_product')
# 24
begin('23    /    Timing','Can one mark move while the other waits?','Put each mark on a two-place ring. At every tick it moves one place forward.')
pairseq(['00','11','00'],['00','10','11'],'Both advance together','First moves, then second')
head('1. Start from the same pair')
p('Both marks follow their own instructions. A shared clock keeps them equal forever. Let either one wait and we can make 10 or 01 as well.')
head('2. Change the periods')
p('Give the second ring three places. Even with one clock we now visit every pair.')
eq('00  →  11  →  02  →  10  →  01  →  12  →  00',13)
table(['Ring sizes','Pairs visited together','Pairs with separate timing'],[
('2 and 2','2 of 4','4 of 4'),('2 and 3','6 of 6','6 of 6'),('4 and 6','12 of 24','24 of 24')],[126,174,218],1)
p('The pair returns after the least common multiple of the two periods. With four and six places the positions stay even together or odd together. Half the pairs are missing.')
head('3. Remove the clocks from the argument')
p('Allow any local moves on two parts and let either move while its partner waits. To reach a chosen pair, do the first path, then the second. Conversely, read any joint path one part at a time, skipping the waits. Each part followed a permitted path.')
note('What makes this work','Every combination of individually reachable values is now reachable. This needs a space of pairs and the freedom to let either part wait. Reproduction alone supplies neither.')
end('Renewal.lean   /   separate_walk_iff.   •   verify.py checks rings of sizes one through eight on page 91.')
# 25
begin('24    /    A test using relationships','Can we recognize two reusable parts?','Forget the names of the marks. Start with whole cases and two ways to say “these agree.” Can the first aspect of any case coexist with the second aspect of any other?')
matrixrow([['10','01'],['10','11'],['11','11']],['Two islands','One corner missing','All combinations'],'01',25,high=[(),((0,1),),()])
p('Filled dots are wholes. Shared rows and shared columns record the two kinds of agreement. We assume each is an equivalence relation.')
head('1. Can we get from any dot to any other?')
p('Link dots sharing a row or column. These links record agreement. The left board has two isolated dots. It never violates a three-corner test, since there are no three corners to test. The middle board connects all its dots.')
head('2. Can we turn every corner the other way?')
p('On the middle board go down from 00 to 10, then across to 11. Can we go across first, then down? We would need 01. The right board has that case.')
head('3. Why these two tests are sufficient')
p('Take a path between any two dots. Whenever a vertical move is followed by a sideways one, reverse their order. Each swap removes one out-of-order pair. Eventually all sideways moves come first. The turning point has the starting row and the ending column.')
p('Conversely, if every combination exists, it supplies a two-move path and every missing corner. There is just one whole per combination exactly when agreement in both respects identifies the whole.')
note('Which board are we testing?','This tests which combinations occur among proposals or successes. A path here follows agreements between cases. Page 30 asks when the rule actually allows those moves in time.',warm,cream)
end('Renewal.lean   /   exchange_iff, unique_exchange_iff.   •   Complete board counts on page 91.')
# 26
begin('25    /    Selecting a domain','When does every combination have to work?','Separate two questions. Can some reproducing domain contain a new pair? Must the domain we started with already contain it?')
head('1. Try to guarantee a new whole for every rule')
p('Take any two successful wholes A and B. Suppose a way of mixing them makes C, different from both. Consider a rule with just two events, A returning A and B returning B. It fully reproduces its inputs and leaves out C. Thus a mixing operation safe for every such rule can only select one of its arguments. Either selection is always safe.')
head('2. Now keep one rule fixed')
p('Call a domain full when its members are eligible, each can continue, and all their possible outputs together give exactly the domain back. Suppose A can belong to a full domain omitting C, and B can belong to another that also omits C.')
eq('domain of A   ∪   domain of B   still omits C',12)
p('Every member retains a predecessor and a next step. No step escapes the union. So the two examples together still need not bring in C. This argument requires the same rule and eligibility for both domains.')
head('3. Admit everything that can belong to a full domain')
p('Now supply all raw pairs. Require eligibility separately for each part and allow every simultaneous combination of the two local moves. Call a value viable if it belongs to some full domain. Then we get an exact answer.')
eq('(a,b) viable   ⇔   a viable and b viable',13)
p('Pair two full local domains. The result is full because predecessors and successors can be paired. Conversely, take a full joint domain and read just the first part. Any allowed first move can be accompanied by some move of its current partner. All first moves therefore stay inside the reading. The same holds for the second part.')
note('Why the largest domain matters','The two flips have two separate cycles, 00 with 11, and 01 with 10. Each cycle reproduces. The largest full domain contains both. Selecting that largest domain still gives no path between the cycles.',warm,cream)
end('Renewal.lean   /   safe_for_all_iff, avoid_together_iff, product_domain, viable_product_iff.   •   See also page 78.')
# 27
begin('26    /    A first refusal','Can we ask a smaller question?','We wanted a way to encounter a genuine “no.” Before trying to take a state apart, look at the two roles that are already present in a single event.')
rect(L,y,B,117,pale,6)
for k,(col,b,title) in enumerate([(teal,'B','A produces B'),(warm,'A','Can A produce A?')]):
    x=L+B*(.25+.5*k)
    node(x-54,y+42,'A',col);node(x+54,y+42,b,col)
    if k==0:arrow(x-36,y+42,x+36,y+42,col,1.8)
    else:
        line(x-36,y+42,x+36,y+42,col,1.5,True)
        for sign in [1,-1]:line(x-7,y+42+sign*8,x+7,y+42-sign*8,col,2.1)
    cap(x,y+87,title,11.4,col)
line(M,y+14,M,y+103)
y+=131
head('1. Let A and B be different')
p('In a reproducing domain let B be the unique next state of A. Then A cannot produce A. Yet A is a valid input, and B can also be used again. The rejection concerns the proposed arrow. Neither endpoint has failed as a state.')
head('2. Can the system itself make that proposal?')
p('It would suffice to let the system use A again in the destination slot of the question about A. We have to allow it to keep A available and put it in both places. An event that consumes A and returns only B need never perform that operation.')
head('3. Compare this with a contact table')
p('Once we impose the first return of the incidence construction on page 81, any positive table has two yeses whose parts cross to give a no. The proof produces a self-contact e and a row f that has a yes at i but is silent on e.')
eq('Q(e,e) = yes      Q(f,i) = yes      Q(f,e) = no',12.4)
p('Even the weaker condition that three yeses force a fourth is impossible here. The table lets us ask about the mixed cell. It can answer no.')
note('Which step remains open?','The datum must still explain why a system can form a particular question. Successful events, proposed events and contacts play different roles. Each needs its own justification.',warm,cream)
end('Renewal.lean   /   ordinary_pairing, rejected_repeat, forbidden_cross, no_rectangle_law')
# 28
begin('27    /    The selected geometry','When can we exchange a coordinate?','In the construction on page 19, keep all of A except its second direction coordinate. Borrow that one coordinate from B.')
head('1. Look at what each coordinate contributes')
p('For an admitted direction (u, v), the squared magnitudes sum to 1. Write q for the squared magnitude of v. The mixed direction has squared length')
eq('1 − q(A) + q(B).',15)
p('It is a valid input exactly when q(A) and q(B) agree. This tests admission only.')
head('2. Take B to be the actual next state')
p('The quarter turn exchanges the component magnitudes. Signs, phase and conjugation preserve them. So q(B) equals 1 minus q(A).')
table(['q(A)','q(B)','Mixed squared length','Admitted?'],[
('0','1','1 + 1 = 2','No'),
('1/4','3/4','3/4 + 3/4 = 3/2','No'),
('1/2','1/2','1/2 + 1/2 = 1','Yes'),
('3/4','1/4','1/4 + 1/4 = 1/2','No')],[88,88,209,133],2)
p('Row three has two components of magnitude about 0.7071. Each contributes 1/2. In the last row the entire mixture has squared length 0.5 and length about 0.7071.')
head('3. Describe the same event in two different frames')
p('Align the first axis with the original direction. The first row applies. Instead place that direction equally across the two axes. The third row applies. Lean verifies both choices for every actual step, transporting the complete event together.')
note('Why there is no contradiction','The original event remains valid in both frames. Choosing the second slot after moving the axes selects a different part to borrow. The two mixed proposals are different.')
end('SelectedDistinction.lean   /   coordinate_sum, coordinate_iff, share_after, adjacent_exchange, place_direction, two_frames')
# 29
begin('28    /    What survives a change of frame','What if the exchange must always work?','Try borrowing the second coordinate in every orthonormal complex frame.')
head('1. Choose the most revealing axes')
p('Align the first axis with A. Compare the directions of two admitted states.')
eq('A = (1, 0)      B = (c, d)      mixture = (1, d)',12.7)
p('The mixture has squared length one only if d vanishes. Then c has magnitude one. Undo the change of axes. The direction of B still equals c times the direction of A.')
head('2. Check the converse')
p('Multiplication by a complex number of magnitude one preserves both component magnitudes in every frame. So every exchange passes. The two vectors span the same complex line through the origin, called a ray here.')
note('The exact criterion','Exchange succeeds in every unitary frame exactly when the two directions lie on the same complex ray. Other fields of the states may still differ.')
head('3. Follow one state through its returns')
table(['Steps','Second contribution','What comes back?'],[
('0','q','Choose any starting frame.'),
('1','1 − q','A different ray. Some frames reject the mixture.'),
('2','1 − (1 − q) = q','The same ray. The vector has reversed sign.'),
('3','1 − q','The ray from step one returns.'),
('4','q','The entire original state returns.')],[65,149,304],2,10.45,13.1,8)
p('Two steps restore the ray in every frame. A unit vector here cannot equal its own negative. So the ray returns strictly earlier than the whole state.')
note('Which parts come from the datum?','This calculation already uses complex directions and the selected rule. It leaves open which operations on parts a reproducing system must itself be able to perform.',warm,cream)
end('SelectedDistinction.lean   /   every_frame_iff_ray, first_step_fails_some_frame, second_step_passes, second_not_whole')
# 30
begin('29    /    The order of two changes','Can we go around the other way?','Every cell is present. Start at 00 and try to reach 11 by changing one mark at a time. Does a rule that reproduces have to allow both orders?')
rect(L,y,B,171,pale,6)
line(M,y+12,M,y+159)
for k in range(2):
    x=L+B*(.25+k*.5)
    pts=[(x-62,y+32),(x+62,y+32),(x+62,y+113),(x-62,y+113)]
    for (xx,tt),name in zip(pts,['00','10','11','01']):node(xx,tt,name,ink,15)
    for i,j,col in [(0,1,teal),(1,2,ocean),(2,3,teal),(3,0,ocean)]:
        xx,yy=pts[i];u,v=pts[j]
        dx=20*((u>xx)-(u<xx));dy=20*((v>yy)-(v<yy))
        arrow(xx+dx,yy+dy,u-dx,v-dy,col,1.8)
        if k:arrow(u-dx,v-dy,xx+dx,yy+dy,col,1.8)
    cap(x,y+151,['One way around','Either order'][k],11)
y+=184
head('1. Start with the four arrows on the left')
p('Green changes the first mark. Blue changes the second. Every whole has a next step and a predecessor. Following the same rule brings back every whole, forever. A copy of the rule and its applicability condition can travel with every state as on page 15.')
eq('00  →  10  →  11  →  01  →  00',13.2)
head('2. Try blue first')
p('We need the arrow from 00 to 01. The case 01 exists and even occurs in this very history. But the blue arrow points the other way. We can go backwards to find a predecessor without having permission to take that step forwards.')
head('3. Keep the cases and change the arrows')
p('On the right, either mark can flip at any time. Both paths now work. Both diagrams reproduce the same set of states. The arrows specify different rules, each of which repeats without changing.')
note('A correction to the shortcut on page 25','Shared rows and columns describe agreements between whole cases. A route through those agreements tells us which cases exist. Performing the changes in time requires actual arrows. No method of evaluating the next state was assumed here.',warm,cream)
end('Renewal.lean   /   full_square, one_next_only, literal_condition.   •   Each arrow pattern illustrates a possible rule.')
# 31
begin('30    /    The first possible disagreement','How small can an order effect be?','Suppose the two marks together identify the whole state. Each move is always possible, has a unique result and changes just its own mark every time.')
head('1. With two values each, there is no choice')
p('If the first mark is 0, changing it must give 1. The same holds for the second mark. Either order takes 00 to 11. The answer follows from having only one alternative for each mark.')
head('2. Give one mark a third value')
p('Give a pointer three positions and two colours. In blue, a turn cycles through A, B, C. In orange, it cycles through A, C, B. Changing the colour leaves the pointer in place.')
rect(L,y,B,130,pale,5)
for row,seq,title in [(0,[('A',ocean),('B',ocean),('B',warm)],'Turn, then change colour'),
                      (1,[('A',ocean),('A',warm),('C',warm)],'Change colour, then turn')]:
    yy=y+34+row*62
    label(L+16,yy+4,title,'Bold',11.3,ink)
    for j,(v,col) in enumerate(seq):
        x=L+241+108*j
        node(x,yy,v,col,16)
        if j:arrow(x-87,yy,x-21,yy,dim)
y+=143
p('Both operations are reversible. Both orders finish in orange. One ends at B, the other at C. The turn writes only the position, yet it reads the colour. Take “move to any different state” as the whole rule. Both operations are legal moves and preserve that rule exactly, since each rearranges all six states without merging any.')
head('3. Why six states are necessary')
p('If the final positions differ, both differ from the starting position. That makes three positions. For each, the colour change supplies a second state at that same position. This gives six distinct states. If the final colours differ, exchange the roles of the two marks.')
note('What the bound counts','Six is sharp under the assumptions at the top of this page. The four-state cycle on page 30 escapes the bound because one of its moves is unavailable at each state.')
end('Renewal.lean   /   double_three, disagreement_needs_six, six_example.   •   All boards through six cases on page 90.')
# 32
begin('31    /    A test using only arrows','What does independent mean here?','At each case list the possible new first marks for a green move. Do the same for blue and the second mark. An unavailable move gives an empty list.')
head('1. Compare the options before and after the other move')
p('Keep the two marks and separate writes. Now allow several choices or none. Say the options are stable when a blue step leaves the green list unchanged and a green step leaves the blue list unchanged. Each comparison looks at one step only.')
rect(L,y,B,121,pale,6)
for xx,yy,txt in [(85,27,'x'),(220,27,'u'),(85,92,'v'),(220,92,'z')]:
    node(xx,y+yy,txt,ink)
arrow(103,y+27,202,y+27,teal,2);arrow(85,y+45,85,y+74,ocean,2)
arrow(220,y+45,220,y+74,ocean,2);arrow(103,y+92,202,y+92,teal,2)
label(262,y+25,'A path','Bold',11.2,teal)
para(262,y+31,'Given the top and right arrows, can we go the other way to the same z?',281,10.8,14.2)
label(262,y+77,'A choice','Bold',11.2,ocean)
para(262,y+83,'Given the top and left arrows, can both choices still be completed together?',281,10.8,14.2)
y+=134
head('2. Stable options give both answers')
p('On a green-then-blue path the chosen blue result was already available at x. Take it first. The original green result is still available. Both paths now agree on both marks and therefore on the whole. The same reasoning lets us complete any two initial choices.')
head('3. Both answers together give stable options')
p('A new option unlocked by the first move would give a path we could not reverse in order. A lost option would give two initial choices we could not complete together. These are the only two ways for a list to change.')
head('Why test the initial choices too?')
p('Let green only take 00 to 10. Let blue wait anywhere or take 00 to 01. Every mixed path uses a blue wait and can be reordered. But take the two real choices from 00. After blue goes to 01, green is unavailable. These choices cannot be completed together.')
note('When one test is enough','If every move can be undone by a finite path of its own kind, the path test alone suffices. Options cannot increase along a step. Follow the return path and they cannot have decreased either. A return under the combined rule need not use moves of the same kind.',warm,cream)
end('Renewal.lean   /   exchange_of_options, finish_of_options, no_unlock, options_iff, reversible_options_iff')
# 33
begin('32    /    Preserving the rule','What if a change carries the rule exactly?','Let T be all the successful arrows. A change F sends each whole to another whole. Require it to carry every possible continuation exactly.')
head('1. Compare one change with the rule itself')
p('Start at x. Take any ordinary step and apply F to its result. Compare those endpoints with all the steps possible from F(x). Exact preservation says these two collections agree.')
eq('next(F(x))  =  { F(y)  |  x → y }',13.3)
p('This is precisely what it means to exchange F with one ordinary step while keeping the endpoint. If we only know that F takes arrows to arrows, the right side can be smaller. A unique next step everywhere makes that inclusion an equality.')
head('2. Identify the other change by its effect')
p('Suppose F preserves colour. Pick out the ordinary steps that change colour. Since F keeps the colours of both endpoints, it preserves whether an arrow changes colour. We can now restrict both sides of the equality to those arrows.')
eq('colour changes from F(x)  =  F applied to those from x',11.8)
head('3. When does that determine an individual move?')
p('Suppose exactly one colour-changing arrow leaves each state. Call its destination G(x). Applying F to that arrow gives a colour change from F(x). Only one arrow there qualifies, so the two endpoints must agree.')
eq('F(G(x))  =  G(F(x))',14.5)
p('For this last argument, carrying arrows forward suffices. The uniqueness of the qualifying destination does the rest. With several qualifying arrows, exact preservation still transports the entire collection. It may exchange its members.')
note('Where independence enters','Preserving the rule can force an order law if the other move is uniquely identified by a feature that survives the change. Bare reproduction supplies neither a second move nor this identification.')
end('Renewal.lean   /   carry_iff_swap, exact_iff_orders, carry_unique_exact, exact_kind, class_orders, forced_order')
# 34
begin('33    /    What a reading can miss','Can both orders look exactly alike?','Write three marks. Show the first two to an observer and cover the last. We will make both changes actual moves of a single rule.')
head('1. Specify the same five options at every whole')
p('Flip just the covered mark. Or flip exactly one visible mark, choosing either value of the covered mark. That gives five destinations from each of the eight states. Every arrow can be undone. Every state produces and is produced.')
head('2. Pick two particular moves')
table(['Move','Visible effect','Effect on the covered mark'],[
('Green','Flip the first mark.','Leave it alone.'),
('Blue','Flip the second mark.','Flip it if the first mark is 1.')],[83,167,268],1)
p('Each chosen move undoes itself. Each carries the entire five-option rule exactly. A single visible difference stays a single visible difference. Two states differing only in the covered mark still differ only there.')
rect(L,y,B,123,pale,6)
for r,(name,seq) in enumerate([('Green then blue',['000','100','111']),('Blue then green',['000','010','110'])]):
    t=y+33+r*57
    label(L+15,t+4,name,'Bold',11.5,ink)
    for j,v in enumerate(seq):
        x=L+196+128*j
        rect(x-30,t-17,60,34,white,4)
        label(x-15,t+5,v[:2],'MonoB',15,teal)
        label(x+4,t+5,v[2],'MonoB',15,warm)
        if j:arrow(x-91,t,x-37,t,(teal if j+r==1 or j+r==3 else ocean),1.7)
y+=137
head('3. Uncover the last mark')
p('Both orders show 11. The full results are 111 and 110. They differ by exactly one flip of the covered mark. The blue choice was only one of two ways to change the second mark. Green preserves that pair of options and exchanges which member the blue instruction selects.')
note('Two separate lessons','The two visible marks are incomplete. They cannot certify equality of the whole. And carrying all the possible continuations need not preserve a particular choice among them.',warm,cream)
end('Renewal.lean   /   same_five, order_recorded, involution_exact.   •   verify.py checks every state and its five possible continuations.')
# 35
begin('34    /    One history','What if both changes come from within?','Take away the marks, the colours, even the table of parts. Keep only a rule with at most one next whole from each start. There is a second way to force agreement.')
head('1. Start at a single state x')
p('Suppose F and G both carry every successful step to a successful step of the same rule. Add one more fact about this particular x. Its own history reaches F(x) after m steps and G(x) after n steps.')
rect(L,y,B,141,pale,6)
for k,(a0,a1,a2,title) in enumerate([('x','F(x)','F(G(x))','m steps, then n'),('x','G(x)','G(F(x))','n steps, then m')]):
    t=y+40+k*61
    label(L+15,t+4,title,'Bold',11.25,ink)
    for j,(txt,x) in enumerate(zip([a0,a1,a2],[L+173,L+300,L+443])):
        rect(x-37,t-16,74,32,teal if j==2 else white,4)
        label(x,t+4,txt,'MonoB',11.9,white if j==2 else ink,'center')
        if j:arrow(x-(84 if j==1 else 99),t,x-42,t,dim,1.5)
y+=154
head('2. Carry each path across the other change')
p('The n-step path from x to G(x) becomes an n-step path from F(x) to F(G(x)). The m-step path to F(x) similarly gives a path from G(x) to G(F(x)). Both concatenations are real histories of the same rule.')
eq('m + n  =  n + m',14)
head('3. Use uniqueness at every step')
p('Starting at x, two paths of equal length must agree at every step. So F(G(x)) equals G(F(x)). We used no clock shared by all starting states, no period, no reversibility and no algorithm for finding the paths.')
p('This gives equality of the two results. A rule with only one next state cannot offer two different immediate destinations. The changes here can stand for stretches of a history. Both must also preserve the individual arrows.')
note('Why the assumption matters','A change may take every valid history to a valid history and still send x outside its own history. Two such changes can disagree in order. Page 37 exhibits this in the current four-step construction.',warm,cream)
end('Renewal.lean   /   count_walk, steps_unique, steps_join, steps_carry, commute_on_history')
# 36
begin('35    /    Two native calculations','Why does the order of two writes matter?','Try the arithmetic instructions already available in the Logicality construction. Start with a working state and two registers, both set to zero.')
head('1. Write separate constants')
p('Write 1 into the first register. Write 1 into the second. Either instruction can go first. Each writes a value fixed in advance. The two orders give exactly the same complete state.')
pairseq(['00','10','11'],['00','01','11'],'First register, then second','Second register, then first')
head('2. Change just what the second write reads')
p('Keep the instruction to put 1 in the first register. Now fill the second by copying the first. Both instructions still write to different places.')
pairseq(['00','10','11'],['00','00','10'],'Write 1, then copy','Copy, then write 1')
p('Copying first reads 0. Copying last reads 1. Every displayed pair lives inside an admitted state. The second register itself witnesses the order difference.')
head('3. Which rule was preserved?')
p('For every native program, calculating before an ordinary return or after it gives the same state. The program also preserves admission in both directions. Lean verifies that the ordinary options from the calculated state are exactly the calculated ordinary options.')
note('A calculation and a return','Each program can exchange places with the reproductive successor. This leaves open whether two programs can exchange places with one another. The construction supplies these calculations separately from its unique successor.',warm,cream)
end('SelectedDistinction.lean   /   native_preserves_options, constants_commute, read_depends.   •   NativeExecution.lean, lines 69–213')
# 37
begin('36    /    A geometric order effect','Two orders, exactly two returns apart','Swap the axes. Reverse the second axis. Each transformation carries every successful event to another event of the same construction. Do the two operations commute?')
head('1. Follow the direction of an arbitrary admitted state')
table(['Order','Start','After one change','After both'],[
('Swap, then reverse','(u, v)','(v, u)','(v, −u)'),
('Reverse, then swap','(u, v)','(u, −v)','(−v, u)')],[165,80,146,127],0)
p('Start at (1, 0) and the results are (0, −1) and (0, 1). In general the two answers are negatives of one another. A unit vector never equals its negative here. But both lie on the same complex ray, so the exchange test on page 29 cannot tell them apart.')
head('2. Check the entire state')
p('Write each operation as a matrix. The two products differ by reversal of both axes. On an admitted state this keeps the kernel and phase, negates the vector and transports every stored section by the same reversal. These are exactly the four fields of the second actual return.')
eq('reverse then swap  =  two returns after swap then reverse',11.7)
p('Each of the two changes alone flips the stored phase. Ordinary reproduction keeps that phase fixed. Neither individual change can be reached by waiting through the original history. This explains why page 35 allows the disagreement.')
head('3. Can we test other pairs on just one state?')
p('Yes, for the unitary transformations in this construction. The unit direction and the phase determine a second, perpendicular direction. Together they form a basis. Equality of the two complete outputs on one admitted input means both matrix products act alike on that entire basis. The products are then equal and the orders agree everywhere.')
note('The boundary of the result','These are symmetries of a specified complex geometry. Swapping the axes changes which axis gets reversed. The example shows how two symmetries of one rule can disagree. The bare datum has yet to supply the changes or the geometry.')
end('SelectedDistinction.lean   /   order_is_two, negative_is_two, actual_changes, axes_transport, order_at_one_iff')
# 38
begin('37    /    The same rule','Can a fixed rule give us new options?','Imagine a rule you can apply forever. Must each step leave you with all the ways of changing relationships you had before?')
head('1. Let the table tell us which place is which')
p('Only one place has a yes to itself. Call it P and call the other place D. Allow a return link from D to P only when P already links to D. The two digits record P to D first, then D to P. Filled dots are yeses.')
matrixrow([['10','00'],['11','00'],['11','10']],['00    /    no link','10    /    one way','11    /    both ways'],names='PD',size=25,high=[[(0,1)],[(0,1),(1,0)],[(1,0)]])
head('2. Try one possible rule')
p('Change exactly one of the two links. Stay inside the three pictures. The cells you can change are marked in orange. Try adding the return link to the first picture. You would get 01, which breaks the condition.')
eq('00    ↔    10    ↔    11',16)
p('At 00 you can add just one link. At 10 you can undo it or add the other. At 11 only the return link can be removed. Every move can be reversed. Every result can go on.')
note('Watch what happens at 10','The condition that excluded 01 now permits a second move. What changed was the answer to “Is the first link present?” The question and its role in the rule stayed fixed.')
tiny('This tests a proposed necessity by giving a counterexample. The same instruction and condition can accompany each table as on page 15. This tests structural reproduction. Internal justification of the rule remains open.')
end('Renewal.lean   /   LinkMove, cells, gain_and_loss.   •   The three cases are distinguishable even after removing their names.')
# 39
begin('38    /    Comparing options','What exactly would have to survive?','Look again at the step from 00 to 10. Three ways of asking about the options give three different comparisons.')
table(['Question','At 00','At 10'],[
('Which tables can I reach in one step?','10','00 or 11'),
('Which links can I flip?','First','First or second'),
('Which instruction applies?','Flip one link and stay inside the set.','Flip one link and stay inside the set.')],[232,143,143],2,11.1,15)
head('1. Insist on literally the same destinations')
p('Give every whole state a past and a future. Whenever x can produce y, require x and y to have identical lists of possible next states.')
eq('x → y     implies     Next(x) = Next(y)',13)
p('Pick any y. It has a predecessor x. Since y occurs on the list at x, it occurs on the identical list at y. Thus y can go to itself. Now x can go to itself too, so y can go back to x. A second step from y was already possible from x.')
p('These are precisely the three properties of an equivalence relation. Conversely, inside any equivalence class each state has the whole class as its list. Requiring identical destinations therefore forces complete blocks, including every loop.')
head('2. Even a unique next state leaves a choice of meaning')
eq('00    →    10    →    11    →    00',14)
p('Use this cycle as the events, allowing the last step to change both bits. There is exactly one next state and one past state. Ask separately which one-link edits give an admissible table. The counts are still one, two and one.')
note('The distinction','A possible edit of the present table need never occur as the next event. To identify the two, we would have to explain why every admissible edit gets that role.',warm,cream)
end('Renewal.lean   /   fixed_rows_iff, moving_context.   •   The cycle and the reversible path are separate examples.')
# 40
begin('39    /    Repeating the same edit','What if we keep the same cells editable?','Two yes/no tables tell us exactly which cells changed. Ignore the direction of each change. Call that set of cells the flip.')
head('1. Repeating just the last flip gives a reverse move')
matrixrow([['10','00'],['11','00'],['10','00']],['Start','Flip P to D','Flip P to D again'],names='PD',size=22,high=[[(0,1)]]*3,arrows=True)
p('Flipping a bit twice restores it. If the table identifies the whole state and the flip just performed stays legal, the second use gives a genuine return. A hidden clock could defeat that inference about the whole.')
head('2. Require every available flip to remain available')
p('Along a move from x to y, all the old flips can still be used at y. By step 1 the reverse move is legal. Apply the same requirement along that reverse move. Every flip available at y was already available at x.')
eq('No loss of flips   +   undo   ⇒   identical sets of flips',11.7)
head('3. Now two initially available flips can trade places')
p('After either flip, the other is still legal. At each cell, flipping it zero or two times leaves it fixed. Flipping it once changes it. The two orders therefore give the same table, even where the flips overlap.')
note('Where did the extra force enter?','The path on page 38 already lets us undo every move. From 10, adding the return link takes us to 11 and disables the other flip. Keeping every option is a stronger promise than keeping the rule.')
tiny('For individual cells this gives a useful picture. If m different single cells are initially editable and stay so, flipping any subset produces at least 2 to the power m distinct tables.')
end('Renewal.lean   /   repeat_reverses, no_loss_exact, edits_meet, bit_laws.   •   Page 89 gives the finite checks.')
# 41
begin('40    /    Moving both ends','Can a possible move travel with the rule?','Start with the arrows of production alone. If x can go to u, advance both x and u. Must the moved pair still be an arrow?')
rect(L,y,B,121,pale,6)
for a,b,lab in [(109,29,'x'),(233,29,'u'),(109,92,'y'),(233,92,'v')]:node(a,y+b,lab)
for x0 in (109,233):arrow(x0,y+46,x0,y+75,ink)
arrow(127,y+29,215,y+29,amber)
arrow(127,y+92,215,y+92,amber)
para(286,y+17,'Choose the two vertical steps independently. Require the two orange questions to have the same answer for every choice.',258,11.4,15.5)
label(286,y+96,'x → u    exactly when    y → v','MonoB',11.1,warm)
y+=135
head('1. Read off exactly what this would require')
p('Suppose x can go to y and u. If u can go to v, the diagram says y can too. Interchanging y and u gives the converse. So two results of one start must have identical future rows. Reading the argument backwards, two starts with a common result must have identical past columns.')
p('Conversely, suppose x can go to u. Then y and u share a start, so their rows agree. Since u goes to v, y can too. Now suppose y goes to v. Then y and u share a result, so their columns agree. Since x goes to y, it can go to u as well.')
head('2. What survives after we group identical rows?')
p('Give every state a predecessor and successor. Equal rows share a result and hence have equal columns. Equal columns share a start and hence have equal rows. Each group goes to one whole group, and each group comes from just one group. The groups move by a permutation. Their sizes can differ.')
eq('A and B each go to C.    C goes to either A or B.',11.8)
tiny('The two groups here are {A, B} and {C}. One group has two choices of member, the other just one. The groups exchange places at every step.')
note('A limit in the incidence table','Suppose the contact table has a yes and satisfies the first return on page 81. Treat every contact as permission to advance. Given contacts ik, jk and il, use symmetry to advance j to k and l to i. Since ki is a yes, the test would force jl. This would complete every such rectangle. The first return requires at least one to stay incomplete.',warm,cream)
end('Renewal.lean   /   along_iff_readings, shared_iff_rows, classes_advance, along_rectangle, contact_not_along')
# 42
begin('41    /    Changes defined by the rule','Which options travel automatically?','Suppose every state has a predecessor and a successor. A change can be specified by asking a question about a pair of states, using only the pattern of arrows.')
head('1. Erase the names')
p('For example, ask whether the second state is reachable from the first in two steps. Changing every name consistently while keeping all arrows and missing arrows cannot affect the answer. Call any comparison with that property invariant under renaming.')
head('2. Let the rule do the renaming')
p('If every state has exactly one next state and exactly one predecessor, moving everything one step is itself a renaming. It takes each arrow to an arrow and reflects arrows back. Every invariant comparison therefore survives moving both ends. Every new alternative has exactly one old source.')
eq('M(x,u)    ⇔    M(next x, next u)',14)
p('For the converse include the question “Are these the same state?” Two independently chosen steps from the same state must agree. Distinct starts must stay distinct. This forces uniqueness in both directions. This converse needs the promise for every invariant comparison.')
head('3. What if two results can merge?')
p('Consider a fixed collection of transformations g carrying every arrow to an arrow. With a unique successor, doing g first and then stepping gives the same result as stepping and doing g. The new alternatives are exactly the successors of the old alternatives. Different old ones can coalesce.')
table(['On the natural numbers','Leave alone','Decrease by one, stopping at 0'],[
('Before the step, at 1','1','0'),('After the step, at 0','0','0')],[182,109,227],1)
tiny('The step itself decreases by one, fixing 0. Both transformations preserve all arrows. Both still apply at 0, where their results agree. This example has a predecessor everywhere. A finite system with a unique next state and a past everywhere would be a permutation.')
end('Renewal.lean   /   all_invariant_iff, unique_edit_origin, alternatives_image, alternatives_iff_single, merger')
# 43
begin('42    /    The constructed return','Does the quarter turn keep every option?','Use a single admitted state in the existing construction. Follow two actual steps. Keep the same coordinate system throughout.')
head('1. Can I change the second coordinate alone?')
p('A direction (u, v) has squared length one. With u fixed, the squared magnitude of v is fixed. If v is zero, there is no other choice. Otherwise replacing v by its negative always works.')
table(['Direction','Squared magnitude of v','Can v change?','Example of another v'],[
('(1, 0)','0','No','None'),('(0, −1)','1','Yes','1'),('(−1, 0)','0','No','None')],[104,154,103,157],1,11.4,15.5)
p('The rule that produces each whole state is unchanged. Yet the option appears and disappears. The question picks out a fixed axis. A turn can exchange the roles of the axes.')
head('2. Can I still borrow from the same partner?')
p('Allow a borrowed value to agree with the one already there. On page 28 we found that a partner works exactly when the two second coordinates have equal squared magnitudes. Advance both states. Each magnitude squared, q, becomes 1 − q.')
eq('q(A) = q(B)    ⇔    1 − q(A) = 1 − q(B)',12.9)
p('So each eligible partner travels to an eligible partner. Every partner after a step comes from exactly one partner before. The partner can still qualify even when borrowing makes no visible change.')
note('Why the result extends beyond this example','Four returns restore every admitted state. For any comparison preserved forwards, apply three more steps to recover the reverse implication. The successor also renames the event graph, so page 42 applies. Neither fact supplies a preferred coordinate.')
tiny('This page uses the constructed system and its admission test. The weak condition of reproducing a rule has yet to explain those features.')
end('SelectedDistinction.lean   /   successor_renames, forward_reflects, changing_options, partner_equiv, partner_unique')
# 44
begin('43    /    Returning to the table','What can the table itself see?','Put away the geometry. We will now use an explicit notion of availability from the incidence project. No rule for evaluating two tables has been chosen.')
head('1. Read the project’s definition one row at a time')
p('Write a row by listing its yes columns. Standing at a row, you see its complete reading and every reading disjoint from it. A row that overlaps yours without agreeing is invisible from there. Collect the readings as a set, so copies count once.')
matrixrow([['110','011','001']],['From A, rows A and C are visible'],names='ABC',size=23,high=[[(0,0),(0,1),(2,2)]])
p('Row A says AB, row B says BC and row C says C. From A you see AB and C. Row B shares B with you but gives a different answer at A. Repeat this test from every row and do the same from every column.')
head('2. Keep all these views fixed')
p('Call two tables equivalent here when the visible sets agree at every named position on both sides. This is SameViews. A possible replacement is any table in this family, including the starting table itself.')
eq('Same views   ⇔   identical family of replacements',12.4)
p('One direction uses transitivity. For the other, the second table is a replacement of itself. If the two families agree, it is also a replacement of the first. In particular, a cell that takes both values somewhere in this family can be changed from either start, perhaps together with other cells.')
note('A route to this extra condition','Suppose each step keeps every previously visible reading, in every direction. If a finite sequence of such steps leads back, any new reading would also have to be present at the start. Hence the views agree. Reproduction by itself gives neither promise.',warm,cream)
end('RHViews.lean   /   VisibleRows, SameViews.   •   Renewal.lean   /   same_views_family, views_of_return')
# 45
begin('44    /    A shared yes','How much of the table can move?','Take any two tables with the same views. Suppose one yes stays at the same address. Follow its consequences.')
head('1. That yes fixes a whole row and a whole column')
p('The new row sees itself. The old row in that position must therefore see the new reading. The two readings have a yes in common, ruling out disjointness. They must be equal. Repeat the argument looking down the column.')
head('2. Follow the chain of yeses')
matrixrow([['1100','0110','0000','0001'],['1100','0110','0000','0001'],['1100','0110','0000','0001']],['One shared yes','Its row and column','Then the next row'],names='ABCD',size=19,high=[[(0,1)],[(0,0),(0,1),(1,1)],[(0,0),(0,1),(1,1),(1,2)]])
p('Every old yes reached by moving between yeses in one row or column must survive. One lost yes therefore rules out keeping any old yes in its connected piece. A separate piece needs its own argument. This works along any finite chain, even in an infinite table.')
head('3. Count the cost of losing a yes')
p('Suppose the old yes at (i, j) is lost. Its old column still appears somewhere, because every column sees itself. So row i gains a yes elsewhere. It has to be a gain, since a retained yes would fix the row. The same argument gives a gain in column j, say at (k, j).')
p('Reverse the comparison at that gain. Row k must also lose a yes. This gives four different changes in all. The last loss need not complete a rectangle. On three names, moving each diagonal yes one place right, wrapping around, changes six cells in a cycle.')
note('Four is attainable','On two names, replace the diagonal by the opposite diagonal. Both tables show both singleton readings from every direction. All four cells switch. This is a bound within SameViews, with no first or second return assumed.')
end('Renewal.lean   /   shared_yes_row, shared_yes_column, component_survives, gain_same_row, four_changes')
# 46
begin('45    /    A three by three experiment','Try to repeat one change','Each row and column has just one yes. Read the table down the rows by naming the yes column each time. Every direction sees all three singleton readings.')
matrixrow([['100','010','001'],['001','010','100'],['010','100','001']],['Q    /    ABC','S    /    CBA','R    /    BAC'],names='ABC',size=22,high=[[(0,0),(0,2),(2,0),(2,2)],[(0,0),(0,2),(2,0),(2,2)],[]])
head('1. What took Q to S?')
p('You could flip the four orange cells. You could exchange columns A and C. You could exchange rows A and C. Starting from Q these three instructions have exactly the same visible effect.')
head('2. Now apply each instruction to R')
matrixrow([['111','100','100'],['010','001','100'],['001','100','010']],['Same four flips','Exchange columns','Exchange rows'],names='ABC',size=22,high=[[(0,0),(0,2),(2,0),(2,2)],[],[]])
p('The first attempt leaves three yeses in row A. It fails because every row in this family must be a singleton. The other two give BCA and CAB. Both work, and they disagree even on the first row.')
note('What is preserved?','All six permutations are available as targets from every start. Even so, each of the six starts has a different set of usable flips. Choose a row on which two starts differ. Moving its yes to the third column from one start produces three yeses if replayed from the other.')
tiny('These tables isolate SameViews. They fail the positive first return on page 81. The question now is whether we can compare ways of changing the table using the readings themselves.')
end('Renewal.lean   /   views_single, third_column_blocks.   •   verify.py   /   view_changes.   •   See page 84 for the blank.')
# 47
begin('46    /    Identifying a change','Can a change be read from its effects?','Suppose we record every before and after row in the change from Q to S. Then erase the names of the rows that supplied each pair.')
head('1. Take the record from the last example')
table(['Reading before','Reading after','Where the pair appeared in Q to S'],[
('A','C','Row A'),('B','B','Row B'),('C','A','Row C')],[127,123,268],1,11.3,15.1)
p('Keep the first two columns. A row whose yes was at A now has its yes at C. A row whose yes was at B stays put. Include both kinds of pair.')
head('2. Look at R with that record in hand')
table(['Position in R','Reading now','Recorded answer','New row'],[
('A','B','B goes to B','B'),('B','A','A goes to C','C'),('C','C','C goes to A','A')],[116,113,177,112],1,11.3,15.1)
p('We get BCA. That is the column exchange on page 46. Recording before and after columns instead gives the row exchange. Both kinds of record make sense. We will carry the row record for the rest of this argument.')
head('3. Could two copies of one reading have different fates?')
p('Suppose two rows agree in Q. Every column of S occurs as a column in Q because the views agree. In each such column those two positions give the same answer. Hence the two rows still agree in S. The reverse direction holds too.')
note('The available ways, in one precise sense','Every reading occurs on both sides. A change therefore permutes the distinct row readings, even with repeated rows. Page 49 shows that every recorded change can be made again from any start in the family.')
end('Renewal.lean   /   find_reading, reading_transfer, ChangePairs, same_change_iff.   •   The record ignores multiplicity.')
# 48
begin('47    /    Deriving the formula','How little agreement suffices?','Let Q to S be the original change. We want to recognize a proposed replay R to H. All four tables must already belong to one family of views.')
head('1. Test a proposed replay using witnesses')
p('For each nonempty output row i of H, find one old position j. Ask for these three facts together, using that same j. A different position may be used for a different row.')
table(['Check','What must be present'],[
('Available readings','Everything visible from row i in R is visible from row j in Q.'),
('Before the change','Rows i of R and j of Q have at least one yes in common.'),
('After the change','Rows i of H and j of S have at least one yes in common.')],[153,365],1,11.15,15.1)
p('The two shared yeses may be in different columns. No equality of input or output rows appears in the test. We have specified what evidence counts as repeating a change, without giving a procedure for producing H.')
head('2. The first two facts force an exact input match')
p('Row i of R sees its own reading. So row j of Q sees that reading too. They overlap, leaving equality as the only possibility. Every copy of that input in Q gives the same output in S by page 47.')
head('3. Write down the only candidate for the full row record')
eq('T(i,t)  ⇔  some j has R[i] = Q[j] and S(j,t) is yes',11.85)
p('Every R row occurs in Q. This formula assigns the corresponding S row to T. It is precisely ReadThrough Q R S. It came from comparing pairs of observations. We still owe two proofs. Does T keep the views? Can the third fact force H to equal T?')
note('What was assumed','We chose the family of available replacements and the three checks above. The result will establish their exact strength. Their necessity for bare reproduction remains a separate question.',warm,cream)
end('Renewal.lean   /   WitnessChange, visible_hit, forced_formula.   •   RHViews.lean   /   ReadThrough')
# 49
begin('48    /    Existence and uniqueness','Why does that candidate work?','We can check the full candidate T from both directions, without assuming symmetry, a finite table or a preferred name for a repeated row.')
head('1. Check the views from each row')
p('Match R row i to Q row j. Then T row i is S row j. Every row of S occurs somewhere in T because each Q reading occurs in R. At corresponding rows, the visible sets are therefore equal. Write V for the set visible from a row.')
eq('V(T,i) = V(S,j) = V(Q,j) = V(R,i) = V(Q,i)',12.6)
p('The middle equality between Q at j and R at i uses their matched rows and their common supply of readings. The other changes of table at a fixed position use the given views.')
head('2. Check the columns by looking at the intersection')
p('Match column t of S to column u of Q. At our matched rows, the candidate has')
eq('T(i,t) = S(j,t) = Q(j,u) = R(i,u).',13)
p('Thus T column t is R column u. The same argument as for rows, with R and S exchanged, preserves the column views. So T belongs to the family.')
head('3. One shared output yes now settles the whole row')
p('For each nonempty H row the last check on page 48 gives a yes shared with T in the same position. Page 45 fixes the entire row. An empty H row must stay empty in T because every T column occurs in H. Conversely T passes all three checks, since matching input rows see the same sets and blank rows stay blank.')
note('The exact conclusion','Passing the three checks, preserving the before and after row pairs, and agreeing cell by cell with ReadThrough are equivalent. For each S there is exactly one replay H. Swap Q and R to go back. The same pairs recover S, so no two changes merge and no new one appears.')
tiny('The upstream views_product theorem uses symmetry. This direct proof of closure uses the two families of views alone. It supplies no event that must enact the result.')
end('Renewal.lean   /   through_closed, through_back, witness_iff_change, witness_iff_formula.   •   RHViewsProduct.lean')
# 50
begin('49    /    Testing the assumptions','Can we leave out one of the three checks?','Try the simplest replay. Start at Q, leave Q unchanged, then try to repeat that instruction from Q itself. The correct result is Q. Can a different H slip through?')
head('1. Omit one of the two shared yeses')
p('Use the two by two diagonal for Q and the other diagonal for H. Every direction sees both singleton readings. Without the before check, pick the opposite row to match each output. Without the after check, pick the same row to match each input. Both mistakes let H pass.')
head('2. Omit the requirement on available readings')
matrixrow([['1100','1010','0101','0011'],['0011','0101','1010','1100']],['Q    /    also the intended result','H    /    the false replay'],names='ABCD',size=21,high=[[(0,0),(1,0),(1,2)],[(0,2)]])
p('Each row sees itself and its disjoint partner. H exchanges these partners on both sides, preserving all views. For row A, choose old row B. It says AC, sharing A with the input AB and C with the proposed output CD. Yet it cannot see AB. The first check would catch this.')
p('For the other rows choose A, A and B respectively. Both overlaps work each time. This is the smallest square size for this particular failed replay test, as checked on page 89.')
note('What the datum still owes us','A fixed rule can create and remove local opportunities. A fixed family of views supports a reversible correspondence between ways of changing readings. To make it compulsory, we still need a reason why reproduction must preserve these views and recognize changes by this evidence.')
tiny('Even a unique replay for each separate change leaves a further question. Page 84 asks for a single response that works across every possible replacement. That is a stronger demand.')
end('verify.py   /   witness_tests.   •   The search for the smallest case fixes the first three tables equal.')
# 51
begin('50    /    The ability to change','Must the readings themselves survive?','Take away the assumption that two tables have the same views. Keep the ability to make changes. How much of the table can we recover from that ability?')
head('1. Start with one cell')
matrixrow([['1'],['0'],['1']],['Yes','No','Yes again'],names='A',size=26,arrows=True,high=[[(0,0)]]*3)
p('The instruction is always “flip this cell”. Every step has an undo. The sole available reading switches between yes and no. So preserving even the exact set of cells that can be flipped is insufficient.')
head('2. Keep the entire list of before and after readings')
matrixrow([['011','101','110'],['101','011','110']],['Q    /    BC, AC, AB','R    /    AC, BC, AB'],names='ABC',size=22,arrows=True,high=[[(0,1),(0,2)],[(0,0),(0,2)]])
p('Letters list the yes columns of each row. Go back and forth between the tables. Both moves exchange BC and AC and leave AB fixed. Even the column records agree, since both tables are symmetric. The same instruction and the same three readings can be used forever.')
p('Yet from A each table shows just its own first row. All the others overlap it without agreeing. At A the only visible reading changes from BC to AC.')
note('What was lost?','The record of every before and after pair forgot where a reading was available. A complete list of changes across the table can hide a change of view at one place.')
end('Renewal.lean   /   reversible_cell.   •   verify.py   /   reading_examples.   •   Page 44 defines visibility.')
# 52
begin('51    /    One answer at a time','What can change from where I stand?','Keep the direction this time. From A, can a visible row switch its answer at B from yes to no? We do not need the name of the row that can do it.')
matrixrow([['100','010','001'],['011','100','100']],['Q    /    A, B, C','R    /    BC, A, A'],names='ABC',size=26,high=[[(1,1)],[(0,1),(0,2)]] )
head('1. Try both ways round')
p('Let Q go to R and R go to Q. From every position all rows are visible. Each pair of readings is equal or disjoint. The same holds for the columns.')
table(['Start','Which row can lose B?','Which row can gain B?'],[
('Q','B loses its only yes.','A gains B and C together.'),
('R','A loses B and C together.','B gains its only yes.')],[77,214,227],1,11.05,14.8)
p('Try A or C in place of B. At each address someone can lose a yes and someone can gain one. Both tables are symmetric, so all the column tests agree as well. Still, BC is available only at R.')
head('2. Keep one other answer in sight')
eq('Can B flip from yes while C currently says yes?',12.2)
p('At Q no row even has those two yeses. At R the top row has both and can lose B. This single extra observation exposes what the first test missed.')
note('The second answer is read before the move','C is free to change with B. We never ask that one can change while the other stays put. The counterexample therefore needs no independent editing of the cells.',warm,cream)
end('verify.py   /   reading_examples, flip_checks.   •   Three names are minimal for this reversible one-answer example.')
# 53
begin('52    /    The test','Two answers are enough','Here is the exact extra meaning of “same ability” that we will test. It uses the project’s notion of visibility and leaves the choice of moves open.')
head('1. Ask one question at a time')
rect(L,y,B,120,pale,5)
matrix(123,y+17,['011','100','100'],'ABC',23,hi=[(0,1),(0,2)])
para(204,y+15,'From direction k, is some visible row able to flip its answer at j, with specified current answers at j and d?',336,11.9,16.5)
para(204,y+76,'Here k is A, j is B and d is C. Ask for yes at both orange cells before the change.',336,10.95,14.7,'Body',teal)
y+=133
p('Try all directions, both starting answers at each position, and every j and d. They may coincide. Repeat with rows and columns exchanged. Each yes needs a single row and a single allowed move witnessing that question. Different questions may use different witnesses.')
head('2. Compare the answers before and after an actual step')
p('Let Q be the starting table and R one possible output. The possible outputs at R can be entirely different. Require that every question above get the same answer at Q and R. Only actual flips give positive evidence. We never require a whole row to be copied.')
note('The result','If these answers agree, Q and R have exactly the same complete readings available in every direction. This is SameViews. The proof covers arbitrary sets of possible moves, even on infinite tables. It never requires a reverse step.')
head('3. Locate the assumptions')
p('We kept the question addresses fixed and used “equal or disjoint” for visibility. We also use ordinary yes/no reasoning about existence. We assume no procedure for selecting a next table, matching rows or evaluating a pair of tables.')
tiny('An actual step matters. If both tables only allow staying put, all tests are negative at both. Without a step connecting the two, their readings could be unrelated.')
end('Renewal.lean   /   FlipTest, SameTests, BothTests, tests_force_views.   •   CasesOnProps makes the case splits explicit.')
# 54
begin('53    /    The first half of the proof','How can two answers fix a whole row?','There is one fact about visibility to keep in mind. From a row that says yes at B, any visible row that also says yes at B has to agree with it everywhere.')
head('1. Suppose a yes stays put')
p('Call that cell (A, B). Imagine that some other answer in row A flips. At Q, from A, we can witness that flip with B currently yes. The same test must work at R. But the witness at R shares B with the new row A, so it must equal that row. It cannot still have the old answer at the flipped cell.')
eq('One retained yes fixes its row and its column.',12.2)
p('This time we have deduced the fact from the tests. We have yet to establish SameViews. Now suppose the yes at B disappears from row A.')
head('2. Find one row at R that can still lose B')
p('At Q, row A itself could lose B. Ask the test with both positions set to B. At R there must be some visible row Y that can also lose B. Pick this one Y and hold it fixed.')
table(['Question from A','At R','When asked back at Q'],[
('Can B be lost?','Y can lose B.','Row A says yes at B.'),
('Can B be lost with D as in Y?','Use that same Y.','Any witness has B, so agrees with A.'),
('Try each other D.','Keep using Y.','A agrees with Y at every D.')],[175,122,221],1,10.5,14)
p('Each test at Q may have a different witness. Every one is visible from A and shares B with A. They all give exactly A’s reading. So the single row Y carries the entire old reading.')
p('For example, if Y says no at D, the question is “Can a row lose B while currently saying no at D?” Its witness back at Q must agree with A. So A says no at D as well.')
note('Why this works for infinitely many questions','We chose Y once using the first test. For any individual D, its answer is then forced. We never chose a different candidate copy for each longer list of questions.')
end('Renewal.lean   /   axis_hit, fixed_at_yes, old_yes_found.   •   This proof starts with the tests alone.')
# 55
begin('54    /    The other half','Where could a new reading come from?','Finding a copy of each old row in the new table proves only half of what we need. There could still be extra rows. We cannot assume the move can be undone.')
head('1. Focus on a new yes')
p('Suppose (A, B) has changed from no to yes. Can the new row A be entirely new? Think of that same cell first as part of column B.')
rect(L,y,B,133,pale,5)
matrix(131,y+17,['?0?','???','???'],'ABC',22,hi=[(0,1)])
matrix(288,y+17,['?10','???','???'],'ABC',22,hi=[(0,1),(0,2)])
arrow(192,y+55,224,y+55)
cap(128,y+116,'Q    /    B gains A')
cap(284,y+116,'R    /    C can gain A')
para(364,y+19,'Only the orange cells matter. Here C stands for a column witnessing another possible gain at A. Its name may vary.',179,10.65,14.6)
y+=145
p('At Q, from column B, we could gain a yes at address A. Repeat that test at R. The witnessing column might be C, yet the address it changes must still be A. So the new row A is able to change somewhere.')
head('2. Use this opportunity to ask about B')
p('At R ask from A whether that change at C is possible with B currently yes. Row A witnesses it. Comparing the answers back at Q gives a visible old row Y with a yes at B.')
head('3. Recover the new row in the old table')
p('Every old yes in column B was lost. Any surviving yes would fix the column, contradicting the gain at A. So Y lost B. For any other question D, repeat that loss with Y’s answer at D. At R every witness visible from A shares B with A and hence agrees with A.')
note('Why both sides matter','Y agrees with the new row A everywhere. The column test located a change in that particular row. The row tests then recovered its reading. No move from R back to Q was needed.')
end('Renewal.lean   /   loss_at_yes, pin_overlap, new_yes_found.   •   A question mark in the diagram leaves a cell unspecified.')
# 56
begin('55    /    Completing the proof','Will the reading be visible from here?','We now have the same nonempty rows and columns somewhere in each table. Page 51 showed why “somewhere” is not enough.')
head('1. Account for every blank')
p('Suppose a blank row gains a yes. The column of that yes is nonempty. By the preceding argument for columns, it occurs in the old table too. That would put a yes in the supposedly blank row. The reverse argument excludes losing the last yes. Blank rows stay at the same positions. So do blank columns.')
head('2. Which named rows can see each other?')
p('Two rows share a yes exactly when some column has yes at both names. They differ exactly when some column separates them. We have just recovered the same collection of columns. Therefore equality and disjointness of named rows are unchanged. The same holds for columns.')
head('3. Carry one visible reading across')
p('Let row X be visible from K at Q. We know a copy of its reading exists at R. Compare that reading to the new row K.')
table(['If the two readings…','Why the old reading is visible at R'],[
('are disjoint','The copy is visible from K by disjointness.'),
('share a yes at B that X lost','Replay the loss from K with any other answer. All witnesses at R agree with row K because of B.'),
('share a yes at B that X kept','Column B stayed fixed. K and X therefore shared B at Q. They agreed there, and the retained yes fixes both rows.')],[187,331],1,10.65,14.4)
p('For the reverse direction, visibility between named rows is symmetric and unchanged. If new X is visible from K and overlaps old K, apply the same overlap argument to old K viewed from X. The two readings agree. Disjoint copies are already visible.')
note('What we recovered','Every row reading is available from exactly the same directions. Exchanging rows and columns proves the other half of SameViews. No row lookup rule was assumed.')
end('Renewal.lean   /   cover_blank, cover_both, axis_from_columns, pin_back, views_from_pins, tests_force_views')
# 57
begin('56    /    Repeating one move','Can the change go on forever?','Until now any number of changes could be possible at a table. For the next experiment let the only move on offer be the one we are watching.')
head('1. Start with two given tables Q and R')
p('Ask every question on page 53 of the single move from Q to R. Can we find one table S so that the move from R to S gives exactly those answers again? The preceding proof says this requires Q and R to have the same views.')
head('2. Try the converse')
p('Suppose the views agree. From the observed move, write down the pairs of old and new rows. Page 47 showed that all copies of an old reading have the same fate. Assign each row of R the fate of its matching row in Q. Call the resulting table T.')
eq('T = ReadThrough Q R R',15)
p('This is a construction to prove that a continuation exists. Page 49 proved that it keeps the views. That page also computed the columns of the result. Since both roles in the formula here are played by R, exactly the same construction repeats the column change too.')
head('3. Check the two-answer questions')
p('A witness is a visible input row and a change of one answer in it. The input is still visible, and its new copy undergoes exactly the same change. Every question therefore keeps its answer in both directions. The column argument works at the same time, on the same table.')
note('An exact characterization','A first move can be repeated once with identical test answers exactly when Q and R have the same views. Whenever such a continuation exists, at least one choice can continue indefinitely. Repeat the construction on the last two tables.')
tiny('With many possible moves, offering every replacement in the family also keeps all the tests. Individual questions may then be witnessed by different moves. The next page concerns a single observed move at a time.')
end('Renewal.lean   /   possible_tests_iff, repeat_iff_views, repeat_forever, family_tests, record_gives_tests')
# 58
begin('57    /    A prediction','Which next table survives?','Now ask for a third move with the very same test answers. Simply requiring the next change to be repeatable places a new restriction on today’s table.')
rect(L,y,B,108,pale,5)
chain([115,242,369,496],y+35,'QRSH',teal)
line(115,y+59,242,y+59,ocean,2)
line(242,y+59,369,y+59,ocean,2)
line(242,y+64,496,y+64,warm,1.6)
cap(242,y+78,'First comparison gives Q and R the same views.',10.1,ocean)
cap(366,y+96,'Second comparison gives R and S the same views.',10.1,warm)
y+=121
head('1. Suppose all three moves give the same answers')
p('Comparing the first two moves gives SameViews for Q and R. Comparing the last two gives it for R and S. We have now earned the right to use the common family for all three tables. We never had to specify H.')
head('2. Choose any nonempty row of R')
p('Pick one yes in it, say B. From this row’s direction every visible witness with B must have exactly this reading. The same is true among the readings visible there in Q. Copies of this reading have identical outcomes within each move, since each move keeps the views.')
p('Ask for each address D in turn whether its answer flips with B currently yes. Each answer tells us whether to keep or change the known bit at D. This determines every output bit. A blank row must stay blank.')
eq('S = ReadThrough Q R R',14)
note('Why the formula is now forced','At Q the tests describe the fate of the matching row. At R the identical answers prescribe that fate again. This is exact row matching, deduced without starting from a formula for evaluation.')
tiny('More generally, within one family the row tests for two individual moves from different starts agree exactly when they have the same before and after row pairs. This also recovers the general formula on page 48.')
end('Renewal.lean   /   single_at_hit, individual_iff_formula, third_step_forces, history_step.   •   Equality is cell by cell.')
# 59
begin('58    /    The seven possibilities','Watch six patterns disappear','Here the extra step matters. Rows A and B agree. So do columns A and B.')
matrixrow([['110','110','001'],['001','001','110']],['Q    /    AB, AB, C','R    /    C, C, AB'],names='ABC',size=24,arrows=True,high=[[(0,0),(0,1),(1,0),(1,1)]]*2)
head('1. The first move flips every cell')
p('To repeat its test answers we must flip the five cells outside the orange square. Inside the square we can hide an omission. If the first copy skips a flip, the second copy can witness it. Both rows and both columns must still participate.')
head('2. Count the possibilities inside the square')
rect(L,y,B,93,pale,5)
for i,mask in enumerate(['1001','0110','0111','1011','1101','1110','1111']):
    x0=L+37+74*i
    for u,v in [(0,0),(0,1),(1,0),(1,1)]:
        on=mask[2*u+v]=='1'
        dot(x0+(v-.5)*19,y+25+u*19,4.4,teal if i==6 else amber,on)
    cap(x0,y+73,['Two','Two','Three','Three','Three','Three','Four'][i],10,teal if i==6 else warm)
y+=103
p('Each dot filled in here means a flip. Both diagonals work. So do all four ways to skip one cell and the complete square. That gives seven possible tables S.')
head('3. Try to continue just once more')
p('Take the third pattern. The first two rows of S now read B and AB. They used to agree in R. Some column in S separates them, which no column in R did. So R and S cannot have the same views. The extra move is impossible.')
note('Only the full square survives','In each of the first six patterns, two rows or two columns that agreed become distinguishable. Only the last gives Q back. Here we get a two-step cycle. The next example has a different period.')
end('verify.py   /   reading_examples checks the seven choices and all 512 attempted next tables for the skipped corner.')
# 60
begin('59    /    What survives in general','What can two copies hide?','The seven possibilities illustrate a general rule for tables of any size.')
head('1. Find every possible second move')
p('Given the same views, construct T as on page 57. Group identical rows of R and identical columns of R. Each intersection is a block. Its entries agree in R. They agree in T too since the views are preserved.')
table(['What the move to T does','What another continuation S may do'],[
('Leaves a block alone','Every cell in that block must stay fixed.'),
('Flips a whole block','Choose any pattern of flips meeting every row and every column inside that block.')],[191,327],1,11.1,15)
p('Blank rows and columns stay fixed. A yes identifies any other reading as on page 58. A required flip must occur in that column in some copy of the row, and in that row in some copy of the column. Those witnesses suffice for every test. Extra flips would be detected.')
head('2. Remove the copies')
p('If the rows are all distinct, or the columns are all distinct, every changed block has a side of length one. The coverage condition already forces every cell to flip. One comparison is enough.')
matrixrow([['100','010','001'],['010','001','100'],['001','100','010'],['100','010','001']],['ABC','BCA','CAB','ABC'],names='ABC',size=17,arrows=True)
p('A becomes B, B becomes C and C becomes A. All three moves give the same tests. This cycle takes three moves, the previous one just two.')
note('What is unique?','A repeatable first move has one indefinitely repeatable continuation, cell by cell. This leaves the first move, the table size and any period undetermined.',warm,cream)
end('Renewal.lean   /   repeat_masks, distinct_repeat, history_step.   •   verify.py   /   flip_checks tests the block rule.')
# 61
begin('60    /    An incidence example','What if we keep every possible flip?','Use the nine-point example from the project. It separates keeping all the available sets of flips from keeping the readings that give those flips meaning.')
head('1. Put two coordinates on each name for this example')
p('Use 0, 1 and 2, counting 3 as 0. For points (a,b) and (c,d), put a yes when ac + bd gives 1. Now exchange (1,1) and (2,2) on both sides of the table. Keep the original addresses for comparing answers.')
nine=data['nine_views']
def nine_grid(rows):return [''.join(str((u>>j)&1) for j in range(9)) for u in rows]
matrixrow([nine_grid(nine['original']),nine_grid(nine['renamed'])],['Original table','Two names exchanged'],names='012345678',size=14,high=[[(3,3),(3,4)]]*2)
tiny('Order the names 00, 01, 02, 10, 11, 12, 20, 21, 22. For example, label 3 is 10. It keeps a yes at 3 but loses its yes at 4. Therefore its visible readings cannot have stayed the same.')
head('2. Compare what can change within each family')
p('In either family there are just two replacements, including the starting table. The other takes the answer level from 1 to 2. In both families the very same 48 cells flip, the ones where the sum is nonzero. The two-answer tests distinguish the changes even though the lists of editable cells agree.')
note('The remaining question for the datum','What requires a system to retain which changes are possible in the presence of one other answer, from each direction? The two-answer condition suffices. A rule that merely continues to operate need never preserve this information.')
tiny('The coordinates describe this example only. We compared two families at fixed addresses. The renaming need never be an allowed step between them. Both tables fail the first return on page 81.')
end('RHNineBase.lean and RHNineTable.lean   /   dot, nine_link.   •   verify.py   /   nine_views, checked on all nine points.')
# 62
begin('61    /    The meaning of a change','Does a meaningful change need a condition?','Suppose changing one relationship changes what the table can do next. Must the table distinguish when that first change is possible?')
p('One cell could alternate between yes and no. We can tell that it changed, even though it is always free to change. Let’s ask for more.')
head('1. Give “meaningful” a test we can see')
p('Call two relationships B and C. Write 10 for “B says yes, C says no.” Allow exactly the steps drawn below, in either direction. An arrow records a possibility. We supply no procedure for choosing a step.')
rect(L,y,B,110,pale,6)
xx=[L+61,L+193,L+325,L+457]
for z,(s,t) in enumerate(zip(['00','10','11','01'],['C blocked','C allowed','C allowed','C blocked'])):
    node(xx[z],y+49,s,ink,19)
    cap(xx[z],y+89,t,10.8,teal if z in (1,2) else warm)
    if z:
        a,b=xx[z-1]+24,xx[z]-24
        col=ocean if z==2 else teal
        arrow(a,y+45,b,y+45,col);arrow(b,y+53,a,y+53,col)
        cap((a+b)/2,y+29,'flip C' if z==2 else 'flip B',10.6,col)
y+=124
p('Start at 00. The only change you can make is to B. Take it. Now C can change too. Move to 11 and change B again. At 01 the option to change C has disappeared.')
head('2. Ask which permission depended on the circumstances')
table(['Question','At 00','At 10','What changed?'],[
('Does C say yes?','No','No','Its answer stayed fixed.'),
('Can C change?','No','Yes','Its permission changed.'),
('Can B change?','Yes','Yes','It can change in all four states.')],[147,74,74,223],1)
p('B makes a difference to the future every time it changes. Yet B never needs a favourable circumstance. It is C whose permission distinguishes the two situations.')
note('Which part of this comes from the datum?','Every state has a past and a future under one fixed rule. Even every step can be undone. Calling a change meaningful because it affects another option is our proposed test. The example passes it for B without requiring any condition on B.')
end('Renewal.lean   /   controls, first_always, second_when, control_renews, meaningful_unconditional.')
# 63
begin('62    /    Detecting a condition','When must two situations be told apart?','Say C is permitted at a state if at least one possible next state changes C. For now, the same step may also change other answers.')
head('1. Walk from a blocked state to an allowed one')
p('Suppose both situations occur and there is a path from the first to the second. Stop the first time you arrive somewhere that C can change. Look at the step you just took.')
rect(L,y,B,102,pale,5)
for idx,(x,s,caption) in enumerate([(L+55,'u','blocked'),(L+180,'x','last blocked'),(L+337,'y','first allowed'),(L+462,'z','C has flipped')]):
    node(x,y+39,s,warm if idx<2 else teal,15)
    cap(x,y+81,caption)
line(L+75,y+39,L+158,y+39,dim,1.3,True)
arrow(L+200,y+39,L+317,y+39);arrow(L+357,y+39,L+442,y+39)
cap(M,y+24,'C stayed fixed',10.3,teal)
y+=115
p('Could that step have changed C? Then C was already permitted at x. So x and y give exactly the same answer at C and different answers to “Can C change?” This is what we mean by a permission depending on context.')
head('2. If each step changes one cell, we can locate the difference')
p('Some B other than C changed on that step. Conversely, whenever changing B alone affects permission for C, we have found two such situations. If every state can reach every other, a conditional permission and the existence of such an influence are equivalent.')
head('3. What would a record have to distinguish?')
p('Give x and y the same record. A reader using only that record would have to give one answer for both. It would be wrong at least once. Any exact report must separate x and y. If it reads only a fixed list of cells, that list must include B. In a world made entirely of these cells, B is the only difference to consult.')
note('A distinction in the possibilities already exists','A report is a further demand. For this question alone one bit saying “C allowed” would suffice. The possible moves can differ without a separate entry in the table reporting that difference.',warm,cream)
tiny('One special case makes context unavoidable. Suppose each state can reach every other, every move changes one cell and there is at most one next state. If B and C both vary, each must change somewhere. At a step changing B, C is blocked, and conversely. Both permissions therefore depend on context.')
end('Renewal.lean   /   enabling_step, contextual_iff_influence, permission_record, conditional_separates, indispensable.')
# 64
begin('63    /    A missing combination','Can the table itself force a condition?','Take three states. Allow one relationship to change at a time. Both B and C can say yes, but the two yeses never occur together.')
rect(L,y,B,123,pale,5)
for a,b in [(L+131,L+367)]:
    for x,t,s in [(a,32,'00'),(b,32,'10'),(a,91,'01')]:node(x,y+t,s,ink,16)
    dot(b,y+91,16,warm,False,1.5);cap(b,y+95,'11',11.1,warm)
    arrow(a+21,y+29,b-21,y+29);arrow(b-21,y+35,a+21,y+35)
    arrow(a-3,y+52,a-3,y+71);arrow(a+3,y+71,a+3,y+52)
    line(b,y+52,b,y+71,warm,1.4,True);line(a+21,y+91,b-21,y+91,warm,1.4,True)
    cap(M,y+21,'B can change',10.5,teal);cap(M,y+81,'B is blocked',10.5,warm)
    label(a-27,y+65,'C can change','Bold',10.25,teal,'right');label(b+27,y+65,'C is blocked','Bold',10.25,warm)
y+=136
head('1. Generalize the missing corner')
p('Suppose any state can reach any other by a finite path of single-cell changes. Pick finitely many cells that each take both answers somewhere. Suppose one chosen combination of those answers never occurs.')
head('2. Imagine no permission ever depends on context')
p('For any variable cell, a path from no to yes has to flip it somewhere. A path back has to flip it the other way. So it can change at some no and at some yes. If only its own answer matters, it can change everywhere.')
p('Start anywhere. Set the first cell to the desired answer, flipping it only if needed. Set the next. Each step leaves the others alone. Finish the finite list and you have built the missing combination.')
note('What the contradiction forces','At least one permission must depend on another relationship. This conclusion needs no choice of an evaluation rule. It does need the paths, the individual moves and the missing combination.')
tiny('The qualifications matter. A simultaneous switch between 00 and 11 skips two corners. With infinitely many cells, all states having only finitely many yeses permit every individual flip but still omit the all-yes state.')
end('Renewal.lean   /   usable_everywhere, assign_finitely, missing_forces_context.   •   Finite checks on page 87.')
# 65
begin('64    /    A table that keeps a distinction','Keep one yes and one no','Return to the idea that a yes needs a distinguishing no. As an experiment require both somewhere in every two-by-two table. Allow any one cell to flip if the result still has both. Filled dots say yes. Hollow dots say no.')
head('1. Cover the top right cell, B')
matrixrow([['1?','00'],['1?','11'],['0?','00']],['Both answers remain','Only yes remains','Only no remains'],names='12',size=24,high=[[(0,1)]]*3)
p('In the first picture B can change either way. In the second it must stay no. In the third it must stay yes. So we can decide permission by looking entirely outside the relationship about to change.')
eq('B can flip  ⇔  the other three include both answers',12.3)
p('Every one of those three cells matters. With B at no and the other three at yes, changing any one of them frees B. A fixed selection of raw cells that always decides B must include all three. A single report that the others are mixed would also work.')
head('2. Make one of the allowed changes')
matrixrow([['11','00'],['10','00']],['B can be lost beside a yes','B can return, but the pair is gone'],names='12',size=22,high=[[(0,1)]]*2,arrows=True)
p('B was allowed to change and is still allowed to change. The top left cell is now the only yes and cannot change. The rule kept its distinction, and the move mattered. Yet no row has two yeses left.')
note('A stronger counterexample','All 14 mixed tables communicate. Each of the 48 directed moves alters some other permission. Every cell can affect every other. None of this guarantees the survival of the pair we just lost.',warm,cream,10.75)
end('verify.py   /   context_examples.   •   Here B names a single cell. On the next page letters label rows and columns.')
# 66
begin('65    /    Separate observations','Did the two yeses occur together?','Go back to the project’s visibility rule. From a row, you can see rows identical to it and rows with no yes in common with it. Use the same convention for columns.')
matrixrow([['1100','0110','0011','1001'],['0110','1100','1001','0011']],['Q     /     look from A','R     /     look from A'],names='ABCD',size=24,high=[[(0,0),(0,1)],[(2,0),(0,1)]],arrows=True)
p('Alternate Q and R. Stand at row A. In either table you see exactly rows A and C. List those two readings and keep only the names of their yeses.')
table(['Start','Visible rows','Who can lose A?','Who has B?'],[
('Q','AB and CD','Row A, reading AB','Row A, reading AB'),
('R','BC and DA','Row C, reading DA','Row A, reading BC')],[61,128,166,163],1)
p('Both times, one visible row can lose A. Both times, one has B. But only at Q can a visible row lose A while it also has B. At R the row AB is still in the table. It is hidden from A because it overlaps BC without agreeing with it.')
head('How much information survived?')
p('Each cell that flips on the way out flips on the way back. Even the counts of visible yeses, nos, gains and losses at each address agree, from every direction on both sides. The two observations can come from different rows.')
note('The missing fact','“Someone can lose A” and “someone has B” do not imply that one row does both. Asking for a common witness probes which answers belong together. It says nothing about whether B was needed to lose A.')
end('verify.py   /   context_examples checks both orientations, the before and after pairs and the individual counts.')
# 67
begin('66    /    What must come back','How little of a loss could we keep?','Remember the question on page 53. From one direction, can a visible row change an answer while carrying a specified second answer? Try asking for much less.')
head('1. Look only at two current yeses')
eq('Can a visible row lose j while it has d?',12.7)
p('If the answer is no, every visible loss of j occurs without d. That statement also holds if nobody visible can lose j. It records an exclusion among the possibilities, with no claim about what caused it.')
p('Forbidding new exclusions of this kind means every old yes to our question remains a yes. Any earlier opportunity to lose j beside d must still be available. We can weaken even that.')
head('2. Keep just the pair involved in an actual loss')
rect(L,y,B,106,pale,5)
matrix(L+118,y+8,['110','001','110'],'ABC',17,hi=[(0,0),(0,1)])
matrix(R-111,y+8,['001','110','001'],'ABC',17,hi=[(1,0),(1,1)])
arrow(M-42,y+40,M+42,y+40)
cap(M,y+26,'row A loses A',10.5,teal)
cap(L+118,y+91,'A sees AB in row A');cap(R-111,y+91,'A sees AB in row B')
y+=118
p('Fix the direction k. A row visible from k loses a yes at j. For each yes d in that row before the move, require some row visible from k afterwards to have both j and d. Repeat for columns. Hold the names fixed.')
p('We do not ask whether the new witness can lose j. We only ask to see the pair. The witness can vary with d. Include d equal to j so the condition also covers a row with just one yes.')
note('Where we added something','Deciding whether a move is possible only concerns the starting table. We have asked the result to supply evidence of what was together at the start. This is an extra requirement on reproduction.',warm,cream)
end('Renewal.lean   /   loss_is_positive_test, no_new_exclusions, losses_from_opportunities, BothLosses.')
# 68
begin('67    /    A path back','Why do the other pairs survive?','Suppose every allowed step has a finite path back, possibly through many different tables. Apply the requirement on page 67 to every step, including each step on the way back.')
head('1. Two rows share a yes')
p('Read down their common column. It contains a pair of yeses, one in each row. If both stay, the rows still share a yes. If either disappears, apply the requirement to that column, viewed from itself. Some column must still carry both rows.')
eq('Rows that overlap now must overlap later.',12.6)
p('Follow the path back. Any overlap at the end of the original step also had to exist at its start. So disjoint rows stay disjoint. Exchange rows and columns for the same conclusion on the other side.')
head('2. Now stand at an arbitrary row k')
p('Someone visible from k has two yeses, j and d. We want to see them together again. Visibility gives us just two cases.')
table(['Why the row was visible','Where to look after the change'],[
('It agreed with k.','Use k itself as the original witness. It remains visible from itself.'),
('It was disjoint from k.','Use that same row. By step 1 it remains disjoint and therefore visible.')],[184,334],1,11,15)
p('If both yeses stay in this witness, we are done. If either is lost, page 67 supplies a visible replacement. Now follow the path back again. The set of visible pairs can neither lose nor gain a member.')
note('Why simple renewal is weaker','Let a blank table stay put or become full. Let the full table stay put. Everyone has a past and a future. No yes is ever lost, so the condition holds. New pairs appear because there is no way back.',warm,cream)
end('Renewal.lean   /   retention_overlap, overlap_on_path, retention_pairs, pairs_on_path.')
# 69
begin('68    /    From pairs to whole rows','Can pairs recover an entire reading?','We now know exactly which pairs occur together from each direction. In a general list of sets that information can miss a triple. Here visibility does extra work.')
head('1. Start from a shared yes')
p('Take an old row i visible from k. Suppose it shares a yes j with the new row k. For each yes d in the old row i, the pair j and d was visible from k. So it is visible in the new table too.')
rect(L,y,B,97,pale,5)
for n,(a,b) in enumerate([('Old row i','j     d'),('New visible witness','j     d'),('New row k','j     ?')]):
    x=L+87+n*172
    cap(x,y+23,a)
    for z,value in enumerate(b.split()):
        dot(x-19+38*z,y+55,14,teal if value!='?' else warm)
        label(x-19+38*z,y+59,value,'Bold',12.6,white,'center')
    if n:arrow(x-118,y+55,x-55,y+55,dim)
y+=110
p('The new witness shares j with the new k. It cannot be disjoint, so it must agree everywhere. So the new k says yes at d. Repeat for every d. This puts every old yes of i in the new k.')
head('2. Why can the new k have no extras?')
p('If old i equalled old k, use the same argument backwards from k. If they were disjoint, new i and new k are still disjoint. Stand at new i, look at new k and apply the argument backwards. The shared j now puts every yes of new k in old i.')
head('3. Find a copy, then check where it is visible')
p('For any nonempty old row, look from itself for j paired with itself. The new witness shares j with the old viewer. By steps 1 and 2 in reverse it is an exact copy. Repeat for columns. A blank row stays blank since any new yes would lie in a column copied from the old table.')
p('From any direction that could see the old row, the copy is either disjoint from the new viewer or, by steps 1 and 2, equal to it. Both are visible. The argument reverses. This gives precisely SameViews. Conversely, retaining full readings retains every pair they contain.')
note('The pairs alone suffice','This last argument even works without any moves. Equality of visible pairs on both sides already preserves disjointness. Two rows share a yes exactly when some column sees the pair of row names together. No additional use of a path back is needed.')
end('Renewal.lean   /   pairs_pin, positive_row_copy, positive_covers, positive_pairs_iff.   •   No bound on table size.')
# 70
begin('69    /    The cost of preservation','One isolated change is now impossible','We asked what changing one relationship requires. If the table must preserve the pairs involved in its losses and every step has a path back, we get a surprising restriction.')
note('An exact equivalence','On such a relation, retaining those pairs on every step is equivalent to retaining the sets of complete visible rows and columns on every step. One direction follows from pages 68 and 69. The other follows by keeping a copy of the old reading in view.')
head('1. Lose the upper left yes')
matrixrow([['10','01'],['01','10']],['Before','After'],names='AB',size=29,high=[[(0,0)],[(0,0)]],arrows=True)
p('The first row cannot become blank. Blankness at each address is preserved in both directions. It also cannot keep any old yes, since a shared yes would fix the entire row by page 69. So that row must gain a yes elsewhere.')
head('2. Read the same loss down its column')
p('That column also needs a new yes in a different row. This second row has gained a yes. It could not have been blank before and it cannot keep an old yes. So it loses one in a different column.')
eq('one loss + two gains + another loss = at least four flips',11.75)
p('These are four different cells. The final loss need not line up with the first gain. The two-by-two example achieves the bound. All rows and columns can still see both singleton readings.')
note('Two different senses of changing one relationship','We can track one relationship inside a larger change. If we require that it alone change, the preservation condition and a path back rule out the move entirely.',warm,cream)
end('Renewal.lean   /   loss_return_iff, loss_requires_company, four_changes.   •   Exhaustive comparison on page 87.')
# 71
begin('70    /    Where the argument stops','Does this fix the next table?','Take three rows, each carrying a different single yes. Write ABC when the first row has A, the second B and the third C. Begin with the same move in each experiment.')
matrixrow([['100','010','001'],['010','001','100'],['100','010','001']],['ABC','BCA','ABC'],names='ABC',size=18,arrows=True)
matrixrow([['100','010','001'],['010','001','100'],['001','100','010'],['100','010','001']],['ABC','BCA','CAB','ABC'],names='ABC',size=18,arrows=True)
head('1. Repeat either cycle forever')
p('Each direction sees all three singleton readings. Every yes can be lost, and the only yes with it is itself. Even the opportunities to lose a yes beside a yes are identical on every step of both cycles. Both also preserve all readings.')
head('2. Ask a question about a gain')
eq('Can a row holding A gain B?',13)
p('On the common first step, yes. In the upper cycle, the row holding A next acquires C. In the lower cycle it acquires B. The full test on page 53 sees a difference the questions about losses miss.')
note('What a meaningful change forces','If changing B alone affects C, permission for C must distinguish those situations. That observation gives no reason yet for every permissible gain beside a given answer to remain possible. Why should the rule have to reproduce that association?')
tiny('With all the tests and repeated individual moves, page 58 determines the continuation by ReadThrough. The two cycles show exactly why retaining the readings alone leaves room for choice.')
end('verify.py   /   context_examples, reading_examples.   •   Compare Renewal.lean   /   third_step_forces.')
# 72
begin('71    /    One forbidden step','How does a missing step separate states?','Return to the minimal setting. Suppose we know a particular move is forbidden. What else must hold for that fact to tell us two starting states apart?')
head('1. Require a past and a future')
p('Every admitted state can produce another admitted state, possibly itself. Every admitted state has also been produced. The second requirement matters. It is stronger than simply being able to go on.')
head('2. Suppose B cannot produce T')
rect(L,y,B,124,pale,6)
node(112,y+31,'B',warm);node(112,y+93,'A')
node(279,y+62,'T',ink)
line(130,y+34,261,y+59,amber,1.65,True)
line(187,y+35,203,y+55,warm,2.2);line(203,y+35,187,y+55,warm,2.2)
arrow(130,y+90,261,y+65,teal,1.8)
label(317,y+36,'Assumed','Bold',11.4,warm)
label(317,y+51,'B cannot reach T in one step.','Body',10.8,text)
label(317,y+79,'Forced by prior production','Bold',11.4,teal)
label(317,y+94,'Some A can reach T in one step.','Body',10.8,text)
y+=136
p('T lies in the admitted domain, so at least one predecessor A exists. A cannot be B. If they were the same, the very step we ruled out would be possible. T might itself be A or B. We only proved that A differs from B.')
head('3. Reverse the reasoning')
p('If two states differ about a particular destination, then one of those two steps is forbidden. We have an exact test for a difference in allowed destinations.')
eq('some step is missing  ⇔  two sets of next states differ',12.4)
p('Without prior production, the missing destination might be unreachable from everywhere. For example, if A and B can only go to A, neither can reach B, yet their options agree.')
note('The assumption we still need','A rule that forbids even one state from repeating itself gives such a difference. Reproduction also permits a rule allowing every step. In that case, all the options agree.')
end('Renewal.lean   /   within_domain, contrast_iff_produced, contrast_iff_missing, all_moves, exact_report_separates')
# 73
begin('72    /    Incompatible continuations','How much must a result tell us?','Try two tasks. First report every permitted destination. Then try to make just one legal move. They need different amounts of information.')
table(['Possible next states','Must the full reports differ?','Can the same move work?'],[
('A allows A or B. B allows A.','Yes. Only A allows B.','Yes. Go to A.'),
('A allows B. B allows A.','Yes. The sets are disjoint.','No. There is no shared move.'),
('Both allow A or B.','No. The two sets coincide.','Yes. Either move works.')],[172,172,174],1)
p('One state having two options is branching. Two states with no common option have incompatible demands. With a unique successor and prior production, an incompatible pair exists exactly when there are two distinct admitted states. Take a predecessor of each one.')
head('An unexpected third possibility')
p('Consider three states. Require each to move to either of the other two. Every pair of starting states has a common option. For example, both A and B can go to C.')
rect(L,y,B,94,pale,6)
for k,(a,opts) in enumerate([('A','BC'),('B','AC'),('C','AB')]):
    xx=L+B*(k+.5)/3
    node(xx-45,y+45,a,ink)
    for j,b in enumerate(opts):
        tt=y+25+40*j
        arrow(xx-29,y+45,xx+18,tt)
        node(xx+35,tt,b)
    if k:line(xx-B/6,y+12,xx-B/6,y+82)
y+=106
p('No destination works for all three. Whichever state you choose, that state cannot go to itself. Thus some distinction is needed even though no particular pair is forced apart by disjoint options.')
head('A short proof without choosing a decision procedure')
p('A reading is what we keep about a state. Suppose it must allow one move to a destination T shared by all states with that reading. If T gave the same reading, it could go to itself. So mandatory change forces a different reading at T.')
note('What did the work?','We added mandatory change and required a reading sufficient for an actual move. Permission to change alone leaves open the possibility of staying put.',warm,cream)
end('Renewal.lean   /   deterministic_conflict_iff, shared_move, three_way, single_reading_iff, must_change_separates')
# 74
begin('73    /    Recursive comparison','Can a difference justify itself?','Erase the letters on the two-state cycle. Try recovering them using only the requirement that a difference in what happens next should distinguish two positions.')
head('1. Let the same comparison apply at the next step')
p('Call two states alike exactly when each move of either one can be matched by a move of the other to an alike result. This is one proposed meaning of reproducing a comparison. It lets us test whether such a demand would be enough.')
pairseq('ABA','AAA','Keep the two positions apart','Give both positions one name')
p('Both readings work on the very same alternating cycle. If A and B differ, their successors B and A differ. If A and B count as alike, those successors count as alike too. The equation returns whichever answer we put in.')
head('2. Try any history, including a branching one')
p('Give every admitted position the same reading. Each move can be matched by some move on the other side because both sides can continue. The results still have that one reading. The argument also works backwards when every position has a predecessor.')
head('3. Ask for a finite reason to separate them')
p('Suppose a step from A proves that B differs from A. Why could B not match it? B has a step. We must now explain why the two results differ. The proposed explanation is shorter than the original proof. Repeating this descent exhausts any finite proof without ever finding a first difference.')
note('The boundary of the result','Page 73 required one actual destination for all states with the same reading. Here each state may reach a different destination with the same reading. That change in what must be reproduced explains why one reading now works.')
p('If only A can produce a marked result, a test for that mark separates A from B. We still need a reason for the first mark or an equivalent test.')
end('Renewal.lean   /   two_readings, match_both_ways, collapse_to_loop, no_grounded_difference, test_lifts')
# 75
begin('74    /    The active Lean construction','When must exact successors differ?','Page 8 used different answers to a single preserved question. The construction also separates states by the exact destination of their next step.')
head('1. Compare two inputs under one rule')
p('Fix the same geometric branch, index type, section labels and starting direction. Only the phase carried by the state changes. The phases +1 and −1 both qualify. The same basis comes back in either case.')
rect(L,y,B,149,pale,6)
for j in range(2):
    xx=L+128+262*j
    tt=y+74
    col=(warm,teal)[j]
    line(xx-45,tt,xx+45,tt,linecol,1)
    line(xx,tt-44,xx,tt+44,linecol,1)
    arrow(xx,tt,xx+41,tt,ink,2)
    arrow(xx,tt,xx,tt+(40 if j==0 else -40),col,2.3)
    dot(xx,tt,2.8,ink)
    label(xx+47,tt+3,'(1,0)','Mono',9.8,ink)
    label(xx-8,tt+(34 if j==0 else -30),['(0,−1)','(0,1)'][j],'MonoB',10.1,col,'right')
    cap(xx,y+18,['Phase +1','Phase −1'][j],11.2,col)
    cap(xx,y+136,['Next direction points down','Next direction points up'][j],10.3,col)
line(M,y+13,M,y+136)
y+=160
p('The specified transformation sends (1,0) to (0,−δ) for a carried phase δ. A record of the initial direction alone loses a difference needed to produce the next direction. Each whole input still has just one successor.')
head('2. Why every pair of different admitted states separates')
p('Suppose two admitted states reach the same next state. From there the next three steps agree because each step is unique. After four steps each state has to be back at its own start. Those starts must therefore have been equal.')
eq('f(a) = f(b)   ⇒   f⁴(a) = f⁴(b)   ⇒   a = b',12.8)
note('Which direction has been proved?','We used a phase and a four-step return already present in this construction. Deriving either from bare reproduction would need another argument. Four-step return alone also permits a one-state loop. The two admitted phases supply the distinct inputs here.',warm,cream)
end('SelectedDistinction.lean   /   same_destination, opposite_phases.   •   History.lean 52–62, PhaseSectionCalculation.lean 20–66')
# 76
begin('75    /    Recovering a rule','Can the result tell us what to do?','So far we have compared states of one rule. Now let several different rules hand us results. Can the next step use one reader for all of them?')
head('A. Recover the possible next moves')
p('Suppose a rule can have several outcomes. Whenever two candidates can hand us the same state, compare the sets of next moves they allow there.')
table(['What arrives','Allowed by the first rule','Allowed by the second','One exact answer?'],[
('A','A only','B only','No'),
('A','A or B','A or B','Yes'),
('A','A or B','B only','No')],[92,150,148,128],1)
p('Necessity is immediate. A reader given A has to give one answer. If the permitted sets differ, it would either omit a move or invent one.')
p('For sufficiency, collect the possible next moves from every candidate that could have handed us A. When they agree, their union is exactly the answer each candidate requires. This proves existence of a relation. It gives no guarantee we can compute it.')
head('B. Recover which rule made the result')
p('Two rules might agree at A and disagree somewhere else. If we need the identity of the entire rule, every shared result must come from the same rule, up to the chosen meaning of sameness.')
eq('same visible result   ⇒   same required rule',12.5)
p('The converse also holds. Given a result, accept exactly those rules that could have left it. If the condition holds, every actual result has exactly one answer. A rule identifier alone still needs an interpretation to run.')
note('Why comparing two rules is a separate test','Giving two conflicting instructions to the same state tests whether one reader can serve both. The original datum still has to supply a reason to consider those two instructions together.')
end('Renewal.lean   /   common_action_iff, recovery_iff, basis_separates.   •   Readability means relational existence.')
# 77
begin('76    /    Change','Which information can stay fixed?','Suppose each returned state lets us read a basis b. Require the reading to stay unchanged across every permitted step.')
eq('x → y     implies     b(x) = b(y)',13.5)
rect(L,y,B,117,pale,6)
for xx,ss,col in [(L+130,'ABC',teal),(R-130,'DEF',warm)]:
    line(xx-99,y+77,xx+99,y+77,col,.9)
    for x0,s in zip([xx-76,xx,xx+76],ss):node(x0,y+42,s,col)
    arrow(xx-58,y+42,xx-17,y+42,col);arrow(xx+58,y+42,xx+17,y+42,col)
    cap(xx,y+98,('One common reading' if ss=='ABC' else 'May have a different reading'),10.45,col)
y+=131
p('A and C both produce B. Even if neither can produce the other, their readings both equal the reading at B. The arrows above show a fragment, so the argument needs no assumption about what happens next.')
head('Follow the arrows with or against their direction')
p('Equality works in either direction. Along any finite chain of arrows, every state has the same reading. Conversely, assign a value to each connected component. Every step stays inside one component, so this assignment always works.')
note('The most information an unchanged reading can carry','A reading may tell connected components apart. It cannot distinguish different positions inside one component. The component itself is the finest possible invariant of this kind. An executable rule would need more structure.')
head('Why asking for too much would freeze the world')
p('If that unchanged reading also identifies the whole state, then x and its successor must be the same state. There is an equally short proof if the entire next state is the returned rule and applying the rule a second time leaves it fixed.')
eq('y = f(x)     ⇒     f(y) = f(f(x)) = f(x) = y',12.2)
p('When every admitted y was produced, this holds everywhere. Allowing change requires separating what is carried unchanged from what is allowed to vary.')
end('Renewal.lean   /   stable_iff, component_full, no_motion, visible_change, no_connected_history')
# 78
begin('77    /    Admissibility','Can production determine its own domain?','Hold a proposed rule fixed just long enough to inspect its possible domains. We have yet to select a rule.')
p('Call a domain full if every state in it meets the same eligibility condition, has a next step, and the states produced from the domain are exactly its members. Include every allowed outcome. For a single-valued update f, the last condition says')
eq('D = f(D)',15)
rect(L,y,B,118,pale,6)
node(119,y+48,'A');node(208,y+48,'B')
arrow(136,y+42,191,y+42);arrow(191,y+54,136,y+54)
node(363,y+70,'C',warm);node(475,y+70,'D',warm);node(419,y+21,'E',warm)
arrow(380,y+70,458,y+70,warm);arrow(462,y+59,432,y+32,warm);arrow(406,y+32,376,y+59,warm)
cap(164,y+100,'A two-step cycle',10.8,teal);cap(420,y+100,'A three-step cycle',10.8,warm)
y+=131
p('All five states are eligible. Pick A. The rule requires B, and B brings you back to A. Pick C instead and you get C, D, E. There are exactly three nonempty full domains. Either cycle works alone, and the two work together.')
head('One maximum, several possible answers')
p('Take any collection of full domains for the same action and eligibility test. Every state in their union has a predecessor and a next step in its own domain. All its possible successors stay there. Their union is therefore full, even for branching rules.')
p('There is a unique largest domain, possibly empty. Choosing the largest one adds a condition. Several nonempty domains can be minimal under inclusion. Each connected component of a full domain is itself full.')
note('What changes at infinity','For a finite deterministic system, mapping a domain onto itself gives a permutation, so it consists of cycles. On the natural numbers, send 0 to 0 and each positive n to n minus one. Every number is produced, yet 1 never returns to itself.',warm,cream)
end('Renewal.lean   /   union_domain, largest_recurrent, component_full, one_domain.   •   DRKBridge.lean, lines 29–34')
# 79
begin('78    /    Comparison','When does a row become necessary?','Start with the question “Can the rule be applied again?” In a reproducing domain every state answers yes.')
head('Try asking it again, one step later')
p('At least one successor can continue. Every successor can continue. Both answers are again yes. Starting only with constant answers, taking logical combinations and asking about some or every successor can never distinguish positions. This follows by induction on the number of questions asked.')
p('Other questions could work. “Did the next step return to this very state?” compares two positions for equality. That comparison adds an ability absent from this restricted question language.')
head('Now suppose two tests really are available')
matrixrow([['11','10','10'],['11','10','10']],['The second test separates A from B','B and C have the same answers'],names='ABC',size=23,high=[[(0,1),(1,1)],[(1,0),(1,1),(2,0),(2,1)]],cols='uv')
p('Filled means yes. Open means no. If one code stands for both A and B, the reader of test v must answer yes and no on the same code. A code may stand for B and C together. Neither test could tell which one was used.')
eq('same code  ⇒  same answers to every required test',12.3)
p('Conversely, if codes respect this condition, answer yes when some representative of the code answers yes. All representatives agree, so this reads every supplied test exactly.')
note('The exact scope of row matching','Complete answer profiles give the coarsest lossless identification for a specified family of tests. We have yet to derive the family, why tests should be states, or why every possible distinction should appear as a question.')
end('Renewal.lean   /   next_tests proves the successor step.   •   exact_substitution proves both directions of the coding test.')
# 80
begin('79    /    Exchange of roles','Where could four steps come from?','Suppose a state plays both roles. It can produce something and it can be produced. The existence of these roles does not yet make them interchangeable.')
p('Inspect a deterministic update f on a domain where every state has a predecessor. Try the following extra demand. For each x, a single state d(x) must let us reverse the question for every possible t.')
eq('f(x) = t     ⇔     f(t) = d(x)',14)
head('First, find the only possible d')
p('Set t equal to f(x). The left side is true, so the right side fixes d(x) to be f applied twice. If two states a and b have the same successor, choose x producing a. Both a and b now satisfy the right side, so both equal f(x). Hence a equals b.')
p('Conversely, if f is one-to-one, equality of the successors lets us cancel f. Taking d to be the double step then works. Every cycle length is still possible.')
head('Then ask for a nontrivial reversal of order two')
rect(L,y,B,137,pale,5)
for xx,yy,s in [(110,31,'A'),(233,31,'B'),(233,106,'C'),(110,106,'D')]:node(xx,y+yy,s)
arrow(127,y+31,216,y+31);arrow(233,y+48,233,y+89);arrow(216,y+106,127,y+106);arrow(110,y+89,110,y+48)
arrow(126,y+41,217,y+96,warm);arrow(215,y+101,123,y+46,warm)
label(287,y+33,'One step follows the outside.','Bold',11.7,teal)
label(287,y+58,'Two steps exchange A and C.','Bold',11.7,warm)
para(287,y+74,'A second exchange returns to A. The diagram shows the order of the visits. Its angles play no role.',253,10.8,15.1)
y+=151
p('Assume d applied twice is the identity and d moves A. Four steps now return A. Two cannot, and one would imply two. A return in three would make the fourth step the same as the first, forcing a return in one. So A has period exactly four.')
note('What kind of symmetry follows?','For a general relation, exchanging roles twice preserves the relation under d on both arguments. Ordinary reciprocity requires d(x) and x to answer identically as columns. Four visits alone give no angle, metric or complex multiplication.')
end('Renewal.lean   /   roles_iff, four_positions, role_symmetry, reciprocal_iff.   •   The role equation is an extra hypothesis.')
# 81
begin('80    /    The first return','What would the geometry need?','Now use the actual contact relation Q from the Lean development. Here rows and questions have the same names. We can use its requirements to test a proposed derivation.')
head('One yes and a rule for reading it back')
p('Call a row live if it contains a yes. An origin O is a completely blank row. The direction of e contains names whose rows either equal the row of e or have no yes in common with it. Agreement in that direction means matching on those columns.')
p('ActiveLink connects ordered pairs by permitted joint projections. In a projection, choose an axis e with a self-yes and a live probe f silent on its direction. The inputs agree in the direction of f. Choose a probe k that sees something on the axis. Project both inputs into the direction of e, preserving each input’s answers in the direction of k. The link permits reversals and chains of these moves.')
eq('Q(k,t)  ⇔  (x,k) ~ (d,O) ~ (x,z)  and  Q(t,z)',12.55)
p('For each starting name x, some witnesses d, O and z must exist on the right exactly when the left is true. The symbol ~ means ActiveLink. This equation is the first return. The presence of O in the required witness is where the blank enters.')
head('Why symmetry follows')
p('Start with a yes at (k,t). Returning it gives a yes at (t,z), so t is live. Use the law on that yes, starting at k. The first link takes (k,t) to a pair ending in a blank.')
eq('(k,t)  ~  (d,O)  ~  (k,t)',13.8)
p('Reverse that first link. The original yes at (k,t) now supplies the final lookup for the return of (t,k). That proves Q(t,k). No finiteness assumption enters.')
note('A production arrow fails this test','Every admitted state can continue. Its row of possible successors therefore contains a yes, so the history on admitted states has no blank. Adding a blank by hand still leaves a deterministic history with too little overlap, as the next page shows.',warm,cream)
end('Directions.lean, lines 3–14.   •   RHViews.lean, lines 19–27.   •   Renewal.lean, Projection, blank, symmetry')
# 82
begin('81    /    A necessary pattern','How many different rows must there be?','Assume one yes and the first return only. In an ordinary yes/no table we can already pick out four different answer profiles.')
matrixrow([['11','10','0?','00']],['A and B share u but disagree on v. C rejects u. O is blank.'],names='ABCO',cols='uv',size=22,high=[[(0,0),(1,0),(0,1),(1,1)]])
p('Only two columns are shown. The question mark is unrestricted. C must have a yes somewhere, possibly at v. This is a fragment of a required pattern. It need not be a complete solution.')
head('1. Two live rows must overlap without being equal')
p('Otherwise every row is either equal to or disjoint from any chosen row. Every direction then contains every name. A live probe cannot be silent on a whole direction. No joint projection could link a pair with a live second entry to one with a blank second entry. This contradicts the first return.')
head('2. No question can get a yes from every live row')
p('Suppose u did. Its row meets every live row. All live rows agree in its direction. On any usable axis e, probe u can thus project eligible live pairs to (e,e).')
p('Choose a usable axis g and a live probe b silent there. The first return must link (u,b) to a pair ending in a blank. Yet (u,b) cannot be a projection input. If it were, both (u,b) and (u,u) could project to the same diagonal. Linked pairs with the same first entry have equal second rows by the return law. But b misses g and u sees g.')
p('It cannot be an output either. The row of u overlaps every usable axis and differs from it on the silent probe. So u lies on no such axis. The pair is isolated, a contradiction.')
head('3. Find the other two rows')
p('Some live C must reject the shared u. That separates C from both A and B. The blank O differs from all three. This gives a lower bound even when one row has many names.')
end('Renewal.lean   /   silent, no_rectangle_law, link_cancellation, no_common_column, more_than_two_live')
# 83
begin('82    /    Testing proposals','Could every viable domain be a question?','Try making the questions intrinsic. A state x answers yes to a question D precisely when x belongs to a domain D on which the rule fully reproduces.')
head('The union creates a forbidden question')
p('Fix one action and one eligibility test, as on page 78. Assume each column represents a full domain. Form U by taking the union of the represented domains. It is full by the union argument, and nonempty because there is a yes.')
eq('x belongs to U   ⇔   row x is live',13.2)
p('If every full domain were a column, U would be a question that every live row answers yes to. Page 82 ruled this out. At least one full domain must therefore go unrepresented. A selected family of domains or a condition coupling several domains remains possible.')
table(['Proposed meaning of Q','Why it fails the first return with one yes'],[
('Immediate deterministic step','A row with at most one yes cannot overlap another such row without matching it. A blank does not help.'),
('Equality of two codes','If two rows both match the same code, they have equal codes and match exactly the same columns.'),
('Reachability or transitive entailment','Symmetry plus transitivity forces any two rows sharing a yes to agree everywhere.'),
('Every full domain of one action','The union of the columns would have to be a column, giving a universal yes among live rows.')],[181,337],3,10.5,14.1)
head('Why four different rows are only a beginning')
p('At four names there are nine symmetric shapes with a blank and distinct rows. Seven have unequal overlapping rows. Four also avoid a universal live yes. Two have a usable silent probe. Neither passes the first return at every starting name.')
note('A moving history creates another obstacle','If every column test is itself unchanged along each step, all rows on a connected history agree. A contact table on those same states therefore needs some changing answers, several components, or a different choice of things to compare.')
end('Renewal.lean   /   missing_domain, no_partial_function, no_code_match, no_transitive_comparison, no_connected_history')
# 84
begin('83    /    The second return','Can the same response work every time?','A response chosen after seeing each situation can exploit the situation. The second return demands one response chosen before all those situations are considered.')
head('Use three live names and a blank')
rect(L,y,B,135,pale,5)
matrix(124,y+12,['1000','0100','0010','0000'],'EABO',23)
para(212,y+16,'Here every direction contains every name. Preserving the sets of visible rows and columns allows exactly six rearrangements, the permutations of E, A and B. The blank stays at O.',331,11.2,15.8)
para(212,y+88,'Write ABE for the permutation sending E to A, A to B and B to E.',331,11.2,15.8)
y+=148
p('ReadThrough matches a complete row in the original table and continues at that name in another table. On these permutation tables this is ordinary function composition. Fix the unit E and the target A. For every rearrangement S we need the entire answer row to agree, which here means')
eq('T(S(T(E))) = S(A)',14)
table(['Situation S','Required result S(A)','All working responses T'],[
('EAB  (identity)','A','BEA only'),
('EBA  (swap A and B)','B','AEB only')],[156,166,196],0)
p('Try the first line. BEA sends E to B, the identity keeps B, and BEA sends B to A. On the second line the same response gives E. Each line has a solution and their solution sets are disjoint. A blank response cannot produce a live answer.')
note('What the example proves','All six situations have individual solutions. No response covers all six. This table already fails the first return, so the example isolates the order of the choices. It does not establish independence of the two return laws.',warm,cream)
tiny('In general the response may depend on the unit and target. It must preserve the views or be blank, and work for every table with the same views and every question in the unit’s direction.')
end('RHViews.lean, lines 10–32.   •   RHPolarSelection.lean, lines 49–51.   •   verify.py, order()')
# 85
begin('84    /    Worked experiment','Can two states make the same change?','Here is one way to build a comparison from a rule. It gives us a blank and a symmetry without putting either into the definition of a table.')
p('Put A, B, C, D in order around a ring. A move advances one or two places. A fifth state O stays put. Every state can continue and every state is produced. Now try asking whether two states can both change into the same destination.')
experiment=data['shared_changes']
matrixrow([experiment['actions'][0],experiment['common_change']],['Allowed moves','Shared destinations after a change'],names='ABCDO',size=22,arrows=True,high=[[(0,1),(0,2),(1,2),(1,3)],[(0,1),(1,0),(0,2),(2,0)]])
p('A and B can both change into C. Mark (A,B) and (B,A). A and C share no destination. O can continue but cannot change, so its comparison row is blank. Adding a move from A to O changes the rule and leaves the whole comparison unchanged.')
head('Why the second return works')
p('Each live direction contains just that name and O. To keep the same views, the row at O must be blank, the only row shared by all four views. Each live row is then fixed. Only Q itself remains. It works for the unit as target, and a blank response works for O.')
head('Why the first return fails')
p('Use A for the axis and active probe, and C for the silent probe. B and D agree on the direction of C. Both read like A in the direction of A. Hence (B,B) and (B,D) both project to (A,A). The first law would give B and D identical rows. Yet B says yes to B and D says no.')
note('What this example shows','We supplied the move rule and chose to compare possible changes. The overlap and blank follow. The first return eliminates this candidate even though the second holds.',warm,cream)
end('verify.py   /   common_change().   •   All 25 pairs are linked. Starting at B, the first return wrongly marks (D,B).')
# 86
begin('85    /    What is unique','How far does this take us?','There are three different selection questions. A proof of one leaves the others open.')
table(['What do we fix?','What is determined?'],[
('A rule and eligibility test','The largest full domain is unique. More than one nonempty domain can satisfy reproduction.'),
('One Q passing both returns, and one self-yes e','The pair of solution relations is unique entry by entry. In the existence result, the same pair records the datum, the characterization and the membership rule.'),
('Only the two return laws and a yes','The reconstruction allows a family of Hermitian planes. Countable and uncountable examples cannot be relabelled into each other.')],[178,340],1,10.75,14.35)
head('Where the two geometries enter')
p('After identifying equal rows, the manuscript recovers a plane over E(i), where E is an ordered field in which every positive element is a square. The contact equation uses a Hermitian pairing.')
eq('Q(v,w) ⇔ h(v,w) = 1     h(v,w) = Σ vⱼ conj(wⱼ)',12.9)
p('Both the real algebraic numbers and the reals qualify. Over the reals this gives an affine chart of CP² and, where h(v,v) is less than one, the ball model of CH². The respective kernels are (1 + h)³ and 1/(1 − h)³. Here conj means complex conjugation.')
head('What the existing logic work establishes')
p('Logicality starts from the constructed system. Each admitted state has one output carrying the same basis. The produced image equals the domain. One specified proof checker accepts a proof exactly when that checker can verify a certificate of this acceptance.')
p('The proofs use Lean’s logic. Deriving the proof calculus, establishing internal authority and selecting physical evolution or measurements still require further arguments.')
note('The missing implication','Which partial comparisons does the rule itself make possible? Deriving the overlap on page 82 would be a first step toward both returns on the same relation.')
end('ExactReturn.lean, lines 15–29.   •   Compact dual selection, lines 601–614 and 2273–2307.   •   Source guide on page 96.')
# 87
begin('Verification    /    Circumstances','Which contexts are forced in small tables?','The first search flips one cell at a time. The second allows any number to flip.')
head('1. Choose any nonempty set of binary states')
p('Connect states one flip apart. On each connected set, including singletons, test for a missing combination of variable cells, conditional permission and influence on another permission.')
table(['Cells','All sets','Connected','Conditional','Unconditional'],[
tuple(f'{r[k]:,}' for k in ['cells','domains','connected','contextual','free']) for r in data['context_cases']],[55,106,111,119,127],3,10.4,13,10)
p('All three tests agree. If no combination is missing, each variable cell can flip everywhere because all available one-cell edges were included. Each cell is fixed at no, fixed at yes or free. For four cells that gives 3 × 3 × 3 × 3 = 81 choices.')
tiny('The first search includes every subset through four cells. If allowed edges can be omitted, all combinations can occur with a conditional permission, as on page 62.')
head('2. Test the condition on every loss')
table(['Side','Ordered pairs','Retain losses','Path back','Changed with return'],[
tuple(f'{r[k]:,}' for k in ['side','ordered','retained','returnable','changed']) for r in data['loss_cases']],[47,109,108,104,150],2,10.4,13,10)
p('Keep every arrow that meets page 67 in both orientations. Find all paths using only those arrows. Retain the arrows whose targets can reach their sources. At side three, 614 survive. Of those, 512 simply stand still.')
p('The surviving arrows, equal readings and equal visible pairs give identical lists. Every actual change on that list flips at least four cells.')
tiny('Here we used all labelled squares through side three. The proofs on pages 64 and 68–70 have no size bound.')
end('verify.py   /   context_cases, loss_cases, context_examples.   •   Renewal.lean   /   unique_needs_context.')
# 88
begin('Verification    /    Possible readings','How many changes can continue?','Keep all labels and try every ordered pair of binary tables through side three. Include repeated rows, blank rows and stationary moves.')
head('1. Test single moves and all possible continuations')
table(['Side','First pairs','Repeatable','Next choices','Ambiguous','Surviving'],[
tuple(f'{r[k]:,}' for k in ['n','ordered_pairs','repeatable_pairs','continuations','ambiguous_pairs','surviving']) for r in data['flip_checks']],[50,92,93,104,90,89],2,10.7,14)
p('A pair Q, R counts as repeatable if some S gives the same two-answer tests as before. This agrees exactly with SameViews. At side three the 614 pairs include 512 stationary pairs. The 722 possible next choices count triples, including all alternatives for any one pair.')
p('For 18 starting pairs several S work. Retain only those S that allow one more step with the same answers. Exactly one remains per repeatable pair. It agrees with the independently calculated ReadThrough. We also checked the full block criterion on page 60.')
head('2. Allow multiple moves at each state')
p('Each question asks whether one particular cell can flip in a suitable row. Pool all cells that can flip in at least one allowed move. For these tests that set captures all the needed information, even if the cells cannot change together.')
table(['Side','Matching cases','With an actual change','False one-answer pairs','False row-only pairs'],[
tuple(f'{r[k]:,}' for k in ['n','full_tests','with_change','one_answer_false','rows_only_false']) for r in data['flip_checks']],[42,95,126,136,119],2,10.3,13.4,9)
tiny('The first two counts use Q, R and two sets of cells. Require equal tests and that the first set covers every difference between Q and R, so the actual move can be included. All matching cases preserve the views. At side three 618 have different starts.')
tiny('The final two columns use a separate experiment. Look only at moves followed by their reverse. Count ordered pairs that pass a weaker test while their views differ. One test omits the second answer. The other keeps two answers but omits columns.')
end('verify.py   /   flip_checks, reading_examples, nine_views.   •   The nine-point example is separate from these counts.')
# 89
begin('Verification    /    Available changes','What survives the small cases?','Count rules on whole states, then group tables by their views. Keep the names fixed.')
head('1. Require a past and future at each state')
table(['States','Full rules','Fixed destinations','Arrows travel','Unique both ways'],[
tuple(f'{r[k]:,}' for k in ['n','full','literal','arrows','bijective']) for r in data['transport_cases']],[61,87,129,109,132],3,10.5,13,8)
tiny('The last three tests can overlap. For fixed destinations, choose a partition into complete blocks. For arrows that travel under all advances, also choose a permutation of the blocks. Each choice determines just one relation and the equal rows recover the blocks. For uniqueness in both directions, permute the states themselves.')
head('2. Compare every table in each family of views')
table(['Side','Tables','Families','Pairs','Same flips','Replays tested'],[
tuple(f'{r[k]:,}' for k in ['n','tables','families','pairs','equal_masks','quadruples']) for r in data['view_changes']],[51,81,86,76,91,133],3,10.5,13,8)
tiny('Count unordered pairs of distinct starts in one family. “Same flips” counts pairs allowing exactly the same flips. At side four, 805 families have two members, 100 have six, and one has 24. The other 63,302 have just one member.')
tiny('For every ordered quadruple Q, S, R, H in a family, including repeats, compare the three witnesses with equality of the two sets of before and after pairs and with the formula. All three answers agree. Also check closure and recovery. Every changed row or column loses and gains a yes. At least four cells change.')
head('3. Look for false replays')
tiny('Fix Q = R = S and try each other member H. Dropping either overlap first fails at side two. Dropping visibility first fails at side four. These checks isolate the three clauses in this test. They cannot exclude other ways of specifying a change.')
end('verify.py   /   transport_cases, view_changes, check_transfers, witness_tests.   •   Full results in results.json')
# 90
begin('Verification    /    Order of changes','When can we exchange two steps?','On the four cases 00, 01, 10 and 11, let green write the first mark and blue the second. Each has eight possible arrows, including arrows that leave the state fixed.')
head('All pairs of arrow sets')
oc=data['order_checks']
table(['Restriction','Pairs','Paths','Choices','Both'],[
(name,*(f'{oc[key][k]:,}' for k in ('total','paths','forks','stable')))
for name,key in [('None','all'),('Combined rule reproduces','full'),('Both colours available','both_enabled'),('Each colour reversible','undo')]],[191,84,79,86,78],1)
tiny('Each row applies its own restriction. Reproduction requires a predecessor and successor at every state. “Paths” counts systems with identical endpoints available in both orders. “Choices” counts those where any two initial choices can be completed together. A test with no relevant cases passes vacuously.')
tiny('The last column counts stable lists of possible new values. In every individual system this agreed with passing both tests. Under separate reversibility, passing the path test alone sufficed. Page 32 proves both results without a size limit.')
head('The smallest size for two always-changing moves')
table(['Shape','Boards','Pairs of moves','Orders differ','Invertible pairs','Differ'],[
(f"{r['rows']} by {r['cols']}",*(str(r[k]) for k in ('boards','choices','differ','permutations','permutation_differ')))
for r in data['six_cases']],[72,62,111,100,112,61],2,10.4,13.3,9)
tiny('Here every state must have another case in its row and another in its column. With at most six states that leaves at most three occupied rows and columns. We kept all displayed labels and counted each pair of functions once per board. A disagreement at one start suffices. The final column counts disagreements among invertible pairs.')
tiny('The extra-mark example on page 34 was checked at every start. Lean also verified the two native program orders and the geometric result for every admitted state, with both choices of the kernel sign.')
end('verify.py   /   order_checks(), six_cases().   •   Renewal.lean, sections 30 through 34.   •   SelectedDistinction.lean, lines 640–823')
# 91
begin('Verification    /    Reusing parts','What do the smallest cases show?','Test every nonempty board on page 25’s model. Keep names fixed.')
head('Which boards allow all combinations?')
table(['Side','Boards','Connected','All corners close','Both','All crosses'],[
tuple(f'{r[k]:,}' for k in ['n','nonempty','connected','local','both','all_crosses_pass']) for r in data['reuse_cases']],[49,76,98,124,68,103],3,10.55)
p('From one cell, visit all cells linked by shared rows or columns. Separately check whether overlapping rows have identical occupied columns. The two tests together agree with filling every combination, board by board.')
head('How much difference does timing make?')
table(['Ring sizes','Paired start positions','One joint orbit','Separate timing'],[
(f"{r['m']} and {r['n']}",str(r['m']*r['n']),str(r['together']),str(r['separate'])) for r in data['timing'] if (r['m'],r['n']) in [(2,2),(2,3),(4,6),(6,8)]],[98,164,118,138],2)
tiny('For periods one through eight, test every start. Simultaneous motion reaches exactly the pairs with the same difference modulo the greatest common divisor of the periods. Separate moves reach every pair.')
head('What if we take the largest domain?')
dcheck=data['domain_checks']
assert dcheck==dict(combinations=4096,nonempty=361,has_correlated_domain=10)
p('On two labels there are 16 local step relations and four eligibility sets. Choose both independently for each part. Of the resulting 4,096 systems, 361 have a nonempty full domain. Ten allow at least one full domain that omits a combination of its own parts.')
p('All 4,096 largest domains equal the product of the largest local domains. We inspected all 16 joint subsets in every system. For each excluded target we also verified that all full domains avoiding it can be united while still avoiding it.')
end('verify.py   /   reuse_cases(), timing(), domain_checks().   •   Renewal.lean, sections 26 through 29')
# 92
begin('Verification    /    Applicability','Which extra demands force a failure?','These experiments separate the cases a system can form from those it needs as evidence.')
head('Recombine two independently available parts')
p('Start with any nonempty pattern. Reuse first and second parts independently until no new pairs appear.')
table(['Side','Nonempty patterns','Every combination works','A failed combination'],[
tuple(f'{r[k]:,}' for k in ['n','nonempty','all_crosses_pass','failed_cross']) for r in data['reuse_cases']],[52,141,175,150],0)
tiny('The safe patterns are exactly the products of a nonempty set of rows with a nonempty set of columns. For a side of four, each has 15 choices. This gives 225 safe patterns.')
head('Identify a condition by its answers on named cases')
p('Choose any set P of accepted cases and any set M of named cases. Compare P with every strictly larger acceptance set. Can we always exhibit a case in M on which the answers differ?')
table(['Possible cases','Choices of P and M','Expose every expansion'],[
tuple(f'{r[k]:,}' for k in ['n','condition_and_named','identifiable']) for r in data['restrictions'] if r['n'] in (2,4,6)],[132,175,211],1)
tiny('For each case we have four choices of membership in P and M. The only forbidden choice for identification is membership in neither. So three choices per case work. The finite search agrees with the general witness theorem on page 17.')
head('Scope of the proofs')
tiny('Exposing a rival requires a witness. Mere uniqueness yields double negation of membership for a failed case. Decidable membership suffices to remove it, as in these finite tests.')
tiny('For the stored test see FormulaWitness.lean, NativeExecution.lean 142–146 and 185–191 and ReproductiveSatisfaction.lean 150–198. The reversal test uses Symmetry.lean.')
end('verify.py   /   reuse_cases(), restrictions().   •   Renewal.lean, sections 23 through 25.   •   SelectedDistinction.lean, profile_iff onward')
# 93
begin('Verification    /    Recognizing a return','What appears when we add proposals?','We checked every directed table on up to four named candidates, including empty rows. Each table records possible steps. Names and the order of the columns are fixed.')
head('Start everyone in one group')
p('Group candidates by the set of groups they can reach in one step. Repeat until the groups stop changing. The first pass sees only whether a row is empty.')
table(['Names','All tables','Both kinds','Closed','Closed, both kinds','Over two groups'],[
tuple(f'{r[k]:,}' for k in ['n','graphs','mixed','closed','closed_mixed','more_than_two']) for r in data['proposal_records']],[56,74,83,71,120,114],3,10.45,13.8)
tiny('“Both kinds” means empty and nonempty rows occur together. “Closed” means every step lands on a nonempty row. All tables in the last column fail closure.')
head('Check the count without using the grouping algorithm')
p('Choose two of four rows to have steps. There are six ways. To keep the table closed, each nonempty row can reach either of the two or both. That makes 6 × 3 × 3 = 54 closed tables.')
eq('4 + 54 + 1,372 = 1,430 closed tables with both kinds',11.8)
p('The three terms count one, two and three nonempty rows. In all 1,430 tables the first split is the last split. With no empty row there is no split at all. Page 11 proves this for arbitrary carriers. The experiment fixes a comparison. It cannot establish that the datum requires it.')
head('Where the project results enter')
tiny('Core.lean 46–60 and 119–174 distinguish admission, an event and failure. History.lean 54–62 supplies the fourth return. See GlobalReturnSuccessor.lean and IntrinsicPhaseSuccessor.lean for the fields and their update, and KernelOrbit.lean 24–55 for the kernel condition.')
tiny('NativeExecution.lean defines the registers. NativeQuantifiers.lean 86–97 gives the interpretation on prepared states. ReproductiveSatisfaction.lean 22–46 separates event certification from arithmetic truth. The open problem of representing admission appears in internal-authority.md.')
end('verify.py   /   proposal_records().   •   Renewal.lean, sections 19–22.   •   SelectedDistinction.lean, erase_orbit through phase_report.')
# 94
begin('Verification    /    The first no','How many steps must be forbidden?','The two questions below have different answers. The first asks about the ability to continue. The second asks whether a distinction survives.')
head('Can we complete a partial rule?')
p('For every ordered pair, require a yes, require a no or leave it open. We compared the row and column test on page 5 with a direct search through the complete relations.')
table(['States','Partial rules','Can complete','Cannot complete','Only yes or open'],[
tuple(f'{r[k]:,}' for k in ['n','partial','can_complete','cannot_complete','positive_only']) for r in data['partial_patterns']],[65,106,108,117,122],2)
tiny('Every pattern in the last column can be completed. The test is proved for arbitrary carriers. The counts check small instances separately.')
head('Can one question keep both its answers?')
p('Suppose k of n states say yes and the rest say no. Every step across the divide is forbidden in either direction. The total is at least twice the product of the two group sizes.')
eq('2k(n − k) = 2(n − 1) + 2(k − 1)(n − k − 1)',12.4)
p('If both groups are nonempty, the last term is nonnegative. The fewest exclusions occur when one group has a single state and we allow all moves within each group.')
table(['States','Renewing rules','Have a nonconstant stable answer','Fewest exclusions'],[
tuple(f'{r[k]:,}' for k in ['n','renewing','split_invariant','minimum_missing_for_invariant']) for r in data['continuations'][1:]],[66,112,218,122],2)
tiny('A stable question can separate two states exactly when no chain of steps joins them, even allowing steps to be followed backwards. Lean proves this criterion. We checked every division into two groups against it. The numerical bound above is a written counting argument.')
tiny('For page 8 see GlobalReturnSuccessor.lean 264–275, WitnessEvaluation.lean 84–89, AdmissionReflection.lean 96–109 and NativeEquations.lean 93–146, 196–224 in the v2 sources.')
end('Renewal.lean   /   invariant_separates_iff, missing_but_no_stable_test.   •   verify.py   /   partial_patterns(), continuations()')
# 95
begin('Verification    /    The first distinction','What the small histories show','Check every possible pattern of one-step production on up to four labelled states. Keep just those in which each state has at least one predecessor and one successor.')
head('What can one reading accomplish?')
p('Take all the permitted destinations of a state together as its options. Each history belongs to exactly one of the last three columns. Their counts add up to the total in that row.')
table(['States','Total','A shared move','Pairwise overlap only','A disjoint pair'],[
tuple(f'{r[k]:,}' for k in ['n','renewing','common_move','pairwise_but_no_global','disjoint_pair']) for r in data['continuations']],[64,71,120,154,109],2)
p('At three states, 127 patterns have a destination available from every start. In six more, every pair of starts has a common destination but none works for all three. The remaining 132 contain two states that have no common destination.')
p('At every size exactly one pattern gives identical sets of options to all starts. Every state can reach every destination. These counts treat names as given. They do not assign odds to possible worlds or decide which names a system can recognize.')
head('Two separate Lean checks')
table(['Proof source','What was checked'],[
('Renewal.lean','299 proofs using Init. Sections 48–54 add 43. All axiom reports are empty. CasesOnProps explicitly assumes excluded middle where needed.'),
('SelectedDistinction.lean','64 proofs using compiled project modules. Two have no axiom dependencies. The other 62 report propext, Classical.choice and Quot.sound. Page 43 uses 10 of these results.')],[170,348],0,10.6,14.2)
tiny('The second check uses the existing compiled imports. It does not rebuild their dependencies. The source archive includes both proof files, their separate logs, the local guarded runner and a standalone finite checker.')
end('verify.py   /   continuations().   •   Sums of the final three columns and the total count are checked independently.')
# 96
begin('Verification    /    Source guide','What was checked?','The archive includes the standalone Lean proofs, finite checks and their results.')
head('Updates and full domains')
table(['Names','Updates f','Full pairs (f,D)','Stationary pairs','Role pairs (f,d)'],[
tuple(f'{r[k]:,}' for k in ['n','maps','nonempty_domains_paired_with_map','idempotent_cases','role_pairs']) for r in data['finite_actions']],[68,90,116,124,120],None,10,11.7,6)
tiny('Each nonempty D with f(D) = D counts once per labelled update. Stationarity is tested on D. The last column uses the whole set, a surjective f and every possible d in the exchange equation on page 80.')
head('Whole contact tables, up to renaming')
table(['Names','Shapes','Overlap','No common yes','Silent probe','First return'],[
tuple(str(r[k]) for k in ['n','reduced','overlap','no_common','silent','first_return']) for r in data['tables']],[63,68,78,116,97,96],None,10,11.7,6)
tiny('Symmetric tables with one fixed blank and all rows distinct. Filters accumulate left to right. Each final test uses all starting names and all cells. These are complete small tables, with no ambient points. The search gives no bound on arbitrary larger tables or on extensions of a fragment.')
head('Proof and source trail')
tiny('Lean 4.29.1 checked both companion files. Page 95 separates their assumptions. Eight copied declarations and the first return formula match the project after whitespace removal. The manuscript was read for scope.')
tiny('Logicality sources include the no-growth revision, Core.lean 105–143, DRKBridge.lean 29–34, TraceSelfRepresentation.lean 42–58 and lean.md 132–155. See compact-dual-selection.tex for geometry and the observability and thermodynamics notes for physical scope.')
tiny('See sources.json for file digests and verify.py for all sixteen searches and the worked examples.')
end('Research companion   /   Reproduction, comparison and the two return laws   •   End of report')
c.save()
assert page==96 and not warn,warn
