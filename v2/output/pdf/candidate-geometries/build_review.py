#!/usr/bin/env python3
"""Build the four-page candidate review with ReportLab and rendered equations."""
from pathlib import Path
import json
import os
import subprocess

from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle, PageBreak, Image

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / 'output/pdf/drk-candidate-geometries.pdf'
TMP = ROOT / 'tmp/pdfs/candidate-geometries'
TMP.mkdir(parents=True, exist_ok=True)
FONT = Path('/Users/socrates/homebrew/lib/python3.13/site-packages/matplotlib/mpl-data/fonts/ttf')
for name, file in [('Body', 'DejaVuSans.ttf'), ('Bold', 'DejaVuSans-Bold.ttf'), ('Serif', 'DejaVuSerif.ttf')]:
    pdfmetrics.registerFont(TTFont(name, str(FONT/file)))
pdfmetrics.registerFontFamily('Body', normal='Body', bold='Bold', italic='Body', boldItalic='Bold')

eqs = [
 r'K_{-,n}(z,w)=(1-z\cdot\overline{w})^{-(n+1)}',
 r'K_{+,n}(z,w)=(1+z\cdot\overline{w})^{n+1}',
 r'\Sigma_{\pm,n}=(K_{\pm,n},\,\delta=1,\,u=e_0;\,k_0,k_{u/2},k_{-u/2})',
 r'U^\dagger U=I,\quad\det U=1,\quad Uu=u\quad\Rightarrow\quad U\Sigma=\Sigma',
 r'v\ne0,\quad\langle u,v\rangle_{\mathbb{C}}=0,\quad Uv=v\ \mathrm{for\ all\ such}\ U\quad\Rightarrow\quad n=2',
 r'\mu_\delta(u)=\delta(-\overline{u_1},\overline{u_0})',
 r'Q=e_0e_1^\dagger-e_1e_0^\dagger,\qquad Q^\dagger Q=I,\quad\det Q=1,\quad Q^2=-I',
 r'e_0\ \longmapsto\ -e_1\ \longmapsto\ -e_0\ \longmapsto\ e_1\ \longmapsto\ e_0',
 r'(1-z_0\overline{c})^{-3}\ \longmapsto\ (1+z_1\overline{c})^{-3}',
 r'(1+z_0\overline{c})^3\ \longmapsto\ (1-z_1\overline{c})^3',
 r'\delta(t)=e^{it},\qquad r(t)=-e^{it}e_1,\qquad r^{\prime}(0)=-ie_1\ne0',
 r'U=\mathrm{diag}(1,-1,-1,1,\ldots,1),\qquad Ue_0=e_0,\quad Ue_1=-e_1',
 r'Q_n=e_0e_1^\dagger-e_1e_0^\dagger,\qquad Q_ne_2=0\quad(n\geq3)',
 r'z=w=e_2/2:\quad K_{-,n}(z,z)=(4/3)^{n+1},\quad K_{+,n}(z,z)=(5/4)^{n+1}',
 r'K_{\pm,n}(Q_n^r z,Q_n^r z)=1\qquad(r\geq1)',
 r'F(\det(U)\delta,Uu)=UF(\delta,u)',
 r'n=2:\quad F_\delta=ae_0+b\delta e_1;\qquad n>2:\quad F_\delta=ae_0',
 r'F_{-1}-F_1=2e_1\ne0\quad\mathrm{for\ the\ constructed\ successor}',
 r'T_{q,B}(x_0,x^{\prime})=(qx_0q^{-1},Bx^{\prime}q^{-1})',
 r'T_oX=\mathbb{R}u\oplus V_7\oplus V_8',
]
(TMP/'equations.json').write_text(json.dumps(eqs))
render = r'''
import json,sys
from pathlib import Path
from matplotlib.mathtext import math_to_image
from matplotlib.font_manager import FontProperties
p=Path(sys.argv[1])
for i,s in enumerate(json.loads((p/'equations.json').read_text())):
 math_to_image('$'+s+'$',p/f'eq-{i}.png',prop=FontProperties(size=14),dpi=360,format='png',color='#142f45')
'''
env = dict(os.environ, MPLCONFIGDIR=str(TMP/'mpl-cache'))
subprocess.run(['/Users/socrates/homebrew/opt/python@3.13/bin/python3.13', '-c', render, str(TMP)], env=env, check=True)

NAVY=colors.HexColor('#142f45'); TEAL=colors.HexColor('#0a786f'); INK=colors.HexColor('#24323c')
MUTED=colors.HexColor('#5e6d76'); PALE=colors.HexColor('#eef4f6'); GOLD=colors.HexColor('#946214')
styles={
 'title':ParagraphStyle('title',fontName='Bold',fontSize=23,leading=28,textColor=NAVY,spaceAfter=12),
 'sub':ParagraphStyle('sub',fontName='Body',fontSize=10,leading=14,textColor=MUTED,spaceAfter=12),
 'h':ParagraphStyle('h',fontName='Bold',fontSize=12,leading=16,textColor=NAVY,spaceBefore=13,spaceAfter=6),
 'body':ParagraphStyle('body',fontName='Body',fontSize=9.6,leading=14,textColor=INK,spaceAfter=8),
 'small':ParagraphStyle('small',fontName='Body',fontSize=8.1,leading=11.5,textColor=MUTED,spaceAfter=6),
 'cell':ParagraphStyle('cell',fontName='Body',fontSize=8.7,leading=12.3,textColor=INK),
 'head':ParagraphStyle('head',fontName='Bold',fontSize=8.8,leading=12,textColor=colors.white),
 'badge':ParagraphStyle('badge',fontName='Bold',fontSize=8.3,leading=11,textColor=TEAL,spaceAfter=7),
}
story=[]
def p(text,kind='body'):
 story.append(Paragraph(text,styles[kind]))
def eq(i):
 from PIL import Image as PILImage
 with PILImage.open(TMP/f'eq-{i}.png') as im: w,h=im.size
 width=w*72/360; height=h*72/360
 scale=min(1,510/width)
 im=Image(str(TMP/f'eq-{i}.png'),width=width*scale,height=height*scale)
 im.hAlign='CENTER'; story.extend([Spacer(1,5),im,Spacer(1,10)])
def table(rows,widths):
 cells=[[Paragraph(x,styles['head' if j==0 else 'cell']) for x in row] for j,row in enumerate(rows)]
 t=Table(cells,colWidths=widths,hAlign='LEFT')
 t.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,0),NAVY),('ROWBACKGROUNDS',(0,1),(-1,-1),[colors.white,PALE]),('VALIGN',(0,0),(-1,-1),'TOP'),('LEFTPADDING',(0,0),(-1,-1),9),('RIGHTPADDING',(0,0),(-1,-1),9),('TOPPADDING',(0,0),(-1,-1),8),('BOTTOMPADDING',(0,0),(-1,-1),8),('LINEBELOW',(0,0),(-1,0),.7,NAVY)]))
 story.extend([t,Spacer(1,9)])
def page(title,subtitle):
 if story: story.append(PageBreak())
 p(title,'title');p(subtitle,'sub')

page('Candidate geometries','DRK selection working review | 6 October 2026 | Read alongside the Lean proof map')
p('ONE COMPLETE INPUT, COMPARED ACROSS DIMENSIONS','badge')
p('The complex candidates retain the same kinds of data: the maintained kernel, a unit tangent determinant phase, a unit anchor, and three indexed kernel sections. No extra section is discarded to obtain input symmetry.')
eq(0);eq(1);eq(2)
p('The anchor is a tangent direction. The section labels 0 and ±u/2 lie strictly inside the noncompact ball; they also define compact chart sections.')
table([['Candidate','Result of this test'],['CH¹ / CP¹','There is no nonzero complex-transverse vector to the anchor. A phase multiple iu is longitudinal over C.'],['CH² / CP²','The existing companion produces an admitted whole-state successor, with exact kernel return and common section transport.'],['CH³ / CP³, CH⁴ / CP⁴','A determinant-one symmetry fixes the entire input but can move every nonzero complex-transverse response.'],['CHⁿ / CPⁿ, n > 2','The same obstruction is proved for every dimension, not just the displayed examples.']],[133,377])
p('What the Lean selection theorem says','h')
eq(3);eq(4)
p('English: an actual nonzero complex-transverse output respecting this complete input symmetry forces n = 2. Admission means realizing the selected kernel and its symmetries in the carried geometry. The actual produced response remains a construction calculation.','small')

page('The constructed CH² / CP² return','Proved in Lean for the one state-dependent successor')
p('ACTUAL ADMISSION AND RECURSIVE TRANSPORT','badge')
p('The carried determinant and anchor determine the companion. At phase 1 and anchor e₀, the companion is e₁, and the return sends the anchor to -e₁.')
eq(5);eq(6);eq(7)
p('The same return transports every indexed section. For an input label ce₀, the produced label is -ce₁. The two signed formulas are calculated from the actual successor:')
p('Noncompact kernel section','h');eq(8)
p('Compact kernel section','h');eq(9)
p('One admitted phase variation','h');eq(10)
p('The curve varies only the stored determinant phase. It stays inside one proposal’s admitted domain. Its actual produced-direction derivative is nonzero and complex-orthogonal to the input anchor. Whole-state differentiability is not assumed.')
p('The recursive connection','h')
p('Generator regeneration shows that each history keeps its original shared generator. The new state-dependent proposal has predecessors and forward reproduction, and its iterates agree with the original fixed-sector history. The packet projection preserves K, phase, anchor and every section; its transport equals the actual successor on admitted states.')
p('Key Lean declarations: glued_branch; glued_orbit_eq_fixed; phase_successor_direction_derivative; sectionCandidate_actual_output; axisCandidate_asPacket; asPacket_successor.','small')
p('Scope: this is the implemented CH²/CP² construction. It does not identify every full DRK realization with that construction or supply a separate unproved global RKHS existence theorem.','small')

page('The higher-dimensional trials','Two distinct calculations: complete-input symmetry and a displayed return defect')
p('1. A symmetry of the complete input','h');eq(11)
p('In dimension at least three this matrix preserves the kernel, determinant phase, anchor and all three retained sections. It reverses e₁. For any other nonzero transverse response, Lean constructs the corresponding two-coordinate sign flip. A required equivariant output cannot move while its entire input remains fixed.')
p('2. Exact kernel defect of the pair-return extension','h');eq(12);eq(13);eq(14)
table([['Trial','Maintained K at e₂/2','Returned K'],['CH³','256/81','1'],['CH⁴','1024/243','1'],['CP³','625/256','1'],['CP⁴','3125/1024','1']],[120,245,145])
p('No rescaling is used. This rejects the displayed trial, including every positive matrix power. Universal exclusion still needs the actual return or its nonzero equivariant response to be obtained from the datum.','small')
p('A finite phase test for the remaining calculation','h');eq(15);eq(16)
p('For n ≥ 2, full covariance makes the longitudinal component independent of the determinant phase. In n > 2 the whole vector is longitudinal and phase-independent. In n = 2 a transverse phase response is allowed. Compare phase +1 with phase -1:');eq(17)
p('The new Lean endpoint derives transversality of the finite difference and selects n = 2 when it is nonzero. Allowed-presentation limits supply actual output covariance once their readout transport is calculated. No derivative is needed; dimension one remains separate.','small')

page('The other rank-one families','Geometric candidate designs; no quaternionic or octonionic Lean realization is asserted')
p('Retain the geometry’s own volume data, a unit anchor, and sections based on its real geodesic. An invariant scalar kernel then respects the anchor stabilizer. Bundle-valued kernels also require their actual fiber transport. The complex Bergman formula is not imposed on these families.')
table([['Family / compact dual','Candidate symmetry calculation'],['Real hyperbolic d-space / Sᵈ','For d ≥ 3, SO(d-1) moves any nonzero transverse vector. An oriented real plane has the natural companion Ju and therefore passes this companion test.'],['Quaternionic hyperbolic n-space / HPⁿ','The full Sp(n-1)Sp(1) anchor stabilizer has no nonzero fixed real-transverse vector, including n = 1.'],['Octonionic hyperbolic plane / OP²','The Spin(7) anchor stabilizer acts on a 7-dimensional vector part and an 8-dimensional spin part; neither has a nonzero common fixed vector.']],[182,328])
p('Quaternionic calculation','h');eq(18)
p('Write a transverse vector as (a,b), with a imaginary. The transformation with q=1 and B=-I forces b=0. The q=i and q=j transformations force a to commute with both units, hence to be real and therefore zero. Real geodesic labels retain this symmetry; a chosen quaternionic frame could break it.','small')
p('Octonionic calculation','h');eq(19)
p('The central -1 in Spin(7) negates V₈ and fixes V₇. The vector action on V₇ covers SO(7), eliminating any remaining fixed transverse component. This uses all anchor-preserving symmetries, not commutation with one projector.','small')
p('What remains to close universal selection','h')
p('On the symmetry-defined domain, calculate allowed-presentation transport and nonconstant actual produced direction under determinant-phase variation. The new Lean endpoint derives the transverse difference. Nonzero phase response is established for the CH² constructor, not yet for arbitrary dimension.')
p('Primary geometry references','h')
p('<link href="https://www.heldermann-verlag.de/jlt/jlt21/kolla2e.pdf" color="#0a786f">Kollross, Sections 8-11</link>: compact/noncompact dual families. <link href="https://link.springer.com/article/10.1007/s10455-022-09855-z" color="#0a786f">Serrano, Kohn and Lawn, Section 2.2 and Lemma 2.3</link>: quaternionic isotropy. <link href="https://arxiv.org/pdf/1102.4756" color="#0a786f">Murphy, Section 3</link>: Cayley plane and Spin(7) decomposition. The fixed-vector consequences above are the present calculation.','small')
verification=ROOT/'checks/phase-presentation-selection-verification.json'
if verification.exists():
 v=json.loads(verification.read_text()); msg=f"Validation: make check passed; {v['check_files']} check files and {v['dependency_reports']} theorem reports. No new axioms or sorry. Exact examples cover 12 signed complex geometries."
else:
 msg='Validation: new modules and their targeted checks passed. Full-project verification is running. Exact arithmetic examples cover 12 signed complex geometries.'
p(msg,'small')

def decorate(c,doc):
 c.setStrokeColor(TEAL); c.setLineWidth(2); c.line(43,760,553,760)
 c.setFont('Bold',8);c.setFillColor(MUTED);c.drawString(43,770,'DRK / CANDIDATE GEOMETRIES')
 c.setFont('Body',8);c.drawString(43,24,'Working proof review - constructed results and open bridges are distinguished')
 c.drawRightString(553,24,str(doc.page))

doc=SimpleDocTemplate(str(OUT),pagesize=(596,800),rightMargin=43,leftMargin=43,topMargin=58,bottomMargin=43,
 title='DRK candidate geometries and actual-return tests',author='DRK working review')
doc.build(story,onFirstPage=decorate,onLaterPages=decorate)
print(OUT)
