from pathlib import Path
import importlib.util,re
base=Path('output/pdf/lean-review-guide')
def load(name):
 spec=importlib.util.spec_from_file_location(name,base/(name+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
content=load('review_content'); english=load('review_english')

def math(s,n):
 s=s.replace('K_0','K')
 # Sections explicitly fix an argument of this very kernel.
 s=s.replace('k_z',r'K(\cdot,z)').replace('k_w',r'K(\cdot,w)')
 s=s.replace('k_m', 'K_m').replace('k_M','K_M').replace('k_N','K_N')
 if n in (1,3,8):
  s=re.sub(r"(?<![A-Za-z\\])k('?)(?![A-Za-z])",lambda m:"K''" if m[1] else "K'",s)
 else:
  s=s.replace('ck','cK')
  s=re.sub(r'(?<![A-Za-z\\])k(?![A-Za-z])','K',s)
 if n in (1,2,3,4,8):
  # Here t denotes an output state; elsewhere it is a real curve parameter.
  mapping={'t':r"\Sigma'", "t'":r"\Sigma''"}
  if n in (2,4):mapping['p']=r'\Sigma_{-}'
  if n==3:mapping['u']=r"\Sigma''"
  for key in sorted(mapping,key=len,reverse=True):
   s=re.sub(r'(?<![A-Za-z\\])'+re.escape(key)+r"(?![A-Za-z'])",lambda m:mapping[key],s)
 if n!=29:
  s=s.replace('Ts',r'T\Sigma')
  s=re.sub(r'(?<![A-Za-z\\])s(?![A-Za-z])',lambda m:r'\Sigma',s)
 if n in (4,5,6,16,17,20,27,33):
  s=s.replace('DF',r'D\operatorname{next}')
  s=re.sub(r'(?<![A-Za-z\\])F(?![A-Za-z])',lambda m:r'\operatorname{next}',s)
 if n==28:s=s.replace('F_U','U_B').replace('F_{U_',r'\left.U_').replace('n-1}',r'n-1}\right|_B').replace('0}',r'0}\right|_B') if False else s.replace('F_U',r'U_B').replace('F_{U_{n-1}}',r'(U_{n-1})_B').replace('F_{U_0}',r'(U_0)_B')
 return s

def prose(s,n):return re.sub(r'\$([^$]*)\$',lambda m:'$'+math(m[1],n)+'$',s)
for n,c in enumerate(content.CARDS,1):
 for key in ('purpose','inputs','proof','boundary','question'):c[key]=prose(c[key],n)
 c['fol']=math(c['fol'],n)
 english.ENGLISH[n]=[prose(s,n) for s in english.ENGLISH[n]]

# Define the successor once, by extraction from the datum, not as another supplied map.
c=content.CARDS[3]
c['refs'].insert(0,('Closure','successor'))
c['purpose']=r"""The datum owns its successor: $\operatorname{next}(\Sigma)$ is the second component of its actual action. Write $\Sigma'=\operatorname{next}(\Sigma)$ and $\Sigma_n$ for the successive states. No separate evolution function is supplied."""
c['inputs']=r"""An admitted domain, a reproductive branch, and an initial admitted state. The successor helper uses zero outside defined outputs; all statements here concern the admitted branch."""
c['fol']=c['fol'].replace(r'\operatorname{next}(A)=A,\qquad \Sigma_0=\Sigma,\quad \Sigma_{n+1}=\operatorname{next}(\Sigma_n)',r'\operatorname{next}(A)=A,\qquad \Sigma_0=\Sigma,\quad \Sigma_{n+1}=\operatorname{next}(\Sigma_n)')
# The same kernel is now visibly the source of its RKHS, values, and sections.
c=content.CARDS[9]
c['refs']=[('KernelRealization','ofKernel'),('KernelRealization','section_apply'),('KernelRealization','section_inner'),*c['refs']]
c['purpose']=r"""A positive maintained kernel constructs its RKHS $H_K$. Its values and sections are derived views of that same $K$. Hilbert-basis expansion then gives an exact counting-measure integral. The final finite example tests reproduction using weights on the original points."""
c['inputs']=r"""Positivity of $K$ and the analytic background for the RKHS construction. The shared \texttt{KernelRealization} ties the evaluator to the datum. Its \texttt{ofKernel} constructor proves that connection. The counting index $i$ labels basis vectors, not necessarily points of $X$."""
c['fol']=r"""\begin{gathered}
H_K:=\operatorname{RKHS}(K),\qquad\forall z,w\;K(\cdot,z)(w)=K(w,z),\\
\forall z,w\;\langle K(\cdot,z),K(\cdot,w)\rangle=K(z,w),\\
\exists b\;\forall z,w\;K(z,w)=\int\!\langle K(\cdot,z),b_i\rangle\langle b_i,K(\cdot,w)\rangle\,d\#(i),\\
G=\begin{pmatrix}2&1\\1&2\end{pmatrix}\quad\Rightarrow\quad
\forall d_1,d_2\in\mathbb R\;G\operatorname{diag}(d_1,d_2)G\ne G.
\end{gathered}"""
c['proof']=r"""The generated RKHS has kernel $K$ by construction. The section-evaluation and section-inner-product identities follow in the shared realization. Hilbert-basis expansion proves the integral identity; comparing matrix entries proves the finite obstruction."""
english.ENGLISH[10]=[
 r"Construct the Hilbert space from the positive maintained kernel. A section centered at $z$, evaluated at $w$, is exactly the value $K(w,z)$ of that same kernel.",
 r"Comparing the two sections by their Hilbert-space inner product gives exactly the maintained kernel value $K(z,w)$.",
 r"There is a Hilbert basis for which every maintained kernel value equals the displayed integral of section--basis pairings against counting measure.",
 r"For the displayed two-by-two matrix, no pair of real diagonal weights makes multiplication by the weighted matrix reproduce the original matrix."]
# Name the existing shared connection where it is consumed.
content.CARDS[15]['inputs']=content.CARDS[15]['inputs'].replace('maintained-kernel identification with the RKHS','one shared kernel realization')
content.CARDS[15]['boundary']+=r" The realization records the existing maintained-kernel equality once; the action-to-Gram formula remains explicit."
content.CARDS[19]['inputs']=content.CARDS[19]['inputs'].replace('maintained-kernel/Gram identification','the shared kernel realization and actual Gram formula')
# The scalar action uses state notation throughout its local neighborhood.
for key in ('inputs','fol','proof'):
 s=content.CARDS[26][key];s=s.replace('O(x,K,Tx)',r"O(\widetilde\Sigma,K,T\widetilde\Sigma)");content.CARDS[26][key]=s

header='"""Human review cards. Mathematics is a transcription, not another Lean proof."""\n\nCARDS = []\n\ndef card(title, refs, purpose, inputs, fol, proof, boundary, question):\n    CARDS.append(dict(title=title, refs=refs, purpose=purpose, inputs=inputs,\n                      fol=fol, proof=proof, boundary=boundary, question=question))\n\n'
chunks=[]
for c in content.CARDS:
 args=[repr(c['title']),repr(c['refs'])]+['r"""'+c[k]+'"""' for k in ('purpose','inputs','fol','proof','boundary','question')]
 chunks.append('card('+',\n'.join(args)+')\n')
(base/'review_content.py').write_text(header+'\n'.join(chunks))
p=base/'review_english.py';src=p.read_text();start=src.index('ENGLISH = {');end=src.index('def attach_english',start)
text='ENGLISH = {\n'+''.join(str(n)+': [\n'+''.join('    r"'+v+'",\n' for v in vals)+'],\n' for n,vals in english.ENGLISH.items())+'}\n\n\n'
p.write_text(src[:start]+text+src[end:])
print('Updated 35 cards and their English readings with consistent notation.')
