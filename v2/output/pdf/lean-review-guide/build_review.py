"""Build a traceable PDF review from the active Lean source snapshot."""
from pathlib import Path
import csv
import hashlib
import io
import json
import re
import subprocess
import zipfile

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from review_content import CARDS
from review_english import attach_english

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TMP = ROOT / 'tmp/pdfs/lean-review-guide'
OUT = ROOT / 'output/pdf/drk-lean-step-by-step-review.pdf'
TMP.mkdir(parents=True, exist_ok=True)
attach_english(CARDS)
roles = json.loads((ROOT / 'docs/lean-review-roles.json').read_text())
role_declarations = {d['id']: d for d in roles['declarations']}
for step, card in enumerate(CARDS, 1):
    rule = roles['steps'][str(step)]
    card['review_role'] = rule['role']
    card['role_reason'] = rule['reason']
    row_roles = rule.get('logic_roles', [rule['role']] * len(card['logic_lines']))
    assert len(row_roles) == len(card['logic_lines'])
    for row, role in zip(card['logic_lines'], row_roles):
        row['review_role'] = role

def strip_comments(s):
    # Preserve offsets and line numbers, including nested Lean block comments.
    out, i, depth, string = [], 0, 0, False
    while i < len(s):
        if depth:
            if s[i:i+2] == '/-':
                depth += 1; out.extend('  '); i += 2
            elif s[i:i+2] == '-/':
                depth -= 1; out.extend('  '); i += 2
            else:
                out.append('\n' if s[i] == '\n' else ' '); i += 1
        elif not string and s[i:i+2] == '/-':
            depth = 1; out.extend('  '); i += 2
        elif not string and s[i:i+2] == '--':
            j = s.find('\n', i)
            if j == -1: j = len(s)
            out.extend(' ' * (j-i)); i = j
        else:
            if s[i] == '"' and (i == 0 or s[i-1] != '\\'): string = not string
            out.append(s[i]); i += 1
    return ''.join(out)

active = {}
def visit(path):
    if path in active: return
    data = path.read_text()
    active[path] = data
    for module in re.findall(r'^import\s+(Drk[\w.]*)', strip_comments(data), re.M):
        visit(ROOT / (module.replace('.', '/') + '.lean'))
visit(ROOT / 'Drk.lean')

proof_validation = json.loads((HERE / 'proof-validation.json').read_text())
active_hashes = {str(p.relative_to(ROOT)): hashlib.sha256(s.encode()).hexdigest()
                 for p, s in sorted(active.items())}
if active_hashes != proof_validation['source_hashes']:
    raise ValueError('Current Lean sources differ from the recorded proof validation')

decls = []
pattern = re.compile(r'^[ \t]*(?:(?:@\[[^\]]*\]|noncomputable|private|protected|unsafe|partial)\s+)*(def|theorem|lemma|structure|inductive|abbrev|instance|axiom)\s+([^\s:({\[]+)', re.M)
by_module = {}
for path, data in sorted(active.items()):
    stripped = strip_comments(data)
    for m in pattern.finditer(stripped):
        name = m.group(2)
        if name in ('where', ':='): continue
        decls.append(dict(path=str(path.relative_to(ROOT)), module=path.stem,
                          kind=m.group(1), name=name, line=data[:m.start()].count('\n')+1))
    by_module[path.stem] = path

for declaration in decls:
    role = role_declarations[declaration['module'] + '.' + declaration['name']]
    if role['line'] != declaration['line']:
        raise ValueError('Source/role line mismatch: ' + role['id'])
    declaration['review_role'] = role['role']
    declaration['formal_status'] = role['formal_status']
    declaration['library_use'] = role['use_status']

for i, c in enumerate(CARDS, 1):
    c['step'] = i
    c['sources'] = []
    for module, name in c['refs']:
        matches = [d for d in decls if d['module'] == module and d['name'] == name]
        if len(matches) != 1:
            raise ValueError(f'Cannot uniquely resolve {module}.{name}: {matches}')
        c['sources'].append(matches[0])

leafs = [p for p in active if p.stem not in ('Drk','DistinguishedReproducingKernel','NoFreeParameters')]
coverage = {p.stem: [c['step'] for c in CARDS if any(r[0] == p.stem for r in c['refs'])] for p in leafs}
if any(not v for v in coverage.values()):
    raise ValueError(f'Uncovered module: {coverage}')

inventory = io.StringIO()
w = csv.DictWriter(inventory, fieldnames=['path','module','kind','name','line','review_role','formal_status','library_use'], delimiter='\t')
w.writeheader(); w.writerows(decls)
(HERE / 'declaration-index.tsv').write_text(inventory.getvalue())
(HERE / 'review-index.json').write_text(json.dumps(CARDS, indent=2))
manifest = {
    'date': '2026-09-30', 'scope': 'Active transitive local imports of Drk.lean',
    'root': str(ROOT), 'review_steps': len(CARDS), 'implementation_modules': len(leafs),
    'named_declarations_indexed': len(decls),
    'paired_logic_lines': sum(len(c['logic_lines']) for c in CARDS),
    'review_revision': 'All active declarations and review steps labelled by argument role',
    'proof_validation_reused': False,
    'source_hashes': active_hashes,
    'coverage': coverage,
    'review_role_counts': roles['counts'],
    'role_index_sha256': hashlib.sha256((ROOT / 'docs/lean-review-roles.json').read_bytes()).hexdigest(),
}
for name in ['lean-review-roles.json', 'lean-review-roles.tsv', 'lean-review-role-spec.json']:
    (HERE / name).write_bytes((ROOT / 'docs' / name).read_bytes())
(HERE / 'source-manifest.json').write_text(json.dumps(manifest, indent=2))
with zipfile.ZipFile(HERE / 'lean-source-snapshot.zip', 'w', zipfile.ZIP_DEFLATED) as z:
    for p, s in sorted(active.items()): z.writestr(str(p.relative_to(ROOT)), s)
    for p in [ROOT/'lean-toolchain', ROOT/'lakefile.lean', ROOT/'lake-manifest.json', ROOT/'scripts/check_lean_axioms.py']:
        z.write(p, str(p.relative_to(ROOT)))
    for p in sorted((ROOT/'checks').glob('*.lean')): z.write(p, str(p.relative_to(ROOT)))

audit = (HERE / 'axiom-audit.txt').read_text()
reports = re.findall(r'examples passed; (\d+) (?:declaration|theorem) reports checked', audit)
if len(reports) != proof_validation['audit']['check_files'] or sum(map(int, reports)) != proof_validation['audit']['axiom_reports']:
    raise ValueError('Audit summary does not match completed proof validation')
audit_summary = f'All {len(reports)} check files passed, with {sum(map(int, reports))} declaration axiom reports checked.'
logic_count = sum(len(c['logic_lines']) for c in CARDS)

def esc(t):
    return ''.join({'\\':r'\textbackslash{}','&':r'\&','%':r'\%','$':r'\$','#':r'\#','_':r'\_','{':r'\{','}':r'\}','~':r'\textasciitilde{}','^':r'\textasciicircum{}'}.get(ch,ch) for ch in t)

ROLE_COLORS = {'MAIN': 'roleMain', 'BRIDGE': 'roleBridge', 'SUPPORT': 'roleSupport',
               'ALTERNATIVE': 'roleAlternative', 'DIAGNOSTIC': 'roleDiagnostic', 'OPEN TARGET': 'roleOpen'}
def badge(role):
    return r'\rolelabel{' + ROLE_COLORS[role] + '}{' + role + '}'

PREAMBLE = r'''\documentclass[11pt,letterpaper]{article}
\usepackage[margin=0.78in,top=0.76in,bottom=0.72in]{geometry}
\usepackage[T1]{fontenc}
\usepackage{newtxtext,newtxmath,mathtools}
\usepackage{microtype,xcolor,booktabs,longtable,array,enumitem,fancyhdr,hyperref,adjustbox,needspace}
\definecolor{ink}{HTML}{203341}
\definecolor{teal}{HTML}{196D72}
\definecolor{muted}{HTML}{53616B}
\definecolor{roleMain}{HTML}{196D72}
\definecolor{roleBridge}{HTML}{315E8F}
\definecolor{roleSupport}{HTML}{646C74}
\definecolor{roleAlternative}{HTML}{836138}
\definecolor{roleDiagnostic}{HTML}{805370}
\definecolor{roleOpen}{HTML}{A14949}
\newcommand{\rolelabel}[2]{{\sffamily\bfseries\scriptsize\color{#1}#2}}
\hypersetup{colorlinks=true,urlcolor=teal,linkcolor=teal,pdftitle={DRK Lean: a step-by-step review},pdfauthor={DRK / FPL v2 review}}
\pagestyle{fancy}\fancyhf{}
\fancyhead[L]{\sffamily\footnotesize\color{muted}DRK / FPL v2\quad|\quad LEAN REVIEW}
\fancyhead[R]{\sffamily\footnotesize\color{muted}30 SEPTEMBER 2026}
\fancyfoot[L]{\sffamily\footnotesize\color{muted}Working review\quad\textbullet\quad Not yet reviewed together}
\fancyfoot[R]{\sffamily\footnotesize\thepage}
\renewcommand{\headrulewidth}{0.3pt}\renewcommand{\footrulewidth}{0pt}
\setlength{\headheight}{14pt}\setlength{\parindent}{0pt}\setlength{\parskip}{4pt}
\setlength{\emergencystretch}{2em}
\widowpenalty=10000\clubpenalty=10000
\setlist[itemize]{leftmargin=16pt,itemsep=4pt,topsep=3pt}
\newcommand{\labeltext}[1]{\par\Needspace{3\baselineskip}\vspace{3pt}{\sffamily\bfseries\small\color{teal}#1}\par\vspace{-2pt}}
\newcommand{\pagetitle}[1]{{\sffamily\bfseries\LARGE\color{ink}#1}\par\vspace{8pt}}
\newcommand{\fol}[1]{\par\vspace{1pt}{\centering\begin{adjustbox}{max width=\linewidth}$\displaystyle #1$\end{adjustbox}\par}\vspace{1pt}}
\newcommand{\refcode}[1]{{\footnotesize\ttfamily\color{muted}\nolinkurl{#1}}}
\newenvironment{logicpair}[2]{\par\vspace{2pt}\noindent\begin{minipage}{\linewidth}\setlength{\parskip}{3pt}
  {\sffamily\bfseries\footnotesize\color{teal}FOL #1}\hfill #2\par}
  {\end{minipage}\par\vspace{1pt}}
\begin{document}\color{ink}\setcounter{page}{2}
'''

parts = [PREAMBLE, r'''\pagetitle{How we will review this}
This document follows the current active v2 Lean development from the datum to the proposed CH$^2$ selection chain. Each numbered step explains one function, definition, theorem, or closely related group. The source references identify exactly where to inspect the code.

\labeltext{Read each page in this order}
\begin{enumerate}[leftmargin=19pt,itemsep=6pt]
\item \textbf{Purpose:} what the declaration contributes to the mathematical argument.
\item \textbf{Inputs:} objects, hypotheses, and relevant analytic setting already available at that point.
\item \textbf{Logic and English:} each numbered line of the logical statement is immediately followed by its matching English reading. Read continuation lines together.
\item \textbf{Why it follows:} the proof idea rather than a tactic-by-tactic translation.
\item \textbf{Connection to review:} which identification or scope issue matters when composing proofs.
\item \textbf{Discussion:} one question to resolve before moving on.
\end{enumerate}

\labeltext{What counts as established}
The C7 contradiction is a proved theorem and is presented as such. Its assumptions, the choice of response and absorber, and the later identification with a generated complex line are written separately. The newer route does not require an inherited finite-channel assumption.

A Lean \texttt{def} introduces an object or predicate. A structure field of type \texttt{Prop} is supplied evidence when an instance is constructed. A theorem checks an implication from its entire signature and ambient typeclass context. Proving the implication does not by itself construct all of its inputs from the datum.

\labeltext{Scope}
''', rf'''There are {len(CARDS)} review steps covering all {len(leafs)} implementation modules in the local import closure of \texttt{{Drk.lean}}. Related helper declarations are grouped; this is not a separate prose entry for every declaration. The embedded inventory indexes {len(decls)} named declarations, and the source snapshot preserves exact signatures and proofs.\par
''', r'''
The archived algebraic library, sibling \texttt{v2-claude}, parent FPL developments, and standalone experiment companions are outside this active-build review. Their results are not silently imported into this proof chain.

\labeltext{Review agreement}
All steps are awaiting our joint review. For each, we can record: accepted meaning; correction needed; supplied assumption to replace; existing bridge to connect; or supporting result to keep off the main path. The notation and shared interfaces have been consolidated; no step is marked accepted by this editorial revision.

This edition labels every active named Lean declaration, every review step, and every FOL line by its role in the argument. Step 05 is explicitly supporting machinery. All 37 step numbers and all existing FOL/English pairs are retained. The new role index distinguishes actual compiled uses from bridges merely available for later connection. No theorem, hypothesis or proof has been changed.
Each formula stays on the same page as its English reading. Longer steps continue with the same step number in the page header.
\clearpage
\pagetitle{Notation and first-order reading}
Lean uses dependent type theory. These pages give a \textbf{many-sorted first-order transcription} of the main statements, not a machine-checked translation into a separate logic. Functions, operators, subspaces, curves, and presentation systems are objects in appropriate sorts. Application and membership are relations or functions of that language.

\begin{tabular}{@{}p{0.20\linewidth}p{0.75\linewidth}@{}}
\toprule
Symbol & Meaning\\\midrule
$K$ & The one maintained kernel carried by the whole state.\\
$K(z,w)$ & That kernel evaluated at two points.\\
$K(\cdot,z)$ & That same kernel with its second argument fixed; a section in $H$.\\
$\Sigma,\ \Sigma',\ \Sigma_n$ & A whole state, its actual successor, and its successive iterates.\\
$\operatorname{next}$ & The successor extracted from the datum's action; $\Sigma'=\operatorname{next}(\Sigma)$.\\
$A(\Sigma)$ & The existing admission predicate: \texttt{D.admitted} applied to $\Sigma$.\\
$O(\Sigma,K',\Sigma')$ & The action returns $(K',\Sigma')$ at $\Sigma$; reproduction requires $K'=K$.\\
$C(K,\Sigma)$ & The realization's proper-carriage relation.\\
$R(\Sigma,\Sigma')$ & Exact kernel return, defined once in Step 01.\\
$H,\ X$ & The Hilbert space of sections and the evaluation-point space.\\
$V,\ L$ & The admitted boundary response and its absorber.\\
$T,\ Q,\ U(t)$ & A return operator, its generator, and a preserving flow.\\
$M_n$ & Derivative transport along the actual states $\Sigma_n$.\\
$\operatorname{Ret},\Delta$ & Exact Gram kernel return and its evaluated defect.\\
$\operatorname{SC},\ \mathbb C_Q$ & Scalar conclusions (Step 15) and their induced complex action.\\
\bottomrule
\end{tabular}

\labeltext{One object, several operations}
The datum owns $K$ and the action. Lean's \texttt{KernelRealization} connects their evaluator to the RKHS once; values and sections are derived from that connection. Its \texttt{ofKernel} constructor proves the connection when $H$ is constructed from the positive maintained kernel. For an externally supplied RKHS, the existing equality remains an explicit realization input.

The relation $O(\Sigma,K',\Sigma')$ spells out an output of the same partial action written $T_K(\Sigma)=(K',\Sigma')$ in the paper's notation. Exact reproduction requires its first component to be $K$. Proper carriage means that $K$ exists inside the whole state as a proper substructure. Steps 26--28 describe the kernel symmetry acting on its carried geometry. The successor remains admitted and properly carries $K$; neither $\Sigma^{\prime}=\Sigma$ nor $\Sigma^{\prime}\ne\Sigma$ is imposed.

The update is \texttt{ClosureProposal.successor}, extracted from the same action. Derivatives use the name $\operatorname{next}$ because they concern the update function; $\Sigma'$ names its output. The prime names the returned state, which may differ from the input. Same-input output uniqueness is a separate property of the functional action (Step 03).

\clearpage\pagetitle{How to read the FOL lines}
All free object parameters are universally quantified under the stated inputs. A displayed $P\Rightarrow Q$ says that those inputs and $P$ imply $Q$. Definitions use $=$ or $\leftrightarrow$. Restricted quantifiers abbreviate ordinary first-order quantifiers: $\forall v\in V\;P(v)$ means $\forall v\;(v\in V\Rightarrow P(v))$.

Read $\forall$ as ``for every,'' $\exists$ as ``there exists,'' $\land$ as ``and,'' $\lor$ as ``or,'' $\neg$ as ``not,'' $\Rightarrow$ as ``implies,'' and $\leftrightarrow$ as ``if and only if.'' An English reading shares the inputs and quantifier scope of its formula. A line beginning with ``and'' or completing an implication continues the preceding line; it is not a separate assertion.

$\exists!v\;P(v)$ abbreviates $\exists v\,[P(v)\land\forall w(P(w)\Rightarrow w=v)]$. Set equality abbreviates equality of membership for every element. Indexed finite conjunctions such as C1--C7 abbreviate seven ordinary conjuncts. Natural numbers form an object sort for recursive statements.

Differentiation, integration, convergence, dimensions, isometry, and covering are named mathematical relations or operations, interpreted by their Lean/mathlib definitions. We do not reaxiomatize all of analysis on each page. $\operatorname{Near}_0$ denotes an eventual neighborhood property; it is shorthand for the corresponding neighborhood and membership relations.

\textbf{Keep the object fixed.} A theorem about $\mathbb R[Q]$ counts operators. A theorem about $V$ counts response vectors. A theorem about $X$ concerns spatial points. An identification between these objects must be a stated map or theorem.
\clearpage
\pagetitle{Review route}
The order below follows dependencies rather than file order. Start at Step 01; each step has its own discussion question.
\begingroup\small\setlength{\parskip}{4pt}
''']

role_page = r'\clearpage\pagetitle{Role labels and reading route}' + '\n'
role_page += r"The labels describe each item's job in this argument. They do not replace its Inputs block or certify that the full datum has supplied those inputs." + "\n"
for role, meaning in roles['legend'].items():
    role_page += r'\par\vspace{5pt}' + badge(role) + r'\par ' + esc(meaning) + '\n'
role_page += r'''\labeltext{A shorter first pass}
Read Steps 01--04 for the datum and actual state recursion; 12--15 for the return invariant and Euler algebra; 18--19 for C7 and its contradiction; and 23 for the conditional dimension consequence. Then read Step 34 to inspect the complete selection target. Step 11 is the fixed-measure normalization branch.

Steps 07 and 16 show how the current proof obtains balance and scalar conclusions along the actual history. Step 05 supports that differentiated-history route. Its details can be deferred until needed; ordinary state recursion already appears in Step 04.

\labeltext{Actual use versus available connection}
The role index records references in compiled declaration types and proof bodies. Importing a module is not counted as calling its theorems. A BRIDGE can be proved yet remain uninstantiated by a later result. A theorem with no library callers can still be a useful exported result; that fact alone is not permission to delete it.

\labeltext{Complete coverage}
'''
role_page += esc(f"All {len(decls)} indexed declarations across {len(leafs)} implementation modules have matching source comments and role-index entries. Anonymous instances and section setup are SUPPORT at module level. The JSON/TSV attachments give exact source locations and consumers.") + '\n'
legend_insertions = 0
for piece_index, piece in enumerate(parts):
    parts[piece_index], inserted = re.subn(
        r'\\clearpage\s*\\pagetitle\{Notation and first-order reading\}',
        lambda _: role_page + r'\clearpage\pagetitle{Notation and first-order reading}',
        piece)
    legend_insertions += inserted
assert legend_insertions == 1

groups = [(1,8,'Datum, actual states, and analytic evaluation'),
          (9,17,'Phase, fixed measure, return invariant, and conjunction'),
          (18,24,'C7 contradiction, absorber identification, and dimension'),
          (25,28,'Geometry and the existing covering bridges'),
          (29,34,'Supporting tests, alternative routes, and the selection target'),
          (35,37,'New connections: tangent algebra, internal kernel, metric and measure')]
for lo,hi,label in groups:
    parts.append(r'\labeltext{'+label+r'}\vspace{-2pt}'+'\n')
    for c in CARDS[lo-1:hi]:
        parts.append(f"\\hyperref[step:{c['step']}]{{\\textbf{{{c['step']:02d}}} \\quad {esc(c['title'])}}}\\hfill {badge(c['review_role'])}\\;\\pageref{{step:{c['step']}}}\\par\\vspace{{-3pt}}\n")
parts.append(r'\endgroup\clearpage'+'\n')

for c in CARDS:
    i=c['step']
    parts.extend([f'\\fancyhead[R]{{\\sffamily\\footnotesize\\color{{muted}}STEP {i:02d} / {len(CARDS)} \\quad {c["review_role"]}}}\n',
                  f'\\phantomsection\\label{{step:{i}}}\\pdfbookmark[1]{{Step {i:02d}: {esc(c["title"])}}}{{bookmark:{i}}}\n',
                  f'{{\\sffamily\\bfseries\\small\\color{{teal}}STEP {i:02d} \\quad / \\quad {len(CARDS)}}}\\hfill {badge(c["review_role"])}\\par\n',
                  r'\pagetitle{'+esc(c['title'])+'}\n'])
    for s in c['sources']:
        parts.append(r'\refcode{'+s['module']+'.'+s['name']+'} '+r'{\footnotesize\color{muted}(line '+str(s['line'])+r')} '+badge(s['review_role'])+r'\par\vspace{-5pt}'+'\n')
    parts.append(r'\vspace{4pt}\labeltext{Purpose}'+c['purpose']+'\n')
    parts.append(r'\labeltext{Inputs}'+c['inputs']+'\n')
    parts.append(r'\labeltext{Logical statement, line by line}'+'\n')
    for line_number, line in enumerate(c['logic_lines'], 1):
        if i in (17, 35, 36, 37) and line_number == 4:
            parts.append(r'\clearpage\labeltext{Logical statement, continued}'+'\n')
        parts.append(r'\begin{logicpair}{'+line['label']+'}{'+badge(line['review_role'])+'}\n'+r'\fol{'+line['math']+'}\n'+
                     r'\textbf{English.} '+line['english']+'\n'+r'\end{logicpair}'+'\n')
    parts.append(r'\labeltext{Why it follows}'+c['proof']+'\n')
    parts.append(r'\labeltext{Connection to review}'+c['boundary']+'\n')
    parts.append(r'\labeltext{Discussion}'+c['question']+'\n')
    parts.append(r'\clearpage'+'\n')

parts.append(r'''\fancyhead[R]{\sffamily\footnotesize\color{muted}30 SEPTEMBER 2026}
\pagetitle{Verification and source scope}
\labeltext{Checked in this review}
This edition adds role comments to every indexed active Lean declaration and matching labels throughout the review. Removing those added comment lines recovers the preceding Lean source byte for byte. A fresh full \texttt{make check} validates the labelled sources with warnings treated as errors. Compiled declaration references separately verify the recorded consumers; editorial roles do not change proof status.

'''+esc(audit_summary)+r'''
The audit compiles the example/check files with warnings treated as errors and checks the printed dependencies against the existing allowlist: \texttt{propext}, \texttt{Classical.choice}, and \texttt{Quot.sound}. It rejects \texttt{sorryAx} and unexpected named axioms in the audited theorem reports.

An axiom report is not a premise audit. Theorems with explicit hypotheses can pass this check correctly. The preceding review pages inspect the hypotheses and how conclusions are connected, in addition to compilation.

\labeltext{What is embedded in this PDF}
\begin{itemize}
\item \texttt{lean-source-snapshot.zip}: the active local Lean sources, toolchain/configuration, and check sources at generation time.
\item \texttt{source-manifest.json}: SHA-256 hashes of the active sources and the module-to-review-step map.
\item \texttt{declaration-index.tsv}: names, kinds, files, and lines for the indexed declarations.
\item \texttt{review-index.json}: review text with resolved source references.
\item \texttt{axiom-audit.txt}: the completed proof audit for this Lean revision.
\item \texttt{proof-validation.json}: source hashes and provenance of the completed full build and full audit.
\item \texttt{lean-review-roles.json}, \texttt{lean-review-roles.tsv}, and \texttt{lean-review-role-spec.json}: roles, reasons, compiled consumers, and the classification rules.
\end{itemize}
These attachments can be opened in a PDF reader that supports attachments. The same supporting files are retained beside the document builder under \texttt{output/pdf/lean-review-guide/}.

\labeltext{Source navigation}
All source paths on the following pages are relative to:
\begin{quote}\small\nolinkurl{/Users/socrates/projects/physics/fpl/v2}\end{quote}
The review cards give module, declaration, and original line number. The coverage index resolves each module to its path. Line numbers refer to this snapshot and may move after later edits.

\labeltext{What changed}
The main route is separated from support, bridges, alternative routes, diagnostics and open targets. Step 05 is labelled SUPPORT; its actual use by the recursive balance/conjunction proof is recorded. The special two-term transport wrapper has no named library consumer. This does not make the underlying recursive-variation machinery unused.

All 137 existing FOL/English pairs are retained. A role label describes the use of a line in the argument, not a new premise. The current C7 contradiction remains a proved result; primitive response identification, geometric realization and the complete selection target retain their explicit scope.
\clearpage
\pagetitle{Module coverage: DRK}
''')
for prefix in ['DistinguishedReproducingKernel','NoFreeParameters']:
    if prefix == 'NoFreeParameters':
        parts.append(r'\clearpage\pagetitle{Module coverage: FPL}'+'\n')
    parts.append(r'{\small\nolinkurl{Drk/Papers/'+prefix+r'/}}\par'+'\n')
    parts.append(r'\begin{longtable}{@{}p{0.53\linewidth}p{0.39\linewidth}@{}}\toprule Module file & Review steps\\\midrule\endhead'+'\n')
    for p in sorted(leafs):
        if p.parent.name != prefix: continue
        parts.append(esc(p.name)+' & '+', '.join(f'{n:02d}' for n in coverage[p.stem])+r'\\[4pt]'+'\n')
    parts.append(r'\bottomrule\end{longtable}'+'\n')
    parts.append(r'\labeltext{How to use this index}The numbered steps summarize the major declarations and group related helpers. The embedded declaration index lists the remaining named declarations in each file, and the source snapshot supplies their exact signatures and bodies.'+'\n')
parts.append(r'\end{document}')
tex=''.join(parts)
tex=re.sub(r'\\texttt\{([^{}]+)\}', lambda m:r'\texttt{'+m.group(1).replace('_',r'\_')+'}',tex)
(HERE/'review.tex').write_text(tex)

for n in range(2):
    run=subprocess.run(['/Library/TeX/texbin/pdflatex','-interaction=nonstopmode','-halt-on-error',
                        '-output-directory='+str(TMP), str(HERE/'review.tex')],
                       text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (TMP/f'latex-pass-{n+1}.txt').write_text(run.stdout)
    if run.returncode: raise RuntimeError(run.stdout[-7000:])

for name,fn in [('ReviewSerif','Times New Roman.ttf'),('ReviewBold','Times New Roman Bold.ttf'),
                ('ReviewSans','Arial.ttf'),('ReviewSansBold','Arial Bold.ttf')]:
    pdfmetrics.registerFont(TTFont(name,'/System/Library/Fonts/Supplemental/'+fn))
pdfmetrics.registerFontFamily('ReviewSerif',normal='ReviewSerif',bold='ReviewBold',italic='ReviewSerif',boldItalic='ReviewBold')
ink,teal,muted=map(HexColor,['#203341','#196D72','#53616B'])
c=canvas.Canvas(str(TMP/'cover.pdf'),pagesize=(612,792))
c.setTitle('DRK Lean: a step-by-step review')
c.setFillColor(teal);c.setFont('ReviewSansBold',10);c.drawString(56,737,'DRK / FPL v2')
c.setFillColor(muted);c.setFont('ReviewSans',9);c.drawRightString(556,737,'ARGUMENT ROLES  |  30 SEPTEMBER 2026')
c.setStrokeColor(teal);c.setLineWidth(1.2);c.line(56,722,556,722)
def para(t,y,size=12,leading=17,font='ReviewSerif',color=ink):
    p=Paragraph(t,ParagraphStyle('p',fontName=font,fontSize=size,leading=leading,textColor=color))
    _,h=p.wrap(500,700);p.drawOn(c,56,y-h);return y-h
y=para('DRK Lean:<br/>a step-by-step review',682,32,38,'ReviewBold')
y=para('Each line of formal logic, its English meaning,<br/>and its place in the selection argument.',y-23,15,21,color=muted)
y=para('A document for working through the proof together',y-40,11,15,'ReviewSansBold',teal)
y=para(f'{len(CARDS)} numbered review steps contain {logic_count} logic lines. Each line is followed immediately by its English reading, alongside explicit inputs, source references, and a discussion question.',y-12)
y=para('The route begins with proper carriage and exact recursive reproduction. It continues through the return invariant and Euler algebra, the established C7 contradiction, boundary dimension, and the recent geometry and covering bridges.',y-12)
y=para('Every step and FOL line is labelled MAIN, BRIDGE, SUPPORT, ALTERNATIVE, DIAGNOSTIC or OPEN TARGET. The matching Lean labels and dependency index show which material supports a result and which connections remain to be made.',y-12)
y-=27
c.setFillColor(HexColor('#EFF5F5'));c.rect(56,y-91,500,91,fill=1,stroke=0)
c.setFillColor(teal);c.rect(56,y-91,3,91,fill=1,stroke=0)
p=Paragraph('<b>Start with Step 01.</b><br/>Agree on the meaning of the datum before using it to evaluate the later bridges. One maintained kernel and one actual state history run through the review. No item has been marked accepted.',ParagraphStyle('box',fontName='ReviewSerif',fontSize=11.5,leading=16,textColor=ink))
_,h=p.wrap(469,85);p.drawOn(c,71,y-15-h)
c.setStrokeColor(HexColor('#D8E1E3'));c.line(56,112,556,112)
para(f'Active v2 source snapshot: {len(leafs)} implementation modules.<br/>Compiled Lean sources and axiom audit; embedded declaration inventory and source archive.',99,9.5,13,color=muted)
c.showPage();c.save()

writer=PdfWriter()
writer.clone_document_from_reader(PdfReader(TMP/'review.pdf'))
writer.insert_page(PdfReader(TMP/'cover.pdf').pages[0],0)
for name in ['source-manifest.json','declaration-index.tsv','review-index.json','lean-source-snapshot.zip','proof-validation.json','lean-review-roles.json','lean-review-roles.tsv','lean-review-role-spec.json']:
    writer.add_attachment(name,(HERE/name).read_bytes())
writer.add_attachment('axiom-audit.txt',(HERE/'axiom-audit.txt').read_bytes())
writer.add_metadata({'/Title':'DRK Lean: a step-by-step review','/Author':'DRK / FPL v2',
                     '/Subject':'Exact kernel return with an evolving whole state; line-by-line English and checked Lean connections; 2026-09-30'})
writer.write(OUT)
print(json.dumps({'output':str(OUT),'pages':len(PdfReader(OUT).pages),'steps':len(CARDS),
                  'modules':len(leafs),'declarations':len(decls),'audit':audit_summary},indent=2))
