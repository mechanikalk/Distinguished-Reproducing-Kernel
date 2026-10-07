from pathlib import Path
p=Path('output/pdf/lean-review-guide/build_review.py')
s=p.read_text()
s=s.replace('attach_english(CARDS)\n','''attach_english(CARDS)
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
''')
s=s.replace("for i, c in enumerate(CARDS, 1):\n    c['step']", """for declaration in decls:
    role = role_declarations[declaration['module'] + '.' + declaration['name']]
    if role['line'] != declaration['line']:
        raise ValueError('Source/role line mismatch: ' + role['id'])
    declaration['review_role'] = role['role']
    declaration['formal_status'] = role['formal_status']
    declaration['library_use'] = role['use_status']

for i, c in enumerate(CARDS, 1):
    c['step']""")
s=s.replace("fieldnames=['path','module','kind','name','line']", "fieldnames=['path','module','kind','name','line','review_role','formal_status','library_use']")
s=s.replace("'review_revision': 'Step 37 connects exact kernel return, whole-state metric and a fixed measure'", "'review_revision': 'All active declarations and review steps labelled by argument role'")
s=s.replace("'coverage': coverage,", "'coverage': coverage,\n    'review_role_counts': roles['counts'],\n    'role_index_sha256': hashlib.sha256((ROOT / 'docs/lean-review-roles.json').read_bytes()).hexdigest(),")
s=s.replace("(HERE / 'source-manifest.json').write_text", """for name in ['lean-review-roles.json', 'lean-review-roles.tsv', 'lean-review-role-spec.json']:
    (HERE / name).write_bytes((ROOT / 'docs' / name).read_bytes())
(HERE / 'source-manifest.json').write_text""")
marker="PREAMBLE = r'''"
s=s.replace(marker,"""ROLE_COLORS = {'MAIN': 'roleMain', 'BRIDGE': 'roleBridge', 'SUPPORT': 'roleSupport',
               'ALTERNATIVE': 'roleAlternative', 'DIAGNOSTIC': 'roleDiagnostic', 'OPEN TARGET': 'roleOpen'}
def badge(role):
    return r'\\rolelabel{' + ROLE_COLORS[role] + '}{' + role + '}'

PREAMBLE = r'''""")
s=s.replace(r'\definecolor{muted}{HTML}{53616B}',r'''\definecolor{muted}{HTML}{53616B}
\definecolor{roleMain}{HTML}{196D72}
\definecolor{roleBridge}{HTML}{315E8F}
\definecolor{roleSupport}{HTML}{646C74}
\definecolor{roleAlternative}{HTML}{836138}
\definecolor{roleDiagnostic}{HTML}{805370}
\definecolor{roleOpen}{HTML}{A14949}
\newcommand{\rolelabel}[2]{{\sffamily\bfseries\scriptsize\color{#1}#2}}''')
s=s.replace(r'\newenvironment{logicpair}[1]',r'\newenvironment{logicpair}[2]')
s=s.replace(r'FOL #1}\par}',r'FOL #1}\hfill #2\par}')
s=s.replace('This edition adds Step 37: exact comparisons of the same kernel preserve the whole admitted-state metric and a fixed kernel-weighted measure at every actual return. Measure preservation is proved, while the section/action and metric realization formulas remain explicit. The intended manuscript measure still needs to be identified with this prescription. Steps 01--36 retain their numbering and the earlier derived-regularity connection.', 'This edition labels every active named Lean declaration, every review step, and every FOL line by its role in the argument. Step 05 is explicitly supporting machinery. All 37 step numbers and all existing FOL/English pairs are retained. The new role index distinguishes actual compiled uses from bridges merely available for later connection. No theorem, hypothesis or proof has been changed.')
# Insert the role legend before the notation page, without renumbering steps.
marker="groups = [(1,8,'Datum, actual states, and analytic evaluation'),"
legend="""role_page = r'\\clearpage\\pagetitle{Role labels and reading route}' + '\\n'
role_page += r'The labels describe each item\'s job in this argument. They do not replace its Inputs block or certify that the full datum has supplied those inputs.' + '\\n'
for role, meaning in roles['legend'].items():
    role_page += r'\\par\\vspace{5pt}' + badge(role) + r'\\par ' + esc(meaning) + '\\n'
role_page += r'''\\labeltext{A shorter first pass}
Read Steps 01--04 for the datum and actual state recursion; 12--15 for the return invariant and Euler algebra; 18--19 for C7 and its contradiction; and 23 for the conditional dimension consequence. Then read Step 34 to inspect the complete selection target. Step 11 is the fixed-measure normalization branch.

Steps 07 and 16 show how the current proof obtains balance and scalar conclusions along the actual history. Step 05 supports that differentiated-history route. Its details can be deferred until needed; ordinary state recursion already appears in Step 04.

\\labeltext{Actual use versus available connection}
The role index records references in compiled declaration types and proof bodies. Importing a module is not counted as calling its theorems. A BRIDGE can be proved yet remain uninstantiated by a later result. A theorem with no library callers can still be a useful exported result; that fact alone is not permission to delete it.

\\labeltext{Complete coverage}
'''
role_page += esc(f"All {len(decls)} indexed declarations across {len(leafs)} implementation modules have matching source comments and role-index entries. Anonymous instances and section setup are SUPPORT at module level. The JSON/TSV attachments give exact source locations and consumers.") + '\\n'
for piece_index, piece in enumerate(parts):
    parts[piece_index] = piece.replace(r'\\clearpage\\pagetitle{Notation and first-order reading}', role_page + r'\\clearpage\\pagetitle{Notation and first-order reading}')

"""
s=s.replace(marker,legend+marker)
s=s.replace("f\"\\\\hyperref[step:{c['step']}]{{\\\\textbf{{{c['step']:02d}}} \\\\quad {esc(c['title'])}}}\\\\hfill\\\\pageref{{step:{c['step']}}}\\\\par\\\\vspace{{-3pt}}\\n\"", "f\"\\\\hyperref[step:{c['step']}]{{\\\\textbf{{{c['step']:02d}}} \\\\quad {esc(c['title'])}}}\\\\hfill {badge(c['review_role'])}\\\\;\\\\pageref{{step:{c['step']}}}\\\\par\\\\vspace{{-3pt}}\\n\"")
s=s.replace("STEP {i:02d} / {len(CARDS)}}}\\n'", "STEP {i:02d} / {len(CARDS)} \\\\quad {c['review_role']}}}\\n'")
s=s.replace("f'{{\\\\sffamily\\\\bfseries\\\\small\\\\color{{teal}}STEP {i:02d} \\\\quad / \\\\quad {len(CARDS)}}}\\\\par\\n'", "f'{{\\\\sffamily\\\\bfseries\\\\small\\\\color{{teal}}STEP {i:02d} \\\\quad / \\\\quad {len(CARDS)}}}\\\\hfill {badge(c[\"review_role\"])}\\\\par\\n'")
s=s.replace("str(s['line'])+r')}\\par\\vspace{-5pt}'", "str(s['line'])+r')} '+badge(s['review_role'])+r'\\par\\vspace{-5pt}'")
s=s.replace("r'\\begin{logicpair}{'+line['label']+'}\\n'", "r'\\begin{logicpair}{'+line['label']+'}{'+badge(line['review_role'])+'}\\n'")
start=s.index('This edition includes ten new theorems in')
end=s.index("\n\n'''+esc(audit_summary)",start)
s=s[:start]+r'''This edition adds role comments to every indexed active Lean declaration and matching labels throughout the review. Removing those added comment lines recovers the preceding Lean source byte for byte. A fresh full \texttt{make check} validates the labelled sources with warnings treated as errors. Compiled declaration references separately verify the recorded consumers; editorial roles do not change proof status.'''+s[end:]
s=s.replace(r'\item \texttt{proof-validation.json}: source hashes and provenance of the completed full build and full audit.',r'''\item \texttt{proof-validation.json}: source hashes and provenance of the completed full build and full audit.
\item \texttt{lean-review-roles.json}, \texttt{lean-review-roles.tsv}, and \texttt{lean-review-role-spec.json}: roles, reasons, compiled consumers, and the classification rules.''')
start=s.index('Step 37 adds exact comparison, metric and measure preservation')
end=s.index('\\clearpage\n\\pagetitle{Module coverage: DRK}',start)
s=s[:start]+r'''The main route is separated from support, bridges, alternative routes, diagnostics and open targets. Step 05 is labelled SUPPORT; its actual use by the recursive balance/conjunction proof is recorded. The special two-term transport wrapper has no named library consumer. This does not make the underlying recursive-variation machinery unused.

All 137 existing FOL/English pairs are retained. A role label describes the use of a line in the argument, not a new premise. The current C7 contradiction remains a proved result; primitive response identification, geometric realization and the complete selection target retain their explicit scope.
'''+s[end:]
s=s.replace('KERNEL, METRIC, MEASURE  |  30 SEPTEMBER 2026','ARGUMENT ROLES  |  30 SEPTEMBER 2026')
s=s.replace('The new final review step connects exact kernel return to preservation of the whole-state metric and a fixed measure. It keeps the remaining measure identification explicit and allows the state to evolve.', 'Every step and FOL line is labelled MAIN, BRIDGE, SUPPORT, ALTERNATIVE, DIAGNOSTIC or OPEN TARGET. The matching Lean labels and dependency index show which material supports a result and which connections remain to be made.')
s=s.replace("'lean-source-snapshot.zip','proof-validation.json']", "'lean-source-snapshot.zip','proof-validation.json','lean-review-roles.json','lean-review-roles.tsv','lean-review-role-spec.json']")
p.write_text(s)
p=Path('output/pdf/lean-review-guide/review_content.py')
s=p.read_text().replace("card('Existing bridges discharge actual-action geometry inputs',", "card('Bridges from a verified actual-action formula',")
s=s.replace('The derivative of the actual update transports that direction into an admitted direction at the successor.', 'The derivative of the actual update transports that direction into an admitted direction at the successor. This is supporting machinery for Steps 06, 07 and 16; ordinary state recursion is already established in Step 04.')
p.write_text(s)
