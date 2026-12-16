"""Bounded additive checkpoint prose; all report totals are read from fresh evidence."""
from checkpoint_common import R, need

SCOPE_FRAME = '''
`ConstructiveScope` supplies list-based free-register data and the exact inherited
Trace-fragment recognizer. All 35 owned core declarations have empty axiom sets;
the seven executable definitions include the original accepted and rejected
syntax shapes and binder capture guards. `ConstructiveScopeBridge` proves
unconditional agreement with the existing Finset/recognizer interfaces and
retains their measured axiom dependencies. The existing completeness,
`SolutionMembership`, raw-code checker and proof language are unchanged. This
is not an additional Mathlib-free foundation module, all-language completeness,
or removal of bounded semantic double negation. Evidence is in
`verification/integration-constructive-scope.json`.

`FrameCompletionExtension` constructs the previously supplied identification
for the explicit transverse vector-calibrated families `O,X,r,O+X+r` and
`O,X,t,O+X+t`, with `r₂ ≠ 0` and `t₂ ≠ 0`. Its map fixes every number-line vector
and sends `r` to `t`. Literal addition, negation, subtraction, multiplication
and external Nat-indexed finite-power recipes retain validity of every node;
their outputs agree projectively. The general `FrameCompletion` theorem still
retains its supplied-map premise. Arbitrarily rescaled projective calibrations,
Hermitian isometry, ball closure and elimination of the complex field/module
substrate are separate. Evidence is in
`verification/integration-frame-completion-extension.json`.
'''

BISECTOR = '''
`BisectorDescent.projective_descent` proves the complete signed bisector descent
assertion CDI3995–3998, with one source-clause component. The literal signed
Hermitian polynomial acquires the proved positive common factor under three
independent nonzero representative scales. Its zero locus is an actual set of
projective rays depending only on both focus rays and the test ray. The original
nonnull focus domain is retained; test points need only be nonzero, so isotropic
test rays and zero off-diagonal pairings remain allowed. Equal-pair-modulus
characterization, unitary covariance and metric interpretation are separate
assertions. Whole internal `ProofMember` certification remains not-certified.
Evidence and exact scope are in `verification/integration-bisector-descent.json`
and `verification/integration-bisector-descent-source-scope.md`.

The current source checker validates 33 whole named assertions, 134 component
records and three separately checked corrections. The unqualified all-pairs
ordinary-log assertion remains open with its two non-log components; its domain
clarification is not a refutation of totalized `Real.log`. All 84 historical
staging records have integrated successors; their raw bytes remain preserved.
'''

def changes(c):
    r, counts = c['report'], c['counts']
    result = {}
    def edit(name, replacements=(), append=''):
        p = R / name
        text = p.read_text()
        for before, after in replacements:
            need(before in text, 'Documentation anchor missing: ' + name + ': ' + before[:100])
            text = text.replace(before, after)
        result[p] = text + append

    totals = [('32 whole assertions, 133 component records', '33 whole assertions, 134 component records')]
    stages = [('All 80 historical staging records', 'All 84 historical staging records')]
    edit('README.md', [
        ('2,661', f"{counts['public_theorems']:,}"),
        ('3,928', f"{counts['owned_declarations']:,}"),
        ('2,812', f"{counts['owned_theorems']:,}"),
        ('5,844', f"{r['import_report']['module_count']:,}"),
        ('4,261', f"{r['dependency_summary']['reachable_local_theorems']:,}"),
        ('203 local modules', f"{r['dependency_summary']['reachable_local_modules']} local modules"),
        ('122 certificate-route and 198 construction-route', f"{counts['certificate_routes']} certificate-route and {counts['construction_routes']} construction-route"),
        ('The construction audit includes fifteen domain/frame routes.',
         'The construction audit retains fifteen domain/frame routes and adds twelve\nframe-extension/bisector routes. A separate eighteen-route group includes those\ntwelve and six constructive-scope routes.'),
        ('Thirty-two of the 198 named manuscript assertions', 'Thirty-three of the 198 named manuscript assertions'),
        ('thirty CDI assertions and two FPL assertions', 'thirty-one CDI assertions and two FPL assertions'),
        ('32 whole mappings, 133 component records', '33 whole mappings, 134 component records'),
        ('The 80 historical drafts', 'The 84 historical drafts'), *stages, *totals], SCOPE_FRAME + BISECTOR)
    edit('docs/foundations-audit.md', [
        ('5,844', f"{r['import_report']['module_count']:,}"), *stages, *totals], SCOPE_FRAME + BISECTOR)
    edit('docs/concise-obligations.md', [
        ('with thirty-two full checked assertion mappings', 'with thirty-three full checked assertion mappings')], append=SCOPE_FRAME + BISECTOR)
    edit('docs/compact-dual-source-ledger.md', [
        ('Verification update: thirty CDI assertions', 'Verification update: thirty-one CDI assertions'),
        ('giving thirty-two proved named assertions', 'giving thirty-three proved named assertions'),
        ('all 32 whole mappings, 133 component records', 'all 33 whole mappings, 134 component records'), *totals], BISECTOR)
    edit('docs/next-algebraic-mappings.md', [*stages, *totals], SCOPE_FRAME + BISECTOR)
    return result
