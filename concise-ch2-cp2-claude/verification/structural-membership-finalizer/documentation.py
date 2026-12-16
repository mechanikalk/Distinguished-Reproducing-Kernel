"""Exact, bounded documentation changes for the structural-membership checkpoint."""
from checkpoint_common import R, need

STRUCTURAL = '''
`ConstructiveCompleteness` now constructs accepted structural Trace proof trees
for exactly the inherited closed recognized fragment, from its existing truth
hypothesis. All seven supported cases, arbitrary bounded rows and binder guards
are retained; finite child lists are built by induction. This is a semantic
completeness metatheorem, not total proof search or completeness for all formulas.
Its ten owned theorems have measured axiom sets: one empty, six using `propext`
and `Quot.sound`, and three using the standard three axioms.

`SolutionMembership` now derives source admission and the exact stored formula
packet directly from its constructive raw checker. The original `ProofMember`
definition and all fourteen previous owned declaration types and universes are
preserved. Arbitrary accepted codes retain the same source, valuation, formula,
reproduction requirement and full history. Supported-fragment existence uses the
direct completeness theorem and constructive encoder. Seventeen separate routes
check this construction and the retained compatibility/history interfaces. The
module has eighteen owned declarations: seventeen retain the standard three
axioms and the generated valuation matcher has an empty axiom set. No claim of
axiom-free completeness, whole geometry or elimination of Lean/Nat is made.

Current evidence is preserved in
`verification/integration-structural-completeness.json` and
`verification/integration-structural-membership.json`. Previous manifests retain
their original proof-body claims with explicit current-successor links.
'''
RADIAL = '''
`RadialLogReadouts` proves the complete radial contrast pair (CDI1255–1268)
and radial geodesic readouts (CDI1280–1299) from the actual cubic/inverse-cubic
kernel and its positive diagonal square-root normalization. The two signed
contrast formulas and two logarithmic radius formulas are counted as four
components; the existing rho-coordinate identities and actual isometric radial
curves supply supporting evidence. Compact affine points and the exact
noncompact open ball include the origin; nonzero radial overlap is proved.
The compact radial distance is explicitly doubled relative to CDI300–310.
These two whole assertions have no whole-formula internal certificate.

The all-pairs assertion CDI1220–1233 remains open: a compact off-diagonal
kernel can vanish, so its ordinary-logarithm clause needs a nonzero-overlap
guard. Totalized `Real.log 0` does not discharge that source domain. The
independently printed Riemannian tensor/path-length identification, whole
Hamiltonian identity, scalar/module foundations and internal geometric
certification remain separate. See
`verification/integration-radial-log-readouts.json` and
`verification/integration-radial-log-source-scope.md`.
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

    old_consumer = '''Twelve semantic consumers continue to use the direct soundness chain, including
actual `ProofMember` soundness. Their source files are unchanged in this
checkpoint; the earlier 436-type preservation result remains historical
evidence. The current numeric audit checks five soundness, seven inverse, two
interface and twelve consumer routes, alongside ten direct witness routes.
Lean/Nat, Mathlib-using imports, legacy compatibility, supported completeness,
geometric semantics and full internal geometric certification remain separate.'''
    new_consumer = '''The twelve semantic consumer routes continue to use the direct soundness
chain, including actual `ProofMember` soundness. `SolutionMembership` now uses
the direct structural admission and completeness bridges described below; its
original public types and membership definition are preserved. The earlier
436-type preservation result remains historical evidence. The numeric audit
still checks five soundness, seven inverse, two interface and twelve consumer
routes, alongside ten direct witness routes. Lean/Nat, Mathlib-using imports,
axioms retained by semantic completeness, geometric semantics and whole internal
geometric certification remain separate.'''
    old_radial = '''undoubled local-distance convention. The earlier radial/log-kernel assertion,
independent Riemannian tensor/path-length comparison, Hamiltonian identity and
whole-geometric internal certification remain open. Evidence is preserved in
`verification/integration-radial-moment.json`.'''
    new_radial = '''undoubled local-distance convention. The earlier radial/log-kernel assertions
are now supplied by `RadialLogReadouts` below. Independent Riemannian
tensor/path-length comparison, the Hamiltonian identity and whole-geometric
internal certification remain open. Evidence for the moment statement is in
`verification/integration-radial-moment.json`.'''
    shared = [('All 73 historical staging records', 'All 76 historical staging records'),
              (old_radial, new_radial)]
    edit('README.md', [
        ('2,585', f"{counts['public_theorems']:,}"),
        ('3,836', f"{counts['owned_declarations']:,}"),
        ('2,733', f"{counts['owned_theorems']:,}"),
        ('5,839', f"{r['import_report']['module_count']:,}"),
        ('4,199', f"{r['dependency_summary']['reachable_local_theorems']:,}"),
        ('198 local modules', f"{r['dependency_summary']['reachable_local_modules']} local modules"),
        ('122 certificate-route and 176 construction-route', f"{counts['certificate_routes']} certificate-route and {counts['construction_routes']} construction-route"),
        ('has three definition-route checks and five unconditional equivalence checks.',
         'has three definition-route checks and five unconditional equivalence checks,\nplus seventeen direct structural completeness/membership routes.'),
        ('Thirty of the 198', 'Thirty-two of the 198'),
        ('twenty-eight CDI assertions', 'thirty CDI assertions'),
        ('30 whole mappings and 127 component records', '32 whole mappings and 131 component records'),
        ('The 73 historical drafts', 'The 76 historical drafts'),
        (old_consumer, new_consumer), *shared], STRUCTURAL + RADIAL)
    edit('docs/foundations-audit.md', [
        ('5,839', f"{r['import_report']['module_count']:,}"),
        ('compatibility, supported completeness and external scalar foundations remain\nfurther obligations.',
         'compatibility, axioms retained by direct supported completeness, and external\nscalar foundations remain further obligations.'),
        (old_consumer, new_consumer), *shared], STRUCTURAL + RADIAL)
    edit('docs/concise-obligations.md', [
        ('thirty full checked assertion mappings', 'thirty-two full checked assertion mappings'),
        ('The remaining dependencies of supported completeness, Lean/Nat and geometric\nsemantics are not eliminated by these reductions.',
         'Direct supported completeness is now proved for the structural checker; its\nmeasured semantic axioms, Lean/Nat and geometric foundations remain.'),
        (old_radial, new_radial)], STRUCTURAL + RADIAL)
    edit('docs/compact-dual-source-ledger.md', [
        ('Twenty-eight exact CDI assertions', 'Thirty exact CDI assertions'),
        ('remaining 166 CDI assertions', 'remaining 164 CDI assertions'),
        ('Verification update: twenty-eight CDI assertions', 'Verification update: thirty CDI assertions'),
        ('giving thirty proved named assertions.', 'giving thirty-two proved named assertions.'),
        ('all 30 whole mappings, 127 component records', 'all 32 whole mappings, 131 component records'),
        (old_radial, new_radial)], RADIAL)
    edit('docs/next-algebraic-mappings.md', [
        ('includes reduction of legacy compatibility, supported completeness and scalar/module foundations;',
         'includes reduction of legacy compatibility, the axioms of direct supported completeness, and scalar/module foundations;'),
        (old_consumer, new_consumer), *shared], STRUCTURAL + RADIAL)
    return result
