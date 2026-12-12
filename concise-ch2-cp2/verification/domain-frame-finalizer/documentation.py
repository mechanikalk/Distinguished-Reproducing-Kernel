"""Bounded documentation updates for the domain/frame checkpoint; fresh counts only."""
from checkpoint_common import R, need

CHILD_FRAME = '''
The finite-list helper `ConstructiveCompleteness.children_from_derivations`
now has an empty axiom set. It retains arbitrary start/count and the same
existential child derivations. All ten old owned types, universes and kinds and
nine other proof bodies are preserved. This reduces one helper from `propext`
and `Quot.sound` to no axioms; it does not make full semantic completeness
axiom-free. Its exact successor evidence is
`verification/integration-empty-completeness-children.json`. Older manifests
retain their historical proof and axiom claims with append-only successor links.

`FrameCompletion` proves projective output invariance for the literal addition,
negation, subtraction, multiplication and externally Nat-indexed finite-power
recipes. It retains a supplied complex-linear equivalence fixing each vector
on the number line, the same line inputs, and validity of every incidence node.
The output incidence follows from the actual final meet. Existence of an
identification between arbitrary completions, field reconstruction, Hermitian
isometry and hyperbolic-ball closure are not asserted. The complex field/module
and projective-incidence foundations remain; this is not a whole internal
geometric certificate. Evidence is in
`verification/integration-frame-completion.json`.
'''

KERNEL_EVIDENCE = '''
`KernelModulus.source_modulus_pair` supplies exactly the two non-logarithmic
formulas in CDI 1223 and 1225. `LogarithmDomain` and the guarded logarithmic theorem
provide separate domain-clarification evidence for CDI1229–1231: on physical
faces both log arguments are positive exactly when the off-diagonal signed
pairing is nonzero; the noncompact Ball supplies that condition automatically.
The physical compact pair `(1,0),(-1,0)` has zero overlap. This is not a refutation
of an equality using totalized `Real.log 0`, and no unstated extended-real
logarithm convention is supplied. The whole assertion remains open with two
proved components and no internal certificate. Current source totals are
32 whole assertions, 133 component records and three separately checked
correction records. Evidence is preserved in
`verification/integration-kernel-modulus.json` and
`verification/integration-kernel-modulus-source-scope.md`.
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

    old_histogram = '''Its ten owned theorems have measured axiom sets: one empty, six using `propext`
and `Quot.sound`, and three using the standard three axioms.'''
    new_histogram = '''Its ten owned theorems have measured axiom sets: two empty, five using `propext`
and `Quot.sound`, and three using the standard three axioms.'''
    old_all_pairs = '''The all-pairs assertion CDI1220–1233 remains open: a compact off-diagonal
kernel can vanish, so its ordinary-logarithm clause needs a nonzero-overlap
guard. Totalized `Real.log 0` does not discharge that source domain. The'''
    new_all_pairs = '''The whole all-pairs assertion CDI1220–1233 remains open. `KernelModulus` now
proves both non-log formulas on the full physical domains, including compact
zero overlap. `LogarithmDomain` proves the exact ordinary-log domain, and the
logarithmic equality is proved with that guard, automatic on the noncompact
Ball. This is a separate domain clarification; totalized `Real.log 0` is not
used to refute or silently discharge the source wording. The'''
    shared = [('All 76 historical staging records', 'All 80 historical staging records'),
              (old_histogram, new_histogram), (old_all_pairs, new_all_pairs)]
    edit('README.md', [
        ('2,620', f"{counts['public_theorems']:,}"),
        ('3,876', f"{counts['owned_declarations']:,}"),
        ('2,768', f"{counts['owned_theorems']:,}"),
        ('5,841', f"{r['import_report']['module_count']:,}"),
        ('4,217', f"{r['dependency_summary']['reachable_local_theorems']:,}"),
        ('200 local modules', f"{r['dependency_summary']['reachable_local_modules']} local modules"),
        ('122 certificate-route and 183 construction-route', f"{counts['certificate_routes']} certificate-route and {counts['construction_routes']} construction-route"),
        ('plus seventeen direct structural completeness/membership routes.',
         'plus seventeen direct structural completeness/membership routes.\nThe construction audit includes fifteen domain/frame routes.'),
        ('32 whole mappings and 131 component records pass the source-ledger check.',
         '32 whole mappings, 133 component records and three separate correction records\npass the source-ledger check.'),
        ('The 76 historical drafts', 'The 80 historical drafts'), *shared], CHILD_FRAME + KERNEL_EVIDENCE)
    edit('docs/foundations-audit.md', [
        ('5,841', f"{r['import_report']['module_count']:,}"), *shared], CHILD_FRAME + KERNEL_EVIDENCE)
    edit('docs/concise-obligations.md', [(old_histogram,new_histogram), (old_all_pairs,new_all_pairs)], CHILD_FRAME)
    edit('docs/compact-dual-source-ledger.md', [
        ('all 32 whole mappings, 131 component records and the separate cross-pole and\nHamiltonian scalar correction records.',
         'all 32 whole mappings, 133 component records and the separate cross-pole,\nHamiltonian scalar and ordinary-log domain-clarification records.'),
        (old_all_pairs,new_all_pairs)], KERNEL_EVIDENCE)
    edit('docs/next-algebraic-mappings.md', shared, CHILD_FRAME + KERNEL_EVIDENCE)
    return result
