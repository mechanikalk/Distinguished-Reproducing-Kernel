"""Prepare reviewed documentation changes from fresh checkpoint counts.

This module returns text only; it never writes the main documentation itself.
All original paragraph anchors are required, keeping changes bounded.
"""
from pathlib import Path

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')

NEW_SCOPE = '''
`ProjectiveFrameCalibration` derives representative normalization and a linear
comparison map from projective incidence with the fixed unit point. The
auxiliary representatives `Y,S` and `Y′,S′` may be independently scaled. Their
nonzero joins must contain the fixed unit `I`, and both auxiliary points must
be transverse to the fixed number line. No comparison map or vector-sum fourth
representative is supplied. Literal addition, negation, subtraction,
multiplication and external Nat-indexed powers retain recursive validity at
every construction node and have projectively equal outputs. Fixed `O,X,I`,
complex division, modules and the scalar interpretation remain. This advances
O08 without promoting an additional manuscript assertion.

`ConstructiveScopeCompleteness` proves completeness directly using the
constructed list-based closedness and recognized-fragment predicates. The new
statement has an empty declared-axiom dependency closure; its full proof retains
`Classical.choice`, `Quot.sound` and `propext`. The measured Choice routes include
bounded-row semantic double negation and a separate `Nat.instTransOrd`
implementation path. The exact original seven cases and arbitrary supported
bounded rows, including unbounded existential rows, remain in scope. Truth is
still a metatheorem premise; no total proof search or all-language completeness
is claimed.

`ConstructiveScopeLegacy` proves exact all-input equivalence with the inherited
scope interface. The existing `ConstructiveCompleteness.traceSupported_complete`
keeps its original statement but now calls the new direct proof through that
compatibility theorem. Actual solution-membership consumers therefore use the
new proof. The compatibility statement still mentions inherited Finset scope
and retains its measured dependencies; it is not an empty-axiom theorem. The
previous helper proofs and all other declarations in that module are preserved.
'''

NEW_BISECTORS = '''
`BisectorReadouts.polynomial_zero_iff_pairEta` proves the complete equal-pair-
modulus assertion CDI3966–3975, retaining nonnull foci and exactly the stated
nonnull test self-pairing. Equal quadrance and equal point-line spread follow
from the already constructed projection readouts, with actual projective
membership as a further consequence. They are derived quantities, with no new
primitive quadrance or spread law.

`BisectorReadouts.bisector_pairing_preserving_image`, in
`PairingPreservingMaps`, proves the complete covariance assertion CDI4023–4030.
Its input is an arbitrary carrier function preserving all signed Hermitian
pairings. A constructed linear recovery map and finite-dimensional algebra
derive linearity and bijectivity; the induced actual projective map then carries
the bisector set onto the bisector of the image foci. Both inclusions are proved,
and isotropic test rays remain allowed. Neither complete assertion has an
internally accepted geometric `ProofMember` certificate. Complex field/module,
finite-dimensional and projective-quotient foundations remain.
'''


def changes(context):
    report = context['report']
    baseline = context['baseline_report']
    counts = context['counts']
    whole = context['source_ledger_audit']['whole_assertions_proved']
    components = context['source_ledger_audit']['checked_component_records']
    by_source = context['source_ledger_audit']['whole_assertions_proved_by_source']
    stages = context['staged_count']
    assert (whole, components, by_source) == (35, 136, {'CDI': 33, 'FPL': 2})
    assert stages == context['application']['stages'] == 90
    snapshot = context['original_snapshot']
    classification = context['original_snapshot_classification']
    assert snapshot['files_checked'] == 1830
    assert classification['non_metadata']['files_checked'] == 1823
    assert classification['non_metadata']['unchanged'] is True
    assert classification['metadata']['files_checked'] == 7
    metadata_paths = classification['metadata']['changed'] + classification['metadata']['missing'] + classification['metadata']['symlinks']
    metadata_note = ('The raw original snapshot has recorded Finder metadata drift at ' +
        ', '.join('`' + p + '`' for p in metadata_paths) + '.' if metadata_paths else
        'The raw original snapshot also matches all recorded hashes.')
    snapshot_text = ('All 1,823 recorded nonmetadata original files and all 461 copied Drk records\n'
        'match their hashes. The seven recorded `.DS_Store` files are checked and\n'
        'reported separately. ' + metadata_note + '\n'
        'The historical snapshot hashes and original files were not rewritten.')
    result = {}

    def change(text, old, new, name, required=True):
        if old not in text:
            if required:
                raise ValueError('Missing documentation anchor: ' + name + ': ' + old[:100])
            return text
        return text.replace(old, new)

    def common(text, name):
        for old, new in [
            ('33 whole assertions, 134 component records', f'{whole} whole assertions, {components} component records'),
            ('33 whole mappings, 134 component records', f'{whole} whole mappings, {components} component records'),
            ('33 whole named assertions, 134 component', f'{whole} whole named assertions, {components} component'),
            ('All 84 historical', f'All {stages} historical'),
            ('The 84 historical drafts', f'The {stages} historical drafts'),
            ('The existing completeness,\n`SolutionMembership`, raw-code checker and proof language are unchanged.',
             'At that checkpoint the completeness and solution-membership proofs were\nunchanged. The current completeness proof route is described below; the raw-code\nchecker and proof language remain unchanged.'),
            ('retains its supplied-map premise. Arbitrarily rescaled projective calibrations,\nHermitian isometry, ball closure and elimination of the complex field/module\nsubstrate are separate.',
             'retains its supplied-map premise. The current projective-unit calibration\nextension below removes that premise within its stated scope. Hermitian\nisometry, ball closure and elimination of complex field/module foundations\nremain separate.'),
            ('test rays and zero off-diagonal pairings remain allowed. Equal-pair-modulus\ncharacterization, unitary covariance and metric interpretation are separate\nassertions.',
             'test rays and zero off-diagonal pairings remain allowed. Equal-pair-modulus\ncharacterization and unitary covariance are proved separately below; metric\ninterpretation remains a separate assertion.'),
        ]:
            text = change(text, old, new, name, required=False)
        return text

    names = ['README.md', 'docs/foundations-audit.md', 'docs/concise-obligations.md',
             'docs/compact-dual-source-ledger.md', 'docs/next-algebraic-mappings.md']
    for name in names:
        text = common((R / name).read_text(), name)
        if name == 'README.md':
            text = change(text, 'All 1,830 original snapshot files and all 461 copied Drk source files match\ntheir hashes.', snapshot_text, name)
            for old, new in [
                (f"passes with {baseline['theorem_count']:,} public-namespace", f"passes with {counts['public_theorems']:,} public-namespace"),
                (f"covering {baseline['owned_declaration_audit']['declaration_count']:,} declarations", f"covering {counts['owned_declarations']:,} declarations"),
                (f"including {baseline['owned_declaration_audit']['theorem_count']:,} theorems", f"including {counts['owned_theorems']:,} theorems"),
                ('122 certificate-route and 210 construction-route', f"{counts['certificate_routes']} certificate-route and {counts['construction_routes']} construction-route"),
                (f"Its {baseline['import_report']['module_count']:,}-module", f"Its {report['import_report']['module_count']:,}-module"),
                (f"identifies {baseline['dependency_summary']['reachable_local_theorems']:,} reachable theorem", f"identifies {report['dependency_summary']['reachable_local_theorems']:,} reachable theorem"),
                (f"constants in {baseline['dependency_summary']['reachable_local_modules']} local modules", f"constants in {report['dependency_summary']['reachable_local_modules']} local modules"),
                ('Thirty-three of the 198 named manuscript assertions', f'{whole} of the 198 named manuscript assertions'),
                ('correspondences: thirty-one CDI assertions and two FPL assertions', 'correspondences: 33 CDI assertions and two FPL assertions'),
            ]:
                text = change(text, old, new, name)
        elif name == 'docs/foundations-audit.md':
            text = change(text, f"records {baseline['import_report']['module_count']:,} imported modules",
                          f"records {report['import_report']['module_count']:,} imported modules", name)
        elif name == 'docs/concise-obligations.md':
            text = change(text, 'with thirty-three full checked assertion mappings',
                          f'with {whole} full checked assertion mappings', name)
            text = change(text,
                'The frame uses carried vector lifts plus their sum; recovery from bare incidence and removal of starting arithmetic remain open.',
                'ProjectiveFrameCalibration derives auxiliary representative normalization and the comparison map from incidence with fixed O,X,I, retaining transversality and recursive validity. Derivation of the scalar substrate and calibration from the primitive datum remains open.', name)
        elif name == 'docs/compact-dual-source-ledger.md':
            for old, new in [
                ('Thirty exact CDI assertions', '33 exact CDI assertions'),
                ('The remaining 164 CDI assertions', 'The remaining 161 CDI assertions'),
                ('Verification update: thirty-one CDI assertions', 'Verification update: 33 CDI assertions'),
                ('giving thirty-three proved named assertions', f'giving {whole} proved named assertions'),
            ]:
                text = change(text, old, new, name)
        if name == 'docs/foundations-audit.md':
            text += '\n' + snapshot_text + '\n'
        appendix = NEW_BISECTORS if name == 'docs/compact-dual-source-ledger.md' else NEW_SCOPE + NEW_BISECTORS
        text += appendix + f'''
The current source ledger records {whole} complete named assertions
({by_source['CDI']} CDI and {by_source['FPL']} FPL), {components} proved clause components and three
separately checked source corrections. Of the 194 CDI asserted environments,
161 remain open; two of the four FPL asserted environments remain open. All
{stages} historical drafts have audited integrated successors. Earlier proof artifacts
and source claims remain preserved, with the completeness proof replacement
recorded explicitly in the current audit links. The broader foundational goal
remains active.
'''
        result[R / name] = text
    return result
