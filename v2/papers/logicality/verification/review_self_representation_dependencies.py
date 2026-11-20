#!/usr/bin/env python3
"""Check and summarize SelfRepresentationDependencyAudit.lean's compiled dependency export.

Run after `lake env lean papers/logicality/verification/SelfRepresentationDependencyAudit.lean`.
The complete graph is gzip-compressed after review; it can also be re-reviewed
directly from that archive. This checks the selected roots, not paper fidelity.
"""
from collections import deque
from pathlib import Path
import gzip
import hashlib
import json

ROOT = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parent
RAW = OUT / 'self-representation-compiled-dependencies.json'
ARCHIVE = RAW.with_suffix('.json.gz')
PREFIX = 'Drk.Logicality.NativeArithmetic.'


def record(path):
    data = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'sha256': hashlib.sha256(data).hexdigest(),
            'bytes': len(data)}


def main():
    raw = RAW.read_bytes() if RAW.exists() else gzip.decompress(ARCHIVE.read_bytes())
    report = json.loads(raw)
    nodes = {node['name']: node for node in report['graph']}
    assert len(nodes) == len(report['graph']), 'Duplicate graph nodes'
    missing = [name for name, node in nodes.items() if node['kind'] == 'missing']
    axioms = sorted(name for name, node in nodes.items() if node['kind'] == 'axiom')
    opaque = [name for name, node in nodes.items()
              if node['kind'] == 'opaque' and node.get('module', '').startswith('Drk')]
    assert not missing, missing
    assert axioms == ['Classical.choice', 'Quot.sound', 'propext'], axioms
    assert not opaque, opaque

    def route(start, finish):
        queue = deque([start])
        parents = {start: None}
        while queue:
            name = queue.popleft()
            if name == finish:
                path = []
                while name is not None:
                    path.append(name)
                    name = parents[name]
                return path[::-1]
            for dependency in nodes[name]['dependencies']:
                assert dependency in nodes, dependency
                if dependency not in parents:
                    parents[dependency] = name
                    queue.append(dependency)
        raise AssertionError(f'Missing compiled dependency: {start} -> {finish}')

    declarations = {node['name']: node for node in report['declarations']}
    # No theorem parameters assume soundness, consistency, representability,
    # completeness, a fixed point, or the Gödel result itself.
    expected_premises = {
        'orbit_kernelIn_eq_basis_iff': ['hf'], 'orbit_kernelIn_ne_basis_iff': ['hf'],
        'reproductive_traceCertificatePacket_history': ['hs', 'h'],
        'traceChildrenChain_sound': ['hchain', 'hchecked'],
        'traceChildrenChain_exists': ['hc', 'htable'],
        'traceProofRuleFormula_checked': ['h', 'ih'],
        'traceSelfRepresentation_reproductiveWitness': ['hs', 'h'],
        'traceGodelWitness_history': ['hs'], 'traceGodelWitness_no_promotion': ['hs']}
    for name, declaration in declarations.items():
        actual = [binder['name'] for binder in declaration['binders'] if binder['proposition']]
        assert actual == expected_premises.get(name.rsplit('.', 1)[-1], []), (name, actual)

    verifier = nodes[PREFIX + 'inferTraceProof']['body_references']
    assert PREFIX + 'numberFormula' not in verifier
    assert PREFIX + 'NativeFormula' not in verifier
    assert PREFIX + 'godelNFormula_unprovable' not in nodes, 'Old-checker unprovability must not supply the new result'
    paths = [route(start if start.startswith('Drk.') else PREFIX + start,
                   finish if finish.startswith('Drk.') else PREFIX + finish)
             for start, finish in [
                 ('traceCheckerInstance_coded_iff', 'number_uniformTraceProofFormula'),
                 ('traceCheckerInstance_coded_iff', 'traceSupported_complete'),
                 ('traceCheckerInstance_coded_iff', 'checkTraceProofCode_sound_number'),
                 ('number_uniformTraceProofFormula', 'traceChildrenChain_sound'),
                 ('number_uniformTraceProofFormula', 'traceChildrenChain_exists'),
                 ('number_uniformTraceProofFormula', 'formulaSubstitutionValue_encode'),
                 ('number_uniformTraceProofFormula', 'number_boundedAtCodeFormula'),
                 ('number_uniformTraceProofFormula', 'boundedAtCode'),
                 ('number_uniformTraceProofFormula', 'boundedAt'),
                 ('traceSelfRepresentation_reproductiveWitness', 'Drk.FPL.ReproductiveSpecificationSymmetry.Specification'),
                 ('godelTraceFormula_unprovable', 'number_uniformTraceProofFormula'),
                 ('godelTraceFormula_unprovable', 'checkTraceProofCode_sound_number'),
                 ('godelTraceFormula_unprovable', 'number_diagonalFixedPoint'),
                 ('traceGodelWitness_history', 'formulaPacket_admissible_iff'),
                 ('Drk.Logicality.Datum.orbit_kernelIn_eq_basis_iff', 'Drk.Logicality.Datum.successor_admissible_iff'),
                 ('reproductiveFormulaHolds_prepare_iff', 'nativeFormula_prepare'),
                 ('reproductive_traceCertificatePacket_history', 'traceCertificatePacket_history')]]

    if RAW.exists():
        ARCHIVE.write_bytes(gzip.compress(raw, mtime=0))
        RAW.unlink()
    summary = {
        'status': 'passed', 'scope': 'Compiled types and bodies of 16 named roots; all transitive dependencies traversed',
        'roots': report['roots'], 'checked_dependencies': len(nodes),
        'local_dependencies': sum(n.get('module', '').startswith('Drk') for n in nodes.values()),
        'axioms': axioms, 'missing': missing, 'local_opaque': opaque,
        'declarations': report['declarations'],
        'verifier_direct_body_references': verifier,
        'required_dependency_paths': paths,
        'definitional_link_note': 'encodeNFormula_boundedAt is proved by rfl; the checked rule proof reduces that equality definitionally, so its compiled body does not retain the lemma constant. Required paths instead verify the actual boundedAtCode and boundedAt definitions and the proved number_boundedAtCodeFormula graph.',
        'graph': record(ARCHIVE),
        'exporter': record(OUT / 'SelfRepresentationDependencyAudit.lean'),
        'reviewer': record(Path(__file__)),
        'log': record(OUT / 'self-representation-dependency-audit.log'),
        'boundary': 'The unchanged TraceProof checker has exact graph and instance self-representation plus its own semantic diagonal witness. Valid-frame kernel orbit and event-certified satisfaction are proved. Internal diagonal and derivability conditions, Godel II, extracted certificate search, intended-theory identification, source-admission arithmetization, internal authority, and recursive native execution remain open.'}
    target = OUT / 'self-representation-dependency-review.json'
    target.write_text(json.dumps(summary, indent=2) + '\n')
    print(f'Passed: {len(declarations)} roots, {len(nodes)} dependencies, permitted axioms only; {ARCHIVE.stat().st_size} compressed bytes.')


if __name__ == '__main__':
    main()
