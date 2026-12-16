#!/usr/bin/env python3
"""Check and summarize RepresentationDependencyAudit.lean's compiled dependency export.

Run after `lake env lean papers/logicality/verification/RepresentationDependencyAudit.lean`.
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
RAW = OUT / 'representation-compiled-dependencies.json'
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
        'inferTraceProof_sound_number': ['h'], 'checkTraceProofCode_sound_number': ['h'],
        'checkNProof_traceCodeEmbedding': ['h'],
        'traceSupported_complete': ['hclosed', 'hsupported', 'htrue'],
        'checkNProof_traceCertificateWitness': ['hs', 'h'],
        'traceCertificatePacket_history': ['hs', 'h'],
        'traceCertificatePacket_four_returns': ['hs']}
    for name, declaration in declarations.items():
        actual = [binder['name'] for binder in declaration['binders'] if binder['proposition']]
        assert actual == expected_premises.get(name.removeprefix(PREFIX), []), (name, actual)

    verifier = nodes[PREFIX + 'inferTraceProof']['body_references']
    assert PREFIX + 'numberFormula' not in verifier
    assert PREFIX + 'NativeFormula' not in verifier
    paths = [route(PREFIX + start, finish if finish.startswith('Drk.') else PREFIX + finish)
             for start, finish in [
                 ('checkerInstance_codedTrace_iff', 'traceSupported_complete'),
                 ('checkerInstance_codedTrace_iff', 'checkTraceProofCode_sound_number'),
                 ('checkerInstance_codedTrace_iff', 'number_uniformNProofTraceFormula'),
                 ('traceSupported_complete', 'closedValue_of_termRegisters_eq_empty'),
                 ('traceSupported_complete', 'inferTraceProof_bounded'),
                 ('checkNProof_traceCertificateWitness', 'checkerInstance_codedTrace_iff'),
                 ('checkNProof_traceCertificateWitness', 'Drk.FPL.ReproductiveSpecificationSymmetry.Specification'),
                 ('traceCertificatePacket_history', 'formulaPacket_history'),
                 ('checkerInstance_codedTrace_iff', 'decode_encodeTraceProof')]]

    if RAW.exists():
        ARCHIVE.write_bytes(gzip.compress(raw, mtime=0))
        RAW.unlink()
    summary = {
        'status': 'passed', 'scope': 'Compiled types and bodies of 12 named roots; all transitive dependencies traversed',
        'roots': report['roots'], 'checked_dependencies': len(nodes),
        'local_dependencies': sum(n.get('module', '').startswith('Drk') for n in nodes.values()),
        'axioms': axioms, 'missing': missing, 'local_opaque': opaque,
        'declarations': report['declarations'],
        'verifier_direct_body_references': verifier,
        'required_dependency_paths': paths,
        'graph': record(ARCHIVE),
        'exporter': record(OUT / 'RepresentationDependencyAudit.lean'),
        'reviewer': record(Path(__file__)),
        'log': record(OUT / 'representation-dependency-audit.log'),
        'boundary': 'The existing checker is represented in the explicit finite TraceProof extension. Its own checker graph and self-representation, extracted certificate search, intended-theory identification, internal authority, and recursive native execution remain open.'}
    target = OUT / 'representation-dependency-review.json'
    target.write_text(json.dumps(summary, indent=2) + '\n')
    print(f'Passed: {len(declarations)} roots, {len(nodes)} dependencies, permitted axioms only; {ARCHIVE.stat().st_size} compressed bytes.')


if __name__ == '__main__':
    main()
