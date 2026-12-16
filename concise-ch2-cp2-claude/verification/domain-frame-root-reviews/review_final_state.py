#!/usr/bin/env python3
"""Read-only, post-finalization review. Never invokes Lean, Lake, or a finalizer.
Run only after the parent announces finalization, with its exact fresh report SHA.
Only the requested private JSON output is written.
"""
from __future__ import annotations
import argparse
import ast
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
PRIVATE = Path('/private/tmp/CH2DomainFrameRoot')
FINALIZER = PRIVATE / 'finalize'
PREFIX = 'integration-domain-frame'
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
FORMULA_SHA = 'c474bd360fa1116652dbfdd5ed1cc71ca183e0bad9a307d78ad2843f67850b18'
WITNESS_SHA = '00384c474edd57c7a64460d2bc5199684c3d7df003830ce252530fc91e5d5ef8'
OLD_FORMULA_SHA = 'db091b0df44a65e2e51a280d21f7de1ea68a62bdd2d62cc4f9ec4939884147af'
OLD_WITNESS_SHA = '52dbfc31eec1210d470eace783dc91974b8a71bf605eba1d68cce82fc4ea3844'
BASELINE_REPORT_SHA = 'a61b6900baf75190925ec111ba17ee54a5545576c8c78ad3e30616f9a92dafbf'
PRE_INVERSE_REPORT_SHA = '416af3bf0d7ad9aea115bb21b15a3c21a2002dc772331cb88b3cd038a7d7d76f'
SM_SHA = '7953db3cd15cb226e33eaf633dd5334f4e1a6391b012c3bf64c37509e7165aa1'
COMPLETE_SHA = '233909ba985cf0f07bab7583567d4aabae955d4372ba517c5ff4cf7b3a81c9dc'
RADIAL_LOG_SHA = 'a94a90e6dfc50271b12523d4ab8583eb439417ea9e55146bb457706fd6d4c694'
CHECKER_SHA = '7ace3971a89606efd26361b4ecde818291a9f73f9f82d888fef0952b142aff3b'
CHECKER_REVIEW_SHA = '84e7375b076c87e7fd13dcaebb2896f16a86fd546c554463237e2842cb4cf277'


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path: str | Path):
    p = Path(path)
    return json.loads((p if p.is_absolute() else ROOT / p).read_text())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def walk(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from walk(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk(child)



def relocation_entries(value, name):
    """Accept the three recorded layouts; never skip unrecognized records."""
    if isinstance(value, list):
        entries = value
    elif isinstance(value, dict) and 'files' in value:
        require(isinstance(value['files'], list), 'Relocation files must be a list')
        entries = value['files']
    elif isinstance(value, dict):
        require(name == 'verification/roundtrip-reduction-checkpoint/relocation.json',
                'Unrecognized legacy relocation map')
        require(all(isinstance(source, str) and Path(source).is_absolute() and
                    isinstance(entry, dict) and set(entry) == {'path', 'sha256'}
                    for source, entry in value.items()), 'Invalid legacy relocation source/entry')
        entries = list(value.values())
    else:
        raise ValueError('Unrecognized relocation container')
    require(bool(entries), 'Empty relocation inventory')
    for entry in entries:
        require(isinstance(entry, dict) and isinstance(entry.get('path'), str) and
                isinstance(entry.get('sha256'), str) and re.fullmatch(r'[0-9a-f]{64}', entry['sha256']),
                'Invalid relocation record')
        require(not Path(entry['path']).is_absolute() and
                (ROOT / entry['path']).resolve().is_relative_to(ROOT.resolve()),
                'Relocated evidence escapes the separate copy')
    return entries


def check_digests(mapping, base=ROOT):
    for name, expected in mapping.items():
        require(sha(base / name) == expected, f'Stale byte hash: {base / name}')



def structural_review(report, by_name, owned, current_sources):
    """Recompute the independent frozen 4+13 local route contracts."""
    paths = {
        'complete': 'verification/empty-completeness-children-checkpoint',
        'membership': 'verification/structural-membership-checkpoint',
        'radial_log': 'verification/radial-log-readouts-checkpoint',
    }
    files = {}
    def evidence(group, name):
        path = paths[group] + '/' + name
        files[path] = sha(ROOT / path)
        return read(path)
    expected = [
        ('Concise.ConstructiveCompleteness', 'complete', 10, 10, COMPLETE_SHA),
        ('Concise.SolutionMembership', 'membership', 18, 16, SM_SHA),
        ('Concise.RadialLogReadouts', 'radial_log', 26, 22, RADIAL_LOG_SHA),
    ]
    summaries = {}
    for module, group, count, thms, source_hash in expected:
        require(current_sources[module.replace('.', '/') + '.lean'] == source_hash, 'Reviewed candidate changed: ' + module)
        frozen = {r['name']: r for r in evidence(group, 'owned-axioms.json')}
        actual = {r['name']: r for r in owned if r['module'] == module}
        require(len(actual) == count and actual.keys() == frozen.keys(), 'Exact owned census differs: ' + module)
        require(sum(r['kind'] == 'theorem' for r in actual.values()) == thms, 'Owned theorem count differs: ' + module)
        for name, row in actual.items():
            require(row['kind'] == frozen[name]['kind'] and set(row['axioms']) == set(frozen[name]['axioms']), 'Per-declaration axioms/kind differ: ' + name)
        summaries[module] = {'declarations': count, 'theorems': thms,
                             'axiom_histogram': dict(Counter(','.join(sorted(r['axioms'])) or '[]' for r in actual.values()))}
    require(summaries['Concise.ConstructiveCompleteness']['axiom_histogram'] ==
            {'[]': 2, 'Quot.sound,propext': 5, 'Classical.choice,Quot.sound,propext': 3}, 'Completeness axiom boundary changed')
    require(summaries['Concise.SolutionMembership']['axiom_histogram'] ==
            {'[]': 1, 'Classical.choice,Quot.sound,propext': 17}, 'Membership axiom boundary changed')
    physical_eq = by_name.get('Concise.AffineStabilizerMoment.Physical.eq_1')
    require(physical_eq is not None and physical_eq['module'] == 'Concise.RadialLogReadouts', 'Generated Physical.eq_1 ownership requires explicit reconciliation')

    old = evidence('membership', 'baseline-owned-types-bodies.json')
    new = evidence('membership', 'candidate-owned-types-bodies.json')
    old_rows, new_rows = {r['name']: r for r in old}, {r['name']: r for r in new}
    require(len(old_rows) == len(old) == 14 and len(new_rows) == len(new) == 18 and old_rows.keys() <= new_rows.keys(), 'Old/new raw preservation census differs')
    for name, row in old_rows.items():
        require(all(row[k] == new_rows[name][k] for k in ('type', 'universes', 'kind')), 'Raw old type/universe/kind changed: ' + name)
        if row['kind'] == 'definition':
            require(row['body'] == new_rows[name]['body'], 'Old definition body changed: ' + name)
    member = 'Concise.SolutionMembership.ProofMember'
    require(old_rows[member]['body'] == new_rows[member]['body'], 'Actual membership predicate changed')
    changes = {n for n in old_rows if old_rows[n]['body'] != new_rows[n]['body']}
    expected_changes = {'Concise.SolutionMembership.' + n for n in
                        ('proofMember_checked', 'proofMember_reproduces', 'proofMember_iff',
                         'supported_source_iff', 'proofMember_history', 'proofMember_four_returns')}
    require(changes == expected_changes, 'Unexpected old theorem-body change set')
    preservation = evidence('membership', 'preservation.json')
    require(preservation['status'] == 'passed' and preservation['source_sha256'] == SM_SHA and
            preservation['all_old_types_universes_kinds_exact'] and preservation['old_public_source_headers_exact'] == 12 and
            preservation['old_definition_bodies_exact'] == {member: True}, 'Membership preservation result stale')
    require(preservation['baseline_export_sha256'] == files[paths['membership'] + '/baseline-owned-types-bodies.json'] and
            preservation['candidate_export_sha256'] == files[paths['membership'] + '/candidate-owned-types-bodies.json'], 'Raw preservation exports not pinned by result')
    complete_types = read('verification/structural-completeness-checkpoint/public-preservation.json')
    require(len(complete_types) == 2 and all(r['equal_after_only_inference_replacement_and_binder_metadata_normalization'] for r in complete_types), 'Completeness hypothesis/conclusion comparison missing')

    complete_config = evidence('complete', 'expected-route-config.json')
    member_config = evidence('membership', 'integration-route-config.json')
    specs = {r['root']: dict(r, group='completeness') for r in complete_config['routes']}
    specs.update({n: dict(r, group='membership') for n, r in member_config['routes'].items()})
    require(len(complete_config['routes']) == 4 and len(member_config['routes']) == 13 and len(specs) == 17, 'Independent route inventory incomplete')
    gate = report['structural_solution_audit']
    require(gate['completeness_routes'] == 4 and gate['membership_routes'] == 13 and set(gate['routes']) == set(specs), 'Fresh structural gate omits a frozen endpoint')
    for module in ('Concise.ConstructiveCompleteness', 'Concise.SolutionMembership'):
        actual = {r['name']: r for r in owned if r['module'] == module}
        audited = gate['owned_modules'][module]
        require(audited['declaration_count'] == len(actual) and audited['theorem_count'] == sum(r['kind'] == 'theorem' for r in actual.values()), 'Structural gate census differs')
        require(set(audited['declarations']) == set(actual), 'Structural gate owned list incomplete')
        for n, row in actual.items():
            require(audited['declarations'][n]['kind'] == row['kind'] and set(audited['declarations'][n]['axioms']) == set(row['axioms']), 'Structural gate owned axiom mismatch')
    def closure(root):
        reached, pending = set(), [root]
        while pending:
            n = pending.pop()
            if n in reached:
                continue
            require(n in by_name, 'Missing local compiled route node: ' + n)
            reached.add(n)
            pending.extend(by_name[n]['type_references'])
            pending.extend(by_name[n]['body_references'])
        return reached
    require(set(complete_config['axioms_by_name']) == {r['name'] for r in owned if r['module'] == 'Concise.ConstructiveCompleteness'}, 'Completeness all-owned forbidden scope incomplete')
    complete_forbidden = set().union(*(set(r['forbidden']) for r in complete_config['routes']))
    complete_forbidden = {n for n in complete_forbidden if n.startswith(('Concise.', 'Drk.'))}
    for n, axes in complete_config['axioms_by_name'].items():
        require(n in by_name and set(by_name[n]['axioms']) == set(axes), 'Complete all-owned axiom contract changed: ' + n)
        require(not closure(n) & complete_forbidden, 'Old completeness/checker shortcut in private/generated declaration: ' + n)
    for root, spec in specs.items():
        reached = closure(root)
        required = {n for n in spec['required'] if n.startswith(('Concise.', 'Drk.'))}
        forbidden = {n for n in spec['forbidden'] if n.startswith(('Concise.', 'Drk.'))}
        direct = set(spec.get('direct_body', []))
        require(required <= reached and not forbidden & reached, 'Structural route required/forbidden contract failed: ' + root)
        require(direct <= set(by_name[root]['body_references']), 'Structural direct-body contract failed: ' + root)
        for prefix in spec.get('forbidden_prefixes', []):
            require(not any(n.startswith(prefix) for n in reached), 'Forbidden legacy implementation prefix: ' + root)
        row = gate['routes'][root]
        require(row['group'] == spec['group'] and set(row['axioms']) == set(by_name[root]['axioms']), 'Structural route scope/axioms mismatch')
        require(required <= set(row['required_present']) and forbidden <= set(row['forbidden_absent']) and
                direct <= set(row['direct_body_present']), 'Fresh report does not enforce the preserved structural route contract')
    radial_routes = evidence('radial_log', 'routes.json')
    radial_names = {r['root'] for r in radial_routes}
    require(len(radial_routes) == len(radial_names) == 7 and radial_names ==
            {n for n in report['geometric_construction_audit']['routes'] if n.startswith('Concise.RadialLogReadouts.')}, 'Radial-log fresh construction routes incomplete')
    for spec in radial_routes:
        reached = closure(spec['root'])
        required = {r['target'] for r in spec['required'] if r['target'].startswith(('Concise.', 'Drk.'))}
        require(spec['passed'] and required <= reached, 'Radial-log local construction path missing')
        require(not any('MetricFromKernel' in n or 'CH2Distance' in n for n in reached), 'Radial-log metric shortcut reappeared')
    return summaries, files

def domain_review(report, by_name, owned, current_sources, pins):
    """Independent exact ownership, predecessor preservation, and route recomputation."""
    files = {}
    def evidence(path):
        files[path] = sha(ROOT / path)
        return read(path)
    check_digests(pins['owned_contract_evidence_sha256'])
    summaries = {}
    expected_counts = {'Concise.ConstructiveCompleteness':10, 'Concise.FrameCompletion':22,
                       'Concise.LogarithmDomain':24, 'Concise.KernelModulus':6,
                       'Concise.SolutionMembership':18, 'Concise.RadialLogReadouts':26}
    require(set(pins['owned_contracts']) == set(expected_counts), 'Unexpected exact owned contract inventory')
    for module, contract in pins['owned_contracts'].items():
        actual = {r['name']:r for r in owned if r['module'] == module}
        require(len(actual) == expected_counts[module] and actual.keys() == contract.keys(), 'Owned contract census differs: '+module)
        for name, row in actual.items():
            require(row['kind'] == contract[name]['kind'] and sorted(row['axioms']) == contract[name]['axioms'],
                    'Exact private/current kind or axiom mismatch: '+name)
        summaries[module] = {'private_declarations':len(contract), 'main_owned_declarations':len(actual),
                            'main_owned_theorems':sum(x['kind']=='theorem' for x in actual.values()),
                            'shared_generated_owners':{}}
    child = 'Concise.ConstructiveCompleteness.children_from_derivations'
    require(by_name[child]['axioms'] == [], 'Finite-child theorem is not empty-axiom')
    folder = 'verification/empty-completeness-children-checkpoint/'
    old = evidence(folder+'baseline-owned-types-bodies.json')
    new = evidence(folder+'candidate-owned-types-bodies.json')
    old_rows, new_rows = {x['name']:x for x in old}, {x['name']:x for x in new}
    require(len(old)==len(new)==10 and old_rows.keys()==new_rows.keys(), 'Child splice raw census changed')
    for name, row in old_rows.items():
        require(all(row[k]==new_rows[name][k] for k in ('type','universes','kind')), 'Old raw completeness type/universe/kind changed: '+name)
    changes = {name for name,row in old_rows.items() if row['body']!=new_rows[name]['body']}
    require(changes == {child}, 'Only finite-child proof body may differ')
    p = evidence(folder+'preservation.json')
    require(p['status']=='passed' and p['candidate_source_sha256']==COMPLETE_SHA and
            (p['owned_count'],p['all_old_types_universes_kinds_raw_exact'],p['all_other_raw_bodies_exact'])==(10,10,9) and
            p['only_changed_body']==child and
            p['axiom_changes']=={child:{'old':['propext','Quot.sound'],'new':[]}}, 'Finite-child preservation report differs')
    require(p['baseline_raw_export_sha256']==files[folder+'baseline-owned-types-bodies.json'] and
            p['candidate_raw_export_sha256']==files[folder+'candidate-owned-types-bodies.json'], 'Raw splice exports not bound to preservation')
    frame = evidence('verification/frame-completion-checkpoint/preservation.json')
    require(frame['status']=='passed' and (frame['owned_count'],frame['theorem_count'],frame['source_header_count'])==(22,17,12) and
            len(frame['rows'])==22 and all(set(r['checks'])=={'type','value','universes','kind','axioms'} and
            all(r['checks'].values()) for r in frame['rows']), 'Frame exact rename preservation differs')
    kernel = evidence('verification/kernel-modulus-checkpoint/preservation.json')
    require(kernel['status']=='passed' and (kernel['scratch_owned'],kernel['canonical_owned'],kernel['all_types_bodies_universes_kinds_preserved'])==(30,30,30) and
            kernel['all_axiom_sets_preserved'] is True and kernel['generated_deduplication'] is None and
            len(kernel['declarations'])==30 and all(all(r[k] for k in ('type','value','universes','kind')) for r in kernel['declarations']), 'Kernel/log preservation differs')
    for directory, names in [('frame-completion-checkpoint', ['FrameCompletion']),
                             ('kernel-modulus-checkpoint', ['LogarithmDomain','KernelModulus'])]:
        for name in names:
            frozen = ROOT/'verification'/directory/'Concise'/(name+'.lean')
            require(sha(frozen)==current_sources['Concise/'+name+'.lean'], 'Canonical source differs from preserved private proof: '+name)
    frame_headers = evidence('verification/frame-completion-checkpoint/source-signatures.json')
    require(frame_headers['status']=='passed' and frame_headers['count']==len(frame_headers['rows'])==12,
            'Frame source signature inventory incomplete')
    for row in frame_headers['rows']:
        source=(ROOT/'Concise/FrameCompletion.lean').read_text().splitlines()
        header=row['source_header']; lines=header.splitlines()
        require('\n'.join(source[row['line']-1:row['line']-1+len(lines)]).startswith(header) and
                hashlib.sha256(header.encode()).hexdigest()==row['source_header_sha256'], 'Frame source header changed: '+row['name'])
        require(row['name'] in by_name, 'Frame source declaration missing from compilation')
    kernel_headers = evidence('verification/kernel-modulus-checkpoint/source-inventory.json')
    require(len(kernel_headers)==26 and sum(r['kind']=='theorem' for r in kernel_headers)==23,
            'Kernel/log source signature inventory incomplete')
    for row in kernel_headers:
        line=(ROOT/row['path']).read_text().splitlines()[row['line']-1]
        require(re.search(r'\b'+re.escape(row['kind'])+r'\s+'+re.escape(row['name'].rsplit('.',1)[-1])+r'(?:\s|[:({]|$)',line) and
                row['name'] in by_name, 'Kernel/log source locator changed: '+row['name'])
    # This generated name is owned by the newly importing LogarithmDomain module;
    # spelling alone must not misclassify its ownership.
    helper = 'Concise.RadialLogReadouts.normalizedOverlap.eq_1'
    require(helper in by_name and by_name[helper]['module']=='Concise.LogarithmDomain', 'normalizedOverlap.eq_1 owner changed')
    baseline_deps = read('/private/tmp/CH2DomainFrameBaseline/verification/concise-dependencies-raw.json')
    require(not any(x['name']==helper for x in baseline_deps), 'Generated helper was already owned at baseline')
    for module in ('Concise.SolutionMembership','Concise.RadialLogReadouts'):
        before={r['name']:(r['kind'],sorted(r['axioms'])) for r in baseline_deps if r['module']==module}
        after={r['name']:(r['kind'],sorted(r['axioms'])) for r in owned if r['module']==module}
        require(before==after, 'Unchanged module owner/axiom inventory changed: '+module)
    specs = evidence('verification/frame-completion-checkpoint/main-route-config.json') + evidence('verification/kernel-modulus-checkpoint/main-route-config.json')
    spec_by_name = {s['root']:s for s in specs}
    require(len(specs)==len(spec_by_name)==15 and spec_by_name=={s['root']:s for s in pins['domain_frame_routes']}, 'New route contract differs from private evidence')
    gate=report['domain_frame_audit']
    new_modules={'Concise.FrameCompletion','Concise.LogarithmDomain','Concise.KernelModulus'}
    require(set(gate['owned_modules'])==new_modules and
            (gate['logarithm_domain_routes'],gate['kernel_modulus_routes'],gate['frame_completion_routes'])==(6,4,5) and
            set(gate['routes'])==set(spec_by_name), 'New gate scope incomplete')
    for module in new_modules:
        actual={r['name']:r for r in owned if r['module']==module}; q=gate['owned_modules'][module]
        require(q['declaration_count']==len(actual) and q['theorem_count']==sum(x['kind']=='theorem' for x in actual.values()) and
                q['declarations']==pins['owned_contracts'][module] and
                set(q['axiom_union'])==set().union(*(set(r['axioms']) for r in actual.values())), 'New gate owned report mismatch')
    def closure(name):
        reached,pending=set(),[name]
        while pending:
            n=pending.pop()
            if n in reached:continue
            require(n in by_name, 'Missing local dependency '+n)
            reached.add(n); pending.extend(by_name[n]['type_references']); pending.extend(by_name[n]['body_references'])
        return reached
    for name,spec in spec_by_name.items():
        reached=closure(name)
        required={n for n in spec['required'] if n.startswith(('Concise.','Drk.'))}
        forbidden={n for n in spec['forbidden'] if n.startswith(('Concise.','Drk.'))}
        require(required<=reached and not forbidden&reached, 'New local construction route failed: '+name)
        require(not any(any(n.startswith(p) for p in spec['forbidden_prefixes']) or
                        any(f in n for f in spec['forbidden_name_fragments']) for n in reached), 'New construction shortcut: '+name)
        q=gate['routes'][name]
        expected_group = ('frame_completion' if name.startswith('Concise.FrameCompletion.') else
                          'logarithm_domain' if name.startswith('Concise.LogarithmDomain.') else 'kernel_modulus')
        require(q['group']==expected_group and set(q['axioms'])==set(by_name[name]['axioms']), 'New route group/axioms mismatch')
        require(required<=set(q['required_present']) and forbidden<=set(q['forbidden_absent']), 'Fresh new route gate weaker than preserved contract')
    return summaries, files


def main(report_sha):
    checks = []
    pins_path = FINALIZER / 'checkpoint-inputs.json'
    pins, pins_sha = read(pins_path), sha(pins_path)
    require(pins.get('ready') is True, 'Finalizer pins are not frozen/ready')
    require(pins['checker_sha256'] == CHECKER_SHA and
            sha(ROOT / 'verification/domain-frame-root-reviews/checker-review.json') == CHECKER_REVIEW_SHA,
            'Checkpoint checker/configuration review differs from frozen evidence')
    def passed(label):
        checks.append(label)
    report_path = ROOT / 'verification/concise-audit.json'
    ledger_path = ROOT / 'provenance/compact-dual-source-ledger.json'
    report = read(report_path)
    require(sha(report_path) == report_sha and report_sha != BASELINE_REPORT_SHA,
            'Expected the explicitly pinned fresh report, not the predecessor')
    require(report['status'] == 'passed' and report['root'] == str(ROOT), 'Main audit did not pass in this workspace')
    current_sources = {str(p.relative_to(ROOT)): sha(p)
                       for p in [ROOT / 'Concise.lean', *sorted((ROOT / 'Concise').rglob('*.lean'))]}
    require(len(current_sources) == 102 and current_sources == report['source_sha256'],
            'The fresh report must cover exactly all 102 current canonical sources')
    require(sha(ROOT / 'scripts/check_concise.py') == report['audit_script_sha256'] == pins['checker_sha256'], 'Stale or unreviewed main checker')
    baseline_sources = pins['baseline_source_sha256']
    require(set(current_sources) - set(baseline_sources) == {'Concise/FrameCompletion.lean', 'Concise/LogarithmDomain.lean', 'Concise/KernelModulus.lean'} and set(baseline_sources) <= set(current_sources), 'Unexpected source cohort')
    require({n for n, h in baseline_sources.items() if current_sources[n] != h} == {'Concise.lean', 'Concise/ConstructiveCompleteness.lean'}, 'Unexpected predecessor source edits')
    require(report['import_report']['zfc_modules'] == [], 'No-ZFC-module import inventory changed')
    require(current_sources == pins['source_pins'], 'Reviewed exact source pins differ')
    check_digests(report['audit_helpers_sha256'])
    require(current_sources['Concise/ConstructiveFormulaRoundtrip.lean'] == FORMULA_SHA, 'Formula source changed')
    require(current_sources['Concise/ConstructiveWitness.lean'] == WITNESS_SHA, 'Witness source changed')
    passed('Fresh passed report, all 102 canonical source hashes, checker and helpers')

    graph = read(report['dependency_report'])
    check_digests(graph['reachable_source_sha256'])
    rows = graph['declarations']
    by_name = {r['name']: r for r in rows}
    require(len(by_name) == len(rows), 'Duplicate compiled names')
    owned = [r for r in rows if r['module'] == 'Concise' or r['module'].startswith('Concise.')]
    require(len(owned) == report['owned_declaration_audit']['declaration_count'], 'Owned census mismatch')
    require(sum(r['kind'] == 'theorem' for r in owned) == report['owned_declaration_audit']['theorem_count'],
            'Owned theorem census mismatch')
    require(all(r['axioms_audited'] and set(r['axioms']) <= STANDARD for r in owned), 'Unaudited/custom owned axioms')
    require(len(report['theorems']) == report['theorem_count'] == len(report['axiom_reports']), 'Public census mismatch')
    require(set(report['theorems']) == set(report['axiom_reports']), 'Public inventory mismatch')
    for name, axes in report['axiom_reports'].items():
        require(name in by_name and by_name[name]['kind'] == 'theorem' and
                set(axes) == set(by_name[name]['axioms']), f'Public/owned axiom mismatch: {name}')
    modules = {}
    for module, count in [('Concise.ConstructiveFormulaRoundtrip', 60),
                          ('Concise.ConstructiveSoundness', 19),
                          ('Concise.ConstructiveWitness', 12), ('Concise.RadialMoment', 75)]:
        part = [r for r in owned if r['module'] == module]
        require(len(part) == count, f'Wrong module-owned count: {module}')
        modules[module] = {'declarations': count, 'theorems': sum(r['kind'] == 'theorem' for r in part),
                           'axiom_union': sorted({a for r in part for a in r['axioms']})}
        if module.endswith(('FormulaRoundtrip', 'Soundness')):
            require(all(not r['axioms'] for r in part), f'Nonempty foundational module: {module}')
        if module.endswith('Witness'):
            legacy = {'Concise.ConstructiveWitness.accepted_encoded', 'Concise.ConstructiveWitness.legacy_accepts_encoded'}
            require(sum(not r['axioms'] for r in part) == 10, 'Expected ten empty witness declarations')
            for row in part:
                require(set(row['axioms']) == (STANDARD if row['name'] in legacy else set()),
                        f'Wrong direct/legacy witness split: {row["name"]}')
    radial_manifest = read('verification/integration-radial-moment.json')
    require(radial_manifest['canonical_source_sha256'] == current_sources['Concise/RadialMoment.lean'] and
            (radial_manifest['owned_declarations'],radial_manifest['owned_theorems']) == (75,64) and
            modules['Concise.RadialMoment']['theorems'] == 64, 'Radial canonical source/census evidence differs')
    radial_frozen = {r['name']:r for r in read('verification/radial-moment-checkpoint/owned-axioms.json')}
    radial_rows = {r['name']:r for r in owned if r['module'] == 'Concise.RadialMoment'}
    require(radial_rows.keys() == radial_frozen.keys(), 'Radial ownership differs from frozen candidate')
    for name, row in radial_rows.items():
        require(row['kind'] == radial_frozen[name]['kind'] and set(row['axioms']) == set(radial_frozen[name]['axioms']),
                f'Radial per-declaration foundation scope differs: {name}')
    require(Counter(tuple(sorted(r['axioms'])) for r in radial_rows.values()) ==
            Counter({tuple(sorted(STANDARD)):67, ('propext',):8}), 'Radial axiom census differs')
    encoded = 'Concise.ConstructiveCertifiedSoundness.encoded_sound'
    require(not by_name[encoded]['axioms'] and report['axiom_reports'][encoded] == [], 'Encoded soundness not empty')
    require(report['numeric_soundness_audit']['owned_modules']['Concise.ConstructiveFormulaRoundtrip']['declaration_count'] == 60,
            'Numeric gate missing the full new inverse ownership')
    numeric = report['numeric_soundness_audit']
    require((numeric['soundness_routes'],numeric['formula_inverse_routes'],numeric['interface_routes'],numeric['consumer_routes'])==(5,7,2,12) and
            len(numeric['routes'])==26, 'Retained numeric gate route partition changed')
    require(set(by_name['Concise.ConstructiveCertifiedSoundness.legacy_checked_sound']['axioms'])==STANDARD,
            'Legacy soundness interface axiom boundary changed')
    witness = report['witness_implementation_audit']
    require(len(witness['direct_proofs']) == 10 and witness['owned_declaration_count'] == 12, 'New witness gate missing')
    require(all(v['axioms'] == [] for v in witness['direct_proofs'].values()), 'Witness direct gate not empty')
    require((len(witness['code_definitions']),len(witness['equivalences']),len(witness['witness_consumers']))==(10,10,7),
            'Retained witness gate inventory changed')
    require(all(not v['axioms'] for v in witness['code_definitions'].values()), 'Witness executable code has axioms')
    require((len(report['checker_replacement_audit']['executables']),len(report['checker_replacement_audit']['equivalences']))==(27,26) and
            all(not v['axioms'] for v in report['checker_replacement_audit']['executables'].values()), 'Retained executable checker gate changed')
    require((len(report['membership_implementation_audit']['definitions']),len(report['membership_implementation_audit']['equivalences']))==(3,5),
            'Retained actual membership gate changed')
    require(len([n for n in report['geometric_construction_audit']['routes'] if n.startswith('Concise.RadialMoment.')]) == 8,
            'Missing radial construction routes')
    passed('Compiled ownership, public axioms, Formula60[], Soundness19[], Witness10[]+2legacy, Radial75 and encoded_sound[]')

    domain_matches, domain_evidence = domain_review(report, by_name, owned, current_sources, pins)
    passed('Exact new Frame22/Log24/Kernel6 owners and 15 routes; child10 raw types and nine bodies preserved, sole child axiom reduction')
    structural_modules, structural_evidence = structural_review(report, by_name, owned, current_sources)
    modules.update(structural_modules)
    passed('Structural completeness10, membership18, exact raw14-type/definition preservation, all17new routes, and RadialLog26 exact ownership')

    snapshot = read('provenance/source-snapshot.json')
    original = Path(snapshot['source'])
    require(original.resolve() != ROOT.resolve(), 'Original and copy coincide')
    check_digests(snapshot['files'], original)
    copied = {n: h for n, h in snapshot['files'].items() if n == 'Drk.lean' or n.startswith('Drk/')}
    check_digests(copied)
    require(report['original_snapshot']['unchanged'] and report['copied_drk_snapshot']['unchanged'], 'Snapshot gate failed')
    passed('Independently rehashed original snapshot and copied Drk sources')
    foundation = read('verification/foundation-core-audit.json')
    independent = read('verification/foundation-core-axioms.json')
    require(foundation['status'] == 'passed' and foundation['axiom_union'] == [] and
            (foundation['declaration_count'],foundation['theorem_count'],len(foundation['module_counts'])) == (549,186,11),
            'Independent foundational core scope changed')
    check_digests(foundation['source_sha256'])
    core_rows = {r['name']:r for r in rows if r['module'] in foundation['module_counts']}
    require(set(core_rows) == {r['name'] for r in independent} and len(core_rows) == 549,
            'Main/independent foundation census differs')
    for row in independent:
        require(core_rows[row['name']]['kind'] == row['kind'] and core_rows[row['name']]['axioms'] == row['axioms'] == [],
                'Main/independent foundation axioms differ')
    passed('Independent foundation 11/549/186 empty-axiom census reconciles with main')

    preservation = read('verification/empty-formula-inverse-checkpoint/preservation.json')
    require(preservation['status'] == 'passed' and preservation['all_source_types_preserved'] == 60 and
            preservation['exact_source_bodies'] == 58 and preservation['old_public_types_preserved'] == 20,
            'Missing complete formula statement/body preservation')
    require(preservation['caller_guard']['outside_calls_to_removed'] == 0 and
            preservation['caller_guard']['imported_local_declarations_scanned'] == 10395,
            'Removed helpers had outside callers')
    oldtypes = read('verification/direct-witness-checkpoint/public-type-preservation.json')
    require(oldtypes['status'] == 'passed' and oldtypes['count'] == len(oldtypes['rows']) == 5 and
            all(r['raw_type_expression_exact'] and r['universe_parameters_exact'] for r in oldtypes['rows']),
            'Five legacy witness statements not reconciled')
    # Candidate manifest records the exact raw-type comparison method and outcome.
    wm = read('verification/direct-witness-checkpoint/manifest.json')
    require(wm['public_types_and_universes_preserved'] == 5 and wm['source_sha256'] == WITNESS_SHA,
            'Witness preservation manifest not bound to current candidate')
    require(sha(ROOT / 'verification/empty-formula-inverse-checkpoint/Concise/ConstructiveFormulaRoundtrip.lean') == FORMULA_SHA and
            sha(ROOT / 'verification/direct-witness-checkpoint/Concise/ConstructiveWitness.lean') == WITNESS_SHA,
            'Preserved candidate bytes differ')
    immutable_files = set()
    for path, digest in pins['immutable_relocations'].items():
        require(sha(ROOT / path) == digest, f'Changed immutable relocation: {path}')
        relocation = read(path)
        entries = relocation_entries(relocation, path)
        for entry in entries:
            require(sha(ROOT / entry['path']) == entry['sha256'], f'Changed immutable evidence: {entry["path"]}')
            immutable_files.add(entry['path'])
    passed('Preserved candidate sources, full old public statements, and immutable relocated evidence')

    ledger = read(ledger_path)
    ledger_sha = sha(ledger_path)
    audit = read('verification/source-ledger-audit.json')
    require(audit['status'] == 'passed' and audit['concise_audit_sha256'] == report_sha and
            audit['ledger_sha256'] == ledger_sha and
            audit['audit_script_sha256'] == sha(ROOT / 'scripts/check_source_ledger.py'), 'Stale source ledger audit')
    all_records = ledger['environments'] + ledger['unnumbered_assertions']
    require(len(all_records) == 695, 'Source inventory size changed')
    for source in ledger['sources']:
        require(sha(ROOT / source['path']) == source['sha256'], f'Manuscript changed: {source["path"]}')
    for record in all_records:
        lines = (ROOT / record['path']).read_text().splitlines()
        exact = '\n'.join(lines[record['line_start']-1:record['line_end']])
        textkey = 'statement_tex' if 'statement_tex' in record else 'source_tex'
        hashkey = 'statement_sha256' if textkey == 'statement_tex' else 'source_sha256'
        require(exact == record[textkey] and hashlib.sha256(exact.encode()).hexdigest() == record[hashkey],
                f'Source span changed: {record["id"]}')
    def locator(loc):
        name, path, line = loc['declaration'], loc['path'], loc['line']
        require(name in by_name and by_name[name]['module'].replace('.', '/')+'.lean' == path, f'Wrong declaration owner: {name}')
        source = (ROOT / path).read_text().splitlines()
        pattern = r'\b(?:theorem|def|abbrev|structure|inductive)\s+' + re.escape(name.rsplit('.',1)[-1]) + r'(?:\s|[:({]|$)'
        require(1 <= line <= len(source) and re.search(pattern, source[line-1]), f'Stale source locator: {name}')
    wholes = [r for r in ledger['environments'] if r['concise_status'] == 'proved-in-concise']
    components = [c for r in ledger['environments'] for c in r['covered_components'] if c.get('status') == 'proved-in-concise']
    corrections = [i['corrected_source_evidence'] for i in ledger['unnumbered_inventory_scope']['CDI']['source_issues']
                   if i.get('corrected_source_evidence', {}).get('verification_status') == 'full-build-and-axiom-audit-passed']
    require((len(wholes),len(components),len(corrections)) == (32,133,3), 'Wrong whole/component/correction scope')
    require((audit['whole_assertions_proved'],audit['checked_component_records'],audit['checked_correction_records']) == (32,133,3),
            'Source audit totals disagree')
    for whole in wholes:
        cor = whole['correspondence']
        require(cor['coverage'] == 'full-named-assertion' and not cor['unmatched_source_clauses'], 'Partial whole mapping')
        require(cor['verification_report_sha256'] == report_sha and cor['verification_audit_started_utc'] == report['time_utc'], 'Stale whole proof evidence')
        check_digests(cor['verification_source_sha256'])
        for loc in walk(whole):
            if 'declaration' in loc and loc.get('path','').startswith('Concise/'):
                locator(loc)
        for n, axs in cor['axiom_dependencies'].items():
            require(set(axs) == set(report['axiom_reports'][n]), f'Whole axioms differ: {n}')
    for component in components:
        locator(component)
        require(component['verification_report_sha256'] == report_sha and
                component['verification_source_sha256'] == sha(ROOT / component['path']) and
                set(component['axioms']) == set(report['axiom_reports'][component['declaration']]), 'Stale component evidence')
    for correction in corrections:
        require(correction['source_status_transfer'] is False and correction['verification_report_sha256'] == report_sha,
                'Correction incorrectly transfers proof status or is stale')
        check_digests(correction['verification_source_sha256'])
        for loc in correction['declarations']:
            locator(loc)
            require(set(correction['axiom_dependencies'][loc['declaration']]) == set(report['axiom_reports'][loc['declaration']]), 'Stale correction axioms')
    passed('All 695 exact spans and fresh evidence: 32 whole assertions, 133 components, three separate corrections')

    by_id = {r['id']:r for r in all_records}
    ham = by_id['CDI:signed-moment-map-packets:proposition:hamiltonian-identity']
    require(ham['concise_status'] == 'open-to-map' and not ham['covered_components'], 'Whole Hamiltonian scope was promoted')
    for key in ['CDI:trace-projector-packets:proposition:projector-descent',
                'CDI:signed-moment-map-packets:proposition:affine-stabilizer-moment-readout',
                'CDI:signed-moment-map-packets:corollary:radial-moment-forms',
                'CDI:normalized-kernel-contrasts:corollary:radial-contrast-pair',
                'CDI:normalized-kernel-contrasts:proposition:radial-geodesic-readouts']:
        internal = by_id[key]['correspondence']['internal_solution_membership']
        require(internal['status'] == 'not-certified' and internal['formula'] is None and internal['certificate'] is None,
                f'Whole internal membership overclaimed: {key}')
    require(Counter(r['source'] for r in wholes) == Counter({'CDI': 30, 'FPL': 2}), 'Source-family counts differ')
    for key in ['CDI:normalized-kernel-contrasts:corollary:radial-contrast-pair',
                'CDI:normalized-kernel-contrasts:proposition:radial-geodesic-readouts']:
        require(by_id[key]['concise_status'] == 'proved-in-concise' and len(by_id[key]['covered_components']) == 2, 'New radial whole/component scope incomplete')
    all_pairs = by_id['CDI:normalized-kernel-contrasts:proposition:kernel-modulus-from-pair-modulus']
    require(all_pairs['concise_status'] == 'open-to-map' and len(all_pairs['covered_components']) == 2,
            'All-pairs whole remains open with exactly two non-log components')
    require({c['conjunction_clause'] for c in all_pairs['covered_components']} == {'first','second'} and
            all(c['declaration'] == 'Concise.KernelModulus.source_modulus_pair' and
                c['internal_solution_membership']['status'] == 'not-certified'
                for c in all_pairs['covered_components']), 'All-pairs component scope changed')
    issues = [r for r in ledger['unnumbered_inventory_scope']['CDI']['source_issues']
              if r['id'] == 'CDI:issue:ordinary-logarithm-off-diagonal-domain']
    require(len(issues) == 1, 'Missing or duplicate ordinary-log clarification')
    issue = issues[0]; ce = issue['corrected_source_evidence']
    require(issue['classification'] == 'domain-clarification' and issue['source_status_transfer'] is False and
            issue['affected_named_assertion_status_preserved'] == 'open-to-map' and
            ce['source_status_transfer'] is False and ce['status'] == 'ordinary-finite-log-domain-clarification-proved-in-concise' and
            ce['internal_solution_membership']['status'] == 'not-certified', 'Ordinary-log domain clarification overclaimed')
    require(len(wholes) < len(ledger['environments']), 'Whole source goal incorrectly closed')
    passed('Hamiltonian remains open; whole geometric internal membership remains not-certified')

    stages = read('verification/staged-drafts.json')
    require(len(stages) == 80 and len({s['path'] for s in stages}) == 80, 'Stage inventory must be exactly 80 unique records')
    for stage in stages:
        require(sha(ROOT / stage['path']) == stage['sha256'], f'Staged bytes changed: {stage["path"]}')
        successor = stage.get('integrated_successor')
        require(isinstance(successor,dict), f'Stage still pending: {stage["path"]}')
        require(successor['verification_status'] == 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed' and
                successor['report_sha256'] == report_sha and successor['report'] == 'verification/concise-audit.json' and
                successor['source_sha256'] == current_sources[successor['path']], f'Stale stage successor: {stage["path"]}')
    manifests = {}
    for path in sorted((ROOT / 'verification').glob('integration-*.json')):
        value = read(path)
        if isinstance(value,dict) and 'main_integration_audit' in value:
            link = value['main_integration_audit']
            require(link['status'] == 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed' and
                    bool(link['source_sha256']) and link['report_sha256'] == report_sha and link['report'] == 'verification/concise-audit.json', f'Stale manifest link: {path.name}')
            check_digests(link['source_sha256'])
            manifests[str(path.relative_to(ROOT))] = sha(path)
    require(len(manifests) == 33 and set(manifests) == {'verification/'+n for n in set(pins['old_manifests']) | set(pins['new_manifests'])},
            f'Expected exactly the 33 pinned current manifest links, got {len(manifests)}')
    for stage in stages:
        if stage['path'] in ['staging/PairingRoundtripDraft.lean','staging/FormulaRoundtripDraft.lean']:
            history = stage.get('historical_integrated_successors', [])
            require(any(x.get('source_sha256') == OLD_FORMULA_SHA and x.get('report_sha256') == PRE_INVERSE_REPORT_SHA
                        for x in history), f'Missing historical inverse stage successor: {stage["path"]}')
    require(len(pins['old_manifests']) == 30 and len(pins['new_manifests']) == 3, 'Wrong finalizer manifest input census')
    for name, entry in pins['old_manifests'].items():
        require(sha(ROOT / entry['path']) == entry['sha256'], f'Immutable predecessor manifest changed: {name}')
        predecessor, successor = read(entry['path']), read('verification/'+name)
        for key, value in predecessor.items():
            if key == 'historical_main_integration_audits':
                require(successor.get(key, [])[:len(value)] == value, f'Historical link prefix changed: {name}')
            elif key != 'main_integration_audit':
                require(successor.get(key) == value, f'Historical top-level field changed: {name}:{key}')
        require(predecessor['main_integration_audit'] in successor['historical_main_integration_audits'],
                f'Prior report link lost: {name}')
        require(successor['historical_main_integration_audits']==predecessor.get('historical_main_integration_audits',[])+[predecessor['main_integration_audit']],
                'Historical report links are not exactly append-only: '+name)
        require(set(successor)==set(predecessor)|{'historical_main_integration_audits','pre_domain_frame_manifest','domain_frame_checkpoint'},
                'Unexpected historical manifest field: '+name)
        require(successor['pre_domain_frame_manifest'] == entry, 'Wrong predecessor preservation reference')
        note = successor['domain_frame_checkpoint']
        require(note['report'] == 'verification/concise-audit.json' and note['report_sha256'] == report_sha,
                'Domain/frame checkpoint note stale')
        changed = {q: h for q, h in predecessor['main_integration_audit']['source_sha256'].items()
                   if current_sources[q] != h}
        require(set(changed) <= {'Concise/ConstructiveCompleteness.lean'}, 'Unexpected predecessor source substitution')
        updates = note['proof_successors']
        require({u['path']: u['predecessor_source_sha256'] for u in updates} == changed and len(updates) == len(changed),
                'Domain/frame proof-successor record incomplete')
        for update in updates:
            require(update['successor_source_sha256'] == COMPLETE_SHA and update['successor_evidence'] == 'verification/integration-empty-completeness-children.json', 'Wrong current finite-child proof successor')
            require('historical' in update['preservation_scope'] and 'bodies' in update['preservation_scope'], 'Historical proof-body distinction missing')

    for name, entry in pins['new_manifests'].items():
        require(sha(ROOT / entry['frozen_path']) == entry['sha256'], 'Frozen new manifest changed: ' + name)
        frozen, linked = read(entry['frozen_path']), read('verification/' + name)
        require(linked['historical_direct_check_status'] == frozen['status'], 'New private status was lost')
        require(all(linked.get(k) == value for k, value in frozen.items() if k != 'status'), 'New private proof evidence silently rewritten: ' + name)
        require(set(linked)==set(frozen)|{'historical_direct_check_status','main_integration_audit'}, 'Unexpected new linked-manifest field: '+name)
    for stage in stages:
        for additional in stage.get('additional_integrated_successors', []):
            require(additional['source_sha256'] == current_sources[additional['path']], 'Stale additional stage successor')
    passed('All 80 staged hashes/current successors, 33 current manifest links, and 30 preserved predecessor records')

    # Finalizer-specific historical successor fields are checked below; unlike
    # current links, immutable predecessor proof counts are not treated as current.
    histories = {}
    for name, old_sha, new_sha in [('integration-constructive-formula-roundtrip.json',OLD_FORMULA_SHA,FORMULA_SHA),
                                  ('integration-witness.json',OLD_WITNESS_SHA,WITNESS_SHA)]:
        item = read('verification/'+name)
        require(item.get('historical_main_integration_audits'), f'Missing preserved predecessor links: {name}')
        successor = item.get('proof_successor')
        require(isinstance(successor,dict), f'Missing proof-successor distinction: {name}')
        encoded = json.dumps(successor, sort_keys=True)
        require(successor['predecessor_source_sha256'] == old_sha and successor['successor_source_sha256'] == new_sha,
                f'Proof successor lacks exact old/new sources: {name}')
        require(any(word in encoded.lower() for word in ['historical','predecessor']), f'Historical proof-body scope missing: {name}')
        histories[name] = successor
    refresh = read('verification/integration-soundness-consumers.json')['dependency_refresh']
    require(refresh['unchanged_bridge_source_sha256'] == current_sources['Concise/ConstructiveCertifiedSoundness.lean'] and
            refresh['dependency_sha256'] == FORMULA_SHA and refresh['current_encoded_sound_axioms'] == [] and
            set(refresh['current_legacy_checked_sound_axioms']) == STANDARD, 'Wrong unchanged-bridge dependency refresh')
    passed('Historical formula/witness claims and unchanged bridge source are distinguished from current proof dependencies')

    freshness = read(f'verification/{PREFIX}-final-freshness.json')
    reconciliation = read(f'verification/{PREFIX}-reconciliation.json')
    require(freshness['status'] == 'passed' and freshness['main_report_sha256'] == report_sha, 'Stale final freshness')
    require(freshness['goal_status'] == 'active', 'Overall goal is no longer explicitly open')
    require((reconciliation['ledger_whole'], reconciliation['ledger_components'], reconciliation['checked_corrections']) == (32, 133, 3), 'Final reconciliation source counts differ')
    require((reconciliation['source_files'], reconciliation['staged_total'], reconciliation['main_linked_manifests']) == (102, 80, 33), 'Final reconciliation inventory differs')
    require(reconciliation['status'] == 'passed' and reconciliation['report_sha256'] == report_sha and
            reconciliation['source_sha256'] == current_sources and reconciliation['goal_status'] == 'active', 'Stale reconciliation')
    require(freshness['reconciliation_sha256'] == sha(ROOT/f'verification/{PREFIX}-reconciliation.json') and
            freshness['source_ledger_report_sha256'] == sha(ROOT/'verification/source-ledger-audit.json') and
            freshness['foundation_report_sha256'] == sha(ROOT/'verification/foundation-core-audit.json'),
            'Stale final dependent-report hashes')
    require(set(freshness['linked_manifests']) == set(manifests), 'Final freshness manifest list differs')
    actual_counts = {
        'public_theorems': report['theorem_count'],
        'owned_declarations': len(owned), 'owned_theorems': sum(r['kind'] == 'theorem' for r in owned),
        'certificate_routes': len(report['certificate_route_audit']),
        'construction_routes': len(report['geometric_construction_audit']['routes']),
        'checker_executables': len(report['checker_replacement_audit']['executables']),
        'checker_equivalences': len(report['checker_replacement_audit']['equivalences']),
        'membership_definitions': len(report['membership_implementation_audit']['definitions']),
        'membership_equivalences': len(report['membership_implementation_audit']['equivalences']),
        'witness_codes': len(report['witness_implementation_audit']['code_definitions']),
        'witness_equivalences': len(report['witness_implementation_audit']['equivalences']),
        'witness_consumers': len(report['witness_implementation_audit']['witness_consumers']),
        'direct_witness_routes': len(report['witness_implementation_audit']['direct_proofs']),
        'numeric_soundness_routes': len(report['numeric_soundness_audit']['routes']),
        'structural_membership_routes': len(report['structural_solution_audit']['routes']),
        'domain_frame_routes': len(report['domain_frame_audit']['routes']),
    }
    require(all(reconciliation[k] == value and freshness[k] == value for k, value in actual_counts.items()),
            'Final metadata totals differ from fresh report')
    exact_matches = domain_matches
    require(reconciliation['new_private_main_owned_matches'] == freshness['new_private_main_owned_matches'] == exact_matches,
            'Private/main declaration census was not reconciled exactly')
    require((reconciliation['preserved_completeness_owned_types'], reconciliation['preserved_other_completeness_bodies'],
             reconciliation['changed_completeness_bodies'], reconciliation['unchanged_membership_owned_declarations'],
             reconciliation['unchanged_radial_log_owned_declarations']) == (10,9,1,18,26) and
            reconciliation['empty_axiom_finite_child_helper'] is True, 'Finite-child preservation metadata misstated')

    require(set(reconciliation['documentation_sha256']) == set(pins['documentation_sha256']), 'Incomplete current documentation map')
    check_digests(reconciliation['documentation_sha256'])
    require(reconciliation['finalizer_sha256'] == sha(FINALIZER/'finalize_checkpoint.py') and
            reconciliation['common_guards_sha256'] == sha(FINALIZER/'checkpoint_common.py') and
            reconciliation['input_pins_sha256'] == pins_sha and
            freshness['helper_sha256'] == sha(FINALIZER/'check_final_freshness.py') and
            reconciliation['documentation_helper_sha256'] == sha(FINALIZER/'documentation.py'), 'Finalization helper evidence changed')
    require(sha(report_path) == report_sha and sha(ledger_path) == ledger_sha and sha(pins_path) == pins_sha,
            'Reports or finalizer input pins changed during review')
    require(current_sources == {p:sha(ROOT/p) for p in current_sources}, 'Canonical sources changed during review')
    passed('Current finalization links, active goal, and end-of-review no-drift guard')
    return {'status':'independent-read-only-final-state-review-passed','time_utc':datetime.now(timezone.utc).isoformat(),
            'root':str(ROOT),'main_report_sha256':report_sha,'ledger_sha256':ledger_sha,'checks_passed':checks,
            'counts':{'canonical_sources':102,'public_theorems':report['theorem_count'],
                      'owned_declarations':len(owned),'owned_theorems':sum(r['kind']=='theorem' for r in owned),
                      'source_records':695,'whole_assertions':32,'components':133,'separate_corrections':3,
                      'integrated_stages':80,'current_manifest_links':33},'module_counts':modules,
            'immutable_evidence_files_checked':len(immutable_files),'finalizer_inputs_sha256':pins_sha,
            'fresh_report_counts':actual_counts,'structural_evidence_sha256':structural_evidence,'domain_frame_evidence_sha256':domain_evidence,'historical_successors':histories,'review_scope':'Read-only rehash/schema/source/evidence review. No Lean, Lake, checker or finalizer execution. Only this private review output is written.',
            'review_script_sha256':sha(Path(__file__)),'manifest_current_links':manifests,
            'evidence_sha256':{str(p.relative_to(ROOT)):sha(p) for p in [report_path,ledger_path,
                ROOT/'verification/concise-dependencies.json',ROOT/'verification/source-ledger-audit.json',
                ROOT/'verification/staged-drafts.json',ROOT/f'verification/{PREFIX}-final-freshness.json',
                ROOT/f'verification/{PREFIX}-reconciliation.json']}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report-sha256', required=True, help='Exact report SHA supplied after finalization')
    parser.add_argument('--output', type=Path, default=PRIVATE/'final-state-review.json')
    args = parser.parse_args()
    require(args.output.resolve().is_relative_to(Path('/private/tmp')), 'Review output must stay private')
    try:
        result = main(args.report_sha256)
    except Exception as error:
        result = {'status':'failed','error':str(error),'time_utc':datetime.now(timezone.utc).isoformat(),
                  'review_script_sha256':sha(Path(__file__))}
        args.output.write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result));sys.exit(1)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'checks':len(result['checks_passed']),'output':str(args.output),'sha256':sha(args.output)}))
