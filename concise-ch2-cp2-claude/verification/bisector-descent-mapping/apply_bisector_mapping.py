#!/usr/bin/env python3
"""Prepared, never executed by its author. Root-only post-audit whole-source mapping.

Default checks fresh full-main evidence and previews counts. --apply writes only
this one reviewed source record.
The single complete bisector descent assertion is promoted only after all gates pass. Prior evidence refresh and
the source checker remain separate root steps.
"""
from pathlib import Path
import argparse
import copy
import hashlib
import json
import re

ROOT = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
PLAN = Path(__file__).with_name('mapping-plan.json')
PLAN_SHA256 = 'f1e4a26ccb2c814f10e9f99b0501ddf5da62999a5665d6a479e91f03a2cfb6a9'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def require(test, message):
    if not test:
        raise ValueError(message)

def counts(ledger):
    issues = ledger['unnumbered_inventory_scope']['CDI']['source_issues']
    return {
        'whole': sum(e['concise_status'] == 'proved-in-concise' for e in ledger['environments']),
        'components': sum(c.get('status') == 'proved-in-concise'
            for e in ledger['environments'] for c in e['covered_components']),
        'corrections': sum(i.get('corrected_source_evidence', {}).get('verification_status') ==
            'full-build-and-axiom-audit-passed' for i in issues),
    }

def prepare():
    require(sha(PLAN) == PLAN_SHA256, 'Reviewed mapping plan changed')
    plan = json.loads(PLAN.read_text())
    require(sha(ROOT / plan['source']) == plan['source_sha256'], 'Original manuscript changed')
    require(sha(ROOT / plan['review_path']) == plan['review_sha256'], 'Preserve exact source-scope review first')
    ir = plan['independent_review']
    require(sha(ROOT / ir['preserved_path']) == ir['sha256'], 'Independent review changed or missing')
    for path, digest in plan['canonical_source_sha256'].items():
        require(sha(ROOT / path) == digest, 'Reviewed canonical source changed: ' + path)
    evidence = plan['canonical_audit_evidence']
    ep = ROOT / evidence['preserved_path']
    require(sha(ep) == evidence['sha256'], 'Preserve exact canonical verification manifest first')
    private = json.loads(ep.read_text())
    require(private['status'] == evidence['status'] and
            private['canonical_source_sha256'] == plan['canonical_source_sha256'], 'Private source/status mismatch')
    require(private['owned_declarations'] == private['all_owned_types_bodies_universes_preserved'] == 20 and
            private['owned_theorems'] == 15 and private['source_named_signatures'] == 16 and
            private['owned_by_module'] == {'Concise.BisectorDescent': 20} and
            private['required_forbidden_routes'] == 5 and private['all_owned_axiom_sets_preserved'] and
            private['all_owned_builtin_memo_equal'] and set(private['axiom_union']) <= ALLOWED,
            'Incomplete private preservation/owned/routes audit')
    report_path = ROOT / 'verification/concise-audit.json'
    report_hash = sha(report_path)
    report = json.loads(report_path.read_text())
    require(report['status'] == 'passed' and report['root'] == str(ROOT), 'Fresh full main audit has not passed')
    current = {str(p.relative_to(ROOT)): sha(p)
        for p in [ROOT / 'Concise.lean', *sorted((ROOT / 'Concise').rglob('*.lean'))]}
    require(len(current) == plan['expected_main_source_count'] and current == report['source_sha256'],
            'Main audit lacks the exact full current106-source set')
    require(sha(ROOT / 'scripts/check_concise.py') == report['audit_script_sha256'], 'Main checker changed')
    for path, digest in report['audit_helpers_sha256'].items():
        require(sha(ROOT / path) == digest, 'Main audit helper changed: ' + path)
    require(report['copied_drk_snapshot']['unchanged'] and report['original_snapshot']['unchanged'],
            'Original or frozen Drk snapshot was not verified unchanged')
    require(set(report['axiom_union']) <= ALLOWED and
            set(report['owned_declaration_audit']['axiom_union']) <= ALLOWED, 'Nonstandard main axioms')
    deps = json.loads((ROOT / report['dependency_report']).read_text())
    for path, digest in deps['reachable_source_sha256'].items():
        require(sha(ROOT / path) == digest, 'Stale dependency source: ' + path)
    rows = {r['name']: r for r in deps['declarations']}
    require(len(rows) == len(deps['declarations']), 'Duplicate compiled declaration name')
    for module, contract in plan['owned_contract'].items():
        actual = {n: {'kind': r['kind'], 'axioms': sorted(r['axioms'])}
                  for n, r in rows.items() if r['module'] == module}
        require(actual == contract, 'Exact compiled owned contract differs: ' + module)
        require(all(rows[n]['axioms_audited'] for n in contract), 'Incomplete actual owned axiom audit: ' + module)
    signatures = (ROOT / report['signature_report']).read_text()
    locations = {}
    for item in plan['expected_signature_headers']:
        name, path = item['declaration'], item['path']
        require(name in rows, 'Missing compiled declaration: ' + name)
        row = rows[name]
        require(row['module'].replace('.', '/') + '.lean' == path, 'Wrong compiled owner: ' + name)
        require(row['axioms_audited'] and set(row['axioms']) <= ALLOWED, 'Invalid declaration audit: ' + name)
        if item['kind'] == 'theorem':
            require(row['kind'] == 'theorem' and name in report['theorems'] and name in report['axiom_reports'],
                    'Missing fresh theorem query: ' + name)
            require(set(row['axioms']) == set(report['axiom_reports'][name]), 'Theorem axiom evidence differs: ' + name)
            require(re.search(re.escape(name) + r'(?:\.\{[^}]*\})?(?=\s|:|\()', signatures),
                    'Missing fresh public theorem signature query: ' + name)
        # Main signature inventory queries the 11 public theorems. All 16
        # source headers retain compiled-owner/axiom checks and independently
        # preserved exact private #check signatures, including the five definitions/abbreviation.
        text = (ROOT / path).read_text()
        pattern = (r'^(?:@\[[^\]\n]*\][ \t]+)?(?:noncomputable[ \t]+)?'
                   r'(?:theorem|def|abbrev)[ \t]+' + re.escape(name.rsplit('.', 1)[-1]) + r'(?:\s|[:({]|$)')
        matches = list(re.finditer(pattern, text, re.M))
        require(len(matches) == 1, 'Missing or ambiguous source locator: ' + name)
        match = matches[0]
        require(text[match.start():text.index(':=', match.start())].strip() == item['source_header'],
                'Reviewed source header changed: ' + name)
        locations[name] = {'declaration': name, 'path': path, 'line': text[:match.start()].count('\n') + 1}

    def closure(root):
        pending, seen = [root], set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            require(name in rows, 'Missing fresh local dependency: ' + name)
            pending.extend(rows[name]['type_references'])
            pending.extend(rows[name]['body_references'])
        return seen

    # Main graph expands Drk/Concise. External Mathlib dependencies and exclusions
    # retain the independently checked full private routes, not a false main claim.
    for route in plan['required_main_routes']:
        root = route['root']
        require(root in report['geometric_construction_audit']['routes'], 'Missing main route gate: ' + root)
        reached = closure(root)
        required = {n for n in route['required'] if n.startswith(('Concise.', 'Drk.'))}
        forbidden = {n for n in route['forbidden'] if n.startswith(('Concise.', 'Drk.'))}
        require(required <= reached, 'Missing actual required local dependency: ' + root)
        require(not forbidden.intersection(reached), 'Forbidden local shortcut: ' + root)
        for prefix in route['forbidden_prefixes']:
            require(not any(n.startswith(prefix) for n in reached), 'Forbidden local prefix: ' + root)
        for fragment in route['forbidden_name_fragments']:
            require(not any(fragment in n for n in reached), 'Forbidden assumed metric supplier: ' + root)

    path = ROOT / 'provenance/compact-dual-source-ledger.json'
    require(sha(path) == plan['baseline_ledger_sha256'], 'Pre-mapping ledger changed; review before applying')
    before = json.loads(path.read_text())
    require(counts(before) == plan['counts_before'], 'Unexpected pre-mapping totals')
    require(len(before['environments']) + len(before['unnumbered_assertions']) == 695, 'Source inventory changed')
    for src in before['sources']:
        require(sha(ROOT / src['path']) == src['sha256'], 'Original ledger source changed')
    indices = [i for i, e in enumerate(before['environments']) if e['id'] == plan['target_original']['id']]
    require(len(indices) == 1, 'Missing or duplicate source row')
    idx = indices[0]
    require(before['environments'][idx] == plan['target_original'], 'Reviewed open source row changed')
    original = plan['target_original']
    require(original['concise_status'] == 'open-to-map' and not original['covered_components'], 'Unexpected preexisting mapping')
    text = '\n'.join((ROOT / original['path']).read_text().splitlines()[original['line_start']-1:original['line_end']])
    require(text == original['statement_tex'] and hashlib.sha256(text.encode()).hexdigest() == original['statement_sha256'], 'Exact named source span changed')
    for span in plan['source_span_evidence']:
        text = '\n'.join((ROOT / span['path']).read_text().splitlines()[span['line_start']-1:span['line_end']])
        require(text == span['source_tex'] and hashlib.sha256(text.encode()).hexdigest() == span['source_sha256'], 'Exact source context changed')
    ledger = copy.deepcopy(before)
    entry = ledger['environments'][idx]
    cor = copy.deepcopy(plan['correspondence'])
    supporting = cor.pop('supporting_names')
    cor.update(locations[plan['endpoints'][0]])
    cor['declarations'] = [locations[n] for n in plan['endpoints']]
    cor['supporting_declarations'] = [locations[n] for n in supporting]
    cor['source_review'] = plan['review_path']
    cor['source_review_sha256'] = plan['review_sha256']
    cor['independent_source_review'] = copy.deepcopy(ir)
    cor['private_verification_manifest'] = evidence['preserved_path']
    cor['private_verification_manifest_sha256'] = evidence['sha256']
    cor['verification_status'] = 'full-build-and-axiom-audit-passed'
    cor['verification_report'] = 'verification/concise-audit.json'
    cor['verification_report_sha256'] = report_hash
    cor['verification_audit_started_utc'] = report['time_utc']
    cor['verification_report_status'] = 'Fresh exact-source main build, all-owned/public axioms and actual dependency routes passed; whole internal certification remains separate.'
    cor['verification_source_sha256'] = {p: current[p] for p in sorted({locations[n]['path'] for n in plan['endpoints']+supporting})}
    cor['axiom_dependencies'] = {n: report['axiom_reports'][n] for n in plan['endpoints']}
    entry['concise_status'] = 'proved-in-concise'
    entry['correspondence'] = cor
    for component in plan['components']:
        name = component['declaration']; location = locations[name]
        entry['covered_components'].append({**copy.deepcopy(component), **location,
            'status': 'proved-in-concise', 'verification_status': 'full-build-and-axiom-audit-passed',
            'verification_report_sha256': report_hash, 'verification_source_sha256': current[location['path']],
            'axioms': report['axiom_reports'][name], 'source_review': plan['review_path'],
            'source_review_sha256': plan['review_sha256'],
            'internal_solution_membership': copy.deepcopy(plan['internal_solution_membership'])})
    for key,value in original.items():
        if key not in {'concise_status','covered_components'}:
            require(entry[key] == value, 'Original source field changed: '+key)
    require(cor['internal_solution_membership']['status']=='not-certified', 'Whole internal certification must remain absent')
    require(counts(ledger) == plan['counts_after'], 'Unexpected resulting counts')
    restored = copy.deepcopy(ledger)
    restored['environments'][idx] = copy.deepcopy(before['environments'][idx])
    require(restored == before, 'Mutation beyond one reviewed source row')
    return path, ledger, report_hash

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    path, ledger, report_hash = prepare()
    if args.apply:
        path.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + '\n')
    print(json.dumps({'applied': args.apply, 'new_whole_assertions': 1, 'new_components': 1,
        'new_correction_records': 0, 'totals': counts(ledger), 'report_sha256': report_hash,
        'next': 'Root refreshes old metadata-only evidence and runs the source checker.'}, indent=2))

if __name__ == '__main__':
    main()
