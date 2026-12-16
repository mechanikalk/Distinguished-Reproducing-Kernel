#!/usr/bin/env python3
"""Root-only exact two-row source mapping, after a fresh audited main build.

The author only prepares this helper. A sealed ready plan and its explicit
SHA-256 are required. Default is a read-only preview; --apply is the sole write.
It does not refresh other evidence, change manuscript text, or certify internal
ProofMember membership.
"""
from pathlib import Path
import argparse
import copy
import hashlib
import json
import re
from correction_guards import PREDECESSOR, verify_predecessors, check_correction_review
from correction_guards import check_original_snapshot, check_metadata_review, check_metadata_adjustment

ROOT = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def load(path):
    return json.loads(path.read_text())


def counts(ledger):
    issues = ledger['unnumbered_inventory_scope']['CDI']['source_issues']
    return {
        'whole': sum(e['concise_status'] == 'proved-in-concise' for e in ledger['environments']),
        'components': sum(c.get('status') == 'proved-in-concise'
            for e in ledger['environments'] for c in e['covered_components']),
        'corrections': sum(i.get('corrected_source_evidence', {}).get('verification_status') ==
            'full-build-and-axiom-audit-passed' for i in issues),
    }


def prepare(plan_path, plan_sha256):
    verify_predecessors()
    require(sha(plan_path) == plan_sha256, 'Sealed plan SHA-256 differs')
    plan = load(plan_path)
    require(plan['ready'] is True and plan['pending'] == [], 'Mapping plan not ready')
    require(sha(ROOT / plan['source']) == plan['source_sha256'], 'Manuscript changed')
    require(sha(ROOT / plan['review_path']) == plan['review_sha256'], 'Source-scope review changed')
    independent = plan['independent_review']
    require(sha(ROOT / independent['preserved_path']) == independent['sha256'], 'Independent review changed')
    require(plan['expected_main_source_count'] == 111, 'Unexpected main scope; review before changing it')
    require(plan['counts_before'] == {'whole': 33, 'components': 134, 'corrections': 3} and
            plan['counts_after'] == {'whole': 35, 'components': 136, 'corrections': 3}, 'Wrong mapping delta')
    for path, digest in plan['canonical_source_sha256'].items():
        require(sha(ROOT / path) == digest, 'Canonical source changed: ' + path)
    require(set(plan['canonical_source_sha256']) == {
        'Concise/BisectorReadouts.lean', 'Concise/PairingPreservingMaps.lean'}, 'Wrong canonical module set')
    evidence = plan['canonical_audit_evidence']
    ep = ROOT / evidence['preserved_path']
    require(sha(ep) == evidence['sha256'], 'Canonical manifest changed or not preserved')
    private = load(ep)
    require(private['status'] == 'passed-canonical-preservation', 'Canonical preservation not passed')
    require(private['canonical_source_sha256'] == plan['canonical_source_sha256'], 'Canonical manifest source mismatch')
    require(private['owned_declarations'] == private['all_owned_types_bodies_universes_preserved'] == 27 and
            private['owned_theorems'] == 21 and private['source_named_signatures'] == 20 and
            private['owned_by_module'] == {'Concise.BisectorReadouts': 10, 'Concise.PairingPreservingMaps': 17} and
            private['required_forbidden_routes'] == 12 and private['all_owned_axiom_sets_preserved'] and
            private['all_owned_builtin_memo_equal'] and set(private['axiom_union']) <= ALLOWED,
            'Canonical preservation/ownership/signature/full-route audit incomplete')
    for name, digest in private['files'].items():
        require(isinstance(digest, str) and sha(ep.parent / name) == digest,
                'Canonical manifest artifact changed: ' + name)
    report_path = ROOT / 'verification/concise-audit.json'
    report_hash = sha(report_path)
    require(report_hash == plan['expected_main_report_sha256'], 'Fresh sealed main report changed')
    report = load(report_path)
    require(report['status'] == 'passed' and report['root'] == str(ROOT), 'Main audit not passed in working copy')
    current = {str(p.relative_to(ROOT)): sha(p)
        for p in [ROOT / 'Concise.lean', *sorted((ROOT / 'Concise').rglob('*.lean'))]}
    require(len(current) == 111 and current == report['source_sha256'], 'Main report source set stale or incomplete')
    require(sha(ROOT / 'scripts/check_concise.py') == report['audit_script_sha256'] ==
            plan['expected_checker_sha256'], 'Main checker changed')
    for path, digest in report['audit_helpers_sha256'].items():
        require(sha(ROOT / path) == digest, 'Main audit helper changed: ' + path)
    snapshot_observation = check_original_snapshot(report, ROOT)
    require(snapshot_observation['classification']['non_metadata']['unchanged'],
            'A non-metadata original source changed')
    check_metadata_review(ROOT, PREDECESSOR, plan['metadata_aware_review'])
    check_metadata_adjustment(report, ROOT, plan['snapshot_metadata_adjustment'], current)
    require(set(report['axiom_union']) <= ALLOWED and
            set(report['owned_declaration_audit']['axiom_union']) <= ALLOWED, 'Unexpected main axioms')
    deps = load(ROOT / report['dependency_report'])
    for path, digest in deps['reachable_source_sha256'].items():
        require(sha(ROOT / path) == digest, 'Stale dependency source: ' + path)
    rows = {r['name']: r for r in deps['declarations']}
    require(len(rows) == len(deps['declarations']), 'Duplicate compiled declaration')
    for module, contract in plan['owned_contract'].items():
        actual = {n: {'kind': r['kind'], 'axioms': sorted(r['axioms'])}
                  for n, r in rows.items() if r['module'] == module}
        require(actual == contract, 'Compiled owned contract differs: ' + module)
        require(all(rows[n]['axioms_audited'] for n in contract), 'Incomplete owned axiom audit: ' + module)
    require(sum(map(len, plan['owned_contract'].values())) == 27, 'Wrong owned inventory')
    signatures = (ROOT / report['signature_report']).read_text()
    locations = {}
    headers = plan['expected_signature_headers']
    require(len(headers) == 20 and sum(h['kind'] == 'theorem' for h in headers) == 14,
            'Wrong reviewed source/public-signature inventory')
    for item in headers:
        name, path = item['declaration'], item['path']
        require(name in rows, 'Missing compiled declaration: ' + name)
        row = rows[name]
        require(row['module'].replace('.', '/') + '.lean' == path, 'Wrong compiled owner: ' + name)
        require(row['axioms_audited'] and set(row['axioms']) <= ALLOWED, 'Invalid axiom audit: ' + name)
        if item['kind'] == 'theorem':
            require(row['kind'] == 'theorem' and name in report['theorems'] and name in report['axiom_reports'],
                    'Missing fresh theorem query: ' + name)
            require(set(row['axioms']) == set(report['axiom_reports'][name]), 'Theorem axioms differ: ' + name)
            require(re.search(re.escape(name) + r'(?:\.\{[^}]*\})?(?=\s|:|\()', signatures),
                    'Missing fresh theorem signature: ' + name)
        text = (ROOT / path).read_text()
        pattern = (r'^(?:@\[[^\]\n]*\][ \t]+)?(?:noncomputable[ \t]+)?'
                   r'(?:theorem|def|abbrev)[ \t]+' + re.escape(name.rsplit('.', 1)[-1]) + r'(?:\s|[:({]|$)')
        matches = list(re.finditer(pattern, text, re.M))
        require(len(matches) == 1, 'Missing or ambiguous source locator: ' + name)
        match = matches[0]
        require(text[match.start():text.index(':=', match.start())].strip() == item['source_header'],
                'Reviewed source declaration prefix changed: ' + name)
        locations[name] = {'declaration': name, 'path': path, 'line': text[:match.start()].count('\n') + 1}

    def closure(root):
        pending, seen = [root], set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            require(name in rows, 'Missing fresh local dependency: ' + name)
            seen.add(name)
            pending.extend(rows[name]['type_references'])
            pending.extend(rows[name]['body_references'])
        return seen

    routes = plan['required_main_routes']
    require(len(routes) == len({r['root'] for r in routes}) == 12, 'Wrong route inventory')
    for route in routes:
        require({'root', 'required', 'forbidden', 'forbidden_name_fragments'} <= set(route) <=
                {'root', 'required', 'forbidden', 'forbidden_name_fragments', 'forbidden_prefixes'},
                'Unexpected reviewed route schema')
        require(all(isinstance(route[key], list) and all(isinstance(n, str) for n in route[key])
                    for key in set(route) - {'root'}), 'Invalid route list')
        root = route['root']
        require(root in report['geometric_construction_audit']['routes'], 'Missing main route gate: ' + root)
        reached = closure(root)
        required = {n for n in route['required'] if n.startswith(('Concise.', 'Drk.'))}
        forbidden = {n for n in route['forbidden'] if n.startswith(('Concise.', 'Drk.'))}
        require(required <= reached and not forbidden & reached, 'Wrong actual local dependency route: ' + root)
        for prefix in route.get('forbidden_prefixes', []):
            require(not any(n.startswith(prefix) for n in reached), 'Forbidden local prefix: ' + root)
        for fragment in route['forbidden_name_fragments']:
            require(not any(fragment in n for n in reached), 'Forbidden local name fragment: ' + root)
    # External imported routes are supplied by the exact preserved canonical
    # full-graph audits above. The main graph is explicitly local Drk/Concise.
    path = ROOT / 'provenance/compact-dual-source-ledger.json'
    require(sha(path) == plan['baseline_ledger_sha256'], 'Pre-mapping ledger changed')
    before = load(path)
    require(counts(before) == plan['counts_before'], 'Unexpected pre-mapping totals')
    require(len(before['environments']) + len(before['unnumbered_assertions']) == 695, 'Inventory changed')
    for source in before['sources']:
        require(sha(ROOT / source['path']) == source['sha256'], 'Ledger manuscript changed')
    for span in plan['source_span_evidence']:
        text = '\n'.join((ROOT / span['path']).read_text().splitlines()[span['line_start']-1:span['line_end']])
        require(text == span['source_tex'] and hashlib.sha256(text.encode()).hexdigest() == span['source_sha256'],
                'Exact source context changed')
    mappings = plan['mappings']
    require(len(mappings) == 2 and {m['target_original']['id'] for m in mappings} == {
        'CDI:signed-polarity-and-bisectors:proposition:bisector-as-equal-pair-modulus',
        'CDI:signed-polarity-and-bisectors:proposition:unitary-covariance'}, 'Wrong source targets')
    ledger = copy.deepcopy(before)
    indices = []
    for mapping in mappings:
        original = mapping['target_original']
        found = [i for i, entry in enumerate(before['environments']) if entry['id'] == original['id']]
        require(len(found) == 1, 'Missing or duplicate source row')
        idx = found[0]
        indices.append(idx)
        require(before['environments'][idx] == original, 'Reviewed open source row changed')
        require(original['concise_status'] == 'open-to-map' and original['covered_components'] == [],
                'Unexpected pre-existing mapping')
        text = '\n'.join((ROOT / original['path']).read_text().splitlines()[original['line_start']-1:original['line_end']])
        require(text == original['statement_tex'] and hashlib.sha256(text.encode()).hexdigest() == original['statement_sha256'],
                'Exact source assertion changed')
        entry = ledger['environments'][idx]
        cor = copy.deepcopy(mapping['correspondence'])
        require(cor['coverage'] == 'full-named-assertion' and cor['unmatched_source_clauses'] == [],
                'Incomplete source correspondence')
        internal = cor['internal_solution_membership']
        require(internal['status'] == 'not-certified' and internal['formula'] is None and internal['certificate'] is None,
                'Internal certification must remain absent')
        supporting = cor.pop('supporting_names')
        for clause in cor['clause_mapping']:
            clause['declarations'] = [locations[n] for n in clause.pop('declaration_names')]
        endpoints = mapping['endpoints']
        require(len(endpoints) == 1 and len(mapping['components']) == 1, 'Unexpected clause accounting')
        cor.update(locations[endpoints[0]])
        cor['declarations'] = [locations[n] for n in endpoints]
        cor['supporting_declarations'] = [locations[n] for n in supporting]
        cor['source_review'] = plan['review_path']
        cor['source_review_sha256'] = plan['review_sha256']
        cor['independent_source_review'] = copy.deepcopy(independent)
        cor['private_verification_manifest'] = evidence['preserved_path']
        cor['private_verification_manifest_sha256'] = evidence['sha256']
        cor['verification_status'] = 'full-build-and-axiom-audit-passed'
        cor['verification_report'] = 'verification/concise-audit.json'
        cor['verification_report_sha256'] = report_hash
        cor['verification_audit_started_utc'] = report['time_utc']
        cor['verification_report_status'] = 'Fresh exact-source main build, public/all-owned axiom queries and actual local routes passed; preserved canonical audit covers imported full routes. Whole internal certification remains separate.'
        cor['verification_source_sha256'] = {p: current[p]
            for p in sorted({locations[n]['path'] for n in endpoints + supporting})}
        cor['axiom_dependencies'] = {n: report['axiom_reports'][n] for n in endpoints}
        entry['concise_status'] = 'proved-in-concise'
        entry['correspondence'] = cor
        for component in mapping['components']:
            name = component['declaration']
            location = locations[name]
            entry['covered_components'].append({**copy.deepcopy(component), **location,
                'status': 'proved-in-concise', 'verification_status': 'full-build-and-axiom-audit-passed',
                'verification_report_sha256': report_hash, 'verification_source_sha256': current[location['path']],
                'axioms': report['axiom_reports'][name], 'source_review': plan['review_path'],
                'source_review_sha256': plan['review_sha256'],
                'internal_solution_membership': copy.deepcopy(mapping['internal_solution_membership'])})
        for key, value in original.items():
            if key not in {'concise_status', 'covered_components'}:
                require(entry[key] == value, 'Original source metadata changed: ' + key)
    require(counts(ledger) == plan['counts_after'], 'Wrong resulting counts')
    restored = copy.deepcopy(ledger)
    for idx in indices:
        restored['environments'][idx] = copy.deepcopy(before['environments'][idx])
    require(restored == before, 'Mutation outside two reviewed source rows')
    require(sha(report_path) == report_hash and all(sha(ROOT / p) == h for p, h in current.items()),
            'Main source/report changed during review')
    return path, ledger, report_hash


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--plan-sha256', required=True)
    parser.add_argument('--apply', action='store_true')
    parser.add_argument('--correction-review-sha256', required=True)
    args = parser.parse_args()
    check_correction_review(args.correction_review_sha256)
    path, ledger, report_hash = prepare(args.plan, args.plan_sha256)
    if args.apply:
        path.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + '\n')
    print(json.dumps({'applied': args.apply, 'new_whole_assertions': 2, 'new_components': 2,
        'new_corrections': 0, 'totals': counts(ledger), 'report_sha256': report_hash,
        'next': 'Root refreshes old metadata-only evidence and runs the unchanged source checker.'}, indent=2))


if __name__ == '__main__':
    main()
