#!/usr/bin/env python3
"""Prepared only: map the exact two CDI radial kernel/logarithm assertions after fresh main audit.

Default validates guards and prints a summary; --apply writes only the two
ledger records. This helper was not executed by the preparing agent. Root must
first preserve source-scope.md byte-exact as the review_path in mapping-plan.json.
All old mapping evidence refresh, Markdown and source-checker work is separate.
"""
from pathlib import Path
from collections import Counter
import argparse
import copy
import hashlib
import json
import re

ROOT = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
PLAN = Path(__file__).with_name('mapping-plan.json')
PLAN_SHA256 = '51a0ae3ff6076e20403d16ade24d8c386db650922541ddc67099e7cead38a83d'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def require(test, message):
    if not test:
        raise ValueError(message)

def counts(ledger):
    p = [e for e in ledger['environments'] if e['concise_status'] == 'proved-in-concise']
    return {'whole': len(p), **dict(Counter(e['source'] for e in p)),
            'components': sum(c.get('status') == 'proved-in-concise'
                for e in ledger['environments'] for c in e['covered_components'])}

def prepare():
    require(sha(PLAN) == PLAN_SHA256, 'Reviewed mapping plan changed')
    plan = json.loads(PLAN.read_text())
    require(sha(ROOT / plan['source']) == plan['source_sha256'], 'Original CDI manuscript changed')
    require(sha(ROOT / plan['review_path']) == plan['review_sha256'],
            'Root must preserve the byte-exact reviewed source-scope.md before applying')
    for p, h in plan['canonical_source_sha256'].items():
        require(sha(ROOT / p) == h, 'Reviewed canonical source changed: ' + p)
    evidence = plan['canonical_audit_evidence']
    evidence_path = ROOT / evidence['preserved_path']
    require(sha(evidence_path) == evidence['sha256'], 'Root must preserve exact canonical private-audit manifest')
    verified = json.loads(evidence_path.read_text())
    require(verified['status'] == evidence['status'] and
            verified['canonical_source_sha256'] == plan['canonical_source_sha256']['Concise/RadialLogReadouts.lean'] and
            verified['scratch_sources'] == plan['reviewed_scratch_sources'], 'Canonical audit source/scope mismatch')
    require(verified['owned_declarations'] == verified['all_owned_types_bodies_universes_preserved'] == 26 and
            verified['all_owned_axiom_sets_preserved'] and verified['source_named_signatures'] == 22 and
            verified['required_forbidden_routes'] == 7 and set(verified['axiom_union']) <= ALLOWED,
            'Incomplete canonical private preservation/axiom/route audit')
    report_path = ROOT / 'verification/concise-audit.json'
    report_hash = sha(report_path)
    report = json.loads(report_path.read_text())
    require(report['status'] == 'passed' and report['root'] == str(ROOT),
            'Fresh canonical main audit has not passed in this workspace')
    current = {str(p.relative_to(ROOT)): sha(p)
               for p in [ROOT / 'Concise.lean', *sorted((ROOT / 'Concise').rglob('*.lean'))]}
    require(current == report['source_sha256'], 'Main audit lacks the exact complete current source/hash set')
    require(sha(ROOT / 'scripts/check_concise.py') == report['audit_script_sha256'], 'Main audit checker changed')
    for p, h in report['audit_helpers_sha256'].items():
        require(sha(ROOT / p) == h, 'Main audit helper changed: ' + p)
    require(report['copied_drk_snapshot']['unchanged'] and report['original_snapshot']['unchanged'],
            'Frozen Drk/original snapshot not verified unchanged')
    require(set(report['axiom_union']) <= ALLOWED and
            set(report['owned_declaration_audit']['axiom_union']) <= ALLOWED, 'Nonstandard main axioms')
    dependencies = json.loads((ROOT / report['dependency_report']).read_text())
    for p, h in dependencies['reachable_source_sha256'].items():
        require(sha(ROOT / p) == h, 'Stale dependency source: ' + p)
    rows = {r['name']: r for r in dependencies['declarations']}
    signature_text = (ROOT / report['signature_report']).read_text()
    locs = {}
    for item in plan['expected_signature_headers']:
        name, path = item['declaration'], item['path']
        require(name in rows, 'Missing compiled declaration: ' + name)
        row = rows[name]
        require(row['module'].replace('.', '/') + '.lean' == path, 'Wrong compiled owner: ' + name)
        require(row['axioms_audited'] and set(row['axioms']) <= ALLOWED, 'Missing/nonstandard owned audit: ' + name)
        if item['kind'] == 'theorem':
            require(row['kind'] == 'theorem' and name in report['theorems'] and name in report['axiom_reports'],
                    'Missing fresh theorem/axiom query: ' + name)
            require(set(row['axioms']) == set(report['axiom_reports'][name]), 'Axiom evidence differs: ' + name)
            require(re.search(re.escape(name) + r'(?:\.\{[^}]*\})?(?=\s|:|\()', signature_text), 'Missing exact signature query: ' + name)
        s = (ROOT / path).read_text()
        pattern = (r'^(?:@\[[^\]\n]*\][ \t]+)?(?:noncomputable[ \t]+)?'
                   r'(?:theorem|def|abbrev)[ \t]+' + re.escape(name.rsplit('.', 1)[-1]) + r'(?:\s|[:({]|$)')
        matches = list(re.finditer(pattern, s, re.M))
        require(len(matches) == 1, 'Ambiguous source locator: ' + name)
        match = matches[0]
        if item['source_header'] is not None:
            require(s[match.start():s.index(':=', match.start())].strip() == item['source_header'],
                    'Reviewed source signature changed: ' + name)
        locs[name] = {'declaration': name, 'path': path, 'line': s[:match.start()].count('\n') + 1}

    def closure(root):
        pending, seen = [root], set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            require(name in rows, 'Unresolved fresh local dependency: ' + name)
            pending.extend(rows[name]['type_references'])
            pending.extend(rows[name]['body_references'])
        return seen

    # The main exporter expands local bodies. Mathlib leaves remain covered by
    # canonical strict compilation/owned axiom checks and the independent route
    # audit; this check never claims to expand external Mathlib proof bodies.
    for route in plan['required_main_routes']:
        name = route['root']
        require(name in report['geometric_construction_audit']['routes'],
                'Missing fresh main construction route: ' + name)
        reached = closure(name)
        required = {n for n in route['required'] if n.startswith(('Concise.', 'Drk.'))}
        forbidden = {n for n in route['forbidden'] if n.startswith(('Concise.', 'Drk.'))}
        require(required <= reached, 'Missing actual local route dependency: ' + name + ': ' + str(sorted(required - reached)))
        require(not forbidden.intersection(reached), 'Forbidden local proof shortcut: ' + name)
        for fragment in route.get('forbidden_name_fragments', []):
            require(not any(fragment in n for n in reached), 'Forbidden local metric supplier: ' + name + ': ' + fragment)

    path = ROOT / 'provenance/compact-dual-source-ledger.json'
    before = json.loads(path.read_text())
    require(counts(before) == plan['counts_before'], 'Unexpected pre-promotion totals: ' + str(counts(before)))
    require(len(before['environments']) + len(before['unnumbered_assertions']) == 695, 'Source inventory changed')
    for source in before['sources']:
        require(sha(ROOT / source['path']) == source['sha256'], 'Original ledger manuscript changed')
    ledger = copy.deepcopy(before)
    changed = []
    for spec in plan['records']:
        indices = [i for i, e in enumerate(ledger['environments']) if e['id'] == spec['id']]
        require(len(indices) == 1, 'Missing/duplicate target ' + spec['id'])
        i = indices[0]
        entry = ledger['environments'][i]
        require(entry == spec['original'], 'Target no longer equals the reviewed original open row: ' + spec['id'])
        text = '\n'.join((ROOT / entry['path']).read_text().splitlines()[entry['line_start'] - 1:entry['line_end']])
        require(text == entry['statement_tex'] and hashlib.sha256(text.encode()).hexdigest() == entry['statement_sha256'],
                'Exact source span changed: ' + spec['id'])
        cor = copy.deepcopy(spec['correspondence'])
        supporting = cor.pop('supporting_names')
        cor.update(locs[spec['endpoints'][0]])
        cor['declarations'] = [locs[n] for n in spec['endpoints']]
        cor['supporting_declarations'] = [locs[n] for n in supporting]
        cor['source_review'] = plan['review_path']
        cor['source_review_sha256'] = plan['review_sha256']
        cor['verification_status'] = 'full-build-and-axiom-audit-passed'
        cor['verification_report'] = 'verification/concise-audit.json'
        cor['verification_report_status'] = 'Fresh current-source build, signatures, exhaustive owned/public axiom checks and actual-construction routes passed; whole internal certification remains separate.'
        cor['verification_audit_started_utc'] = report['time_utc']
        cor['verification_report_sha256'] = report_hash
        all_names = spec['endpoints'] + supporting + [c['declaration'] for c in spec['components']]
        cor['verification_source_sha256'] = {p: current[p] for p in sorted({locs[n]['path'] for n in all_names})}
        cor['axiom_dependencies'] = {n: report['axiom_reports'][n] for n in spec['endpoints']}
        entry['concise_status'] = 'proved-in-concise'
        entry['correspondence'] = cor
        entry['covered_components'] = []
        for component in spec['components']:
            name = component['declaration']; location = locs[name]
            entry['covered_components'].append({'status': 'proved-in-concise', 'scope': component['scope'],
                **location, 'verification_status': 'full-build-and-axiom-audit-passed',
                'verification_report_sha256': report_hash,
                'verification_source_sha256': current[location['path']],
                'axioms': report['axiom_reports'][name]})
        for key, value in spec['original'].items():
            if key not in {'concise_status', 'covered_components'}:
                require(entry[key] == value, 'Original source field mutated: ' + key)
        changed.append(i)
    require(counts(ledger) == plan['counts_after'], 'Unexpected resulting mapping totals')
    other = copy.deepcopy(ledger)
    for i in changed:
        other['environments'][i] = before['environments'][i]
    require(other == before, 'Mutation outside the two reviewed source records')
    return path, ledger, report_hash

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    path, ledger, report_hash = prepare()
    if args.apply:
        path.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + '\n')
    print(json.dumps({'applied': args.apply, 'mapped_whole_assertions': 2, 'new_components': 4,
        'totals': counts(ledger), 'report_sha256': report_hash,
        'next': 'Root refreshes previous evidence, runs source checker and updates current documentation.'}, indent=2))

if __name__ == '__main__':
    main()
