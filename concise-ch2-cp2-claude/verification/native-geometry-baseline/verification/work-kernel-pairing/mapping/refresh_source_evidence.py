#!/usr/bin/env python3
"""Refresh existing verified source evidence only; never promote or remap.

Prepared119 successor. After a fresh complete main audit and explicitly
reviewed workflow helpers, root may run without --apply to inspect
counts, then with --apply. Only locators and current verification metadata
change. Semantic prose, declaration identities, source spans, statuses and
internal certification records remain exactly as recorded.
"""
from collections import Counter
from pathlib import Path
import argparse
import copy
import hashlib
import json
import re
from common import context, review_guard, B, sha as checkpoint_sha

ROOT = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
REPORT = 'verification/concise-audit.json'
LEDGER = 'provenance/compact-dual-source-ledger.json'
VERIFIED = 'full-build-and-axiom-audit-passed'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text())


def evidence_counts(ledger):
    envs = ledger['environments']
    components = [c for e in envs for c in e['covered_components']]
    corrections = [i['corrected_source_evidence']
                   for i in ledger['unnumbered_inventory_scope']['CDI']['source_issues']
                   if 'corrected_source_evidence' in i]
    return {
        'source_records': len(envs) + len(ledger['unnumbered_assertions']),
        'whole_proved': sum(e['concise_status'] == 'proved-in-concise' for e in envs),
        'component_records': len(components),
        'components_proved': sum(c.get('status') == 'proved-in-concise' for c in components),
        'corrected_evidence_records': len(corrections),
        'corrected_evidence_verified': sum(c.get('verification_status') == VERIFIED for c in corrections),
        'environment_statuses': dict(sorted(Counter(e['concise_status'] for e in envs).items())),
        'component_statuses': dict(sorted(Counter(c.get('status', '<absent>') for c in components).items())),
        'source_issue_count': len(ledger['unnumbered_inventory_scope']['CDI']['source_issues']),
    }


def dictionaries(value, pointer=()):
    if isinstance(value, dict):
        yield pointer, value
        for k, child in value.items():
            yield from dictionaries(child, pointer + (k,))
    elif isinstance(value, list):
        for i, child in enumerate(value):
            yield from dictionaries(child, pointer + (i,))


def at(document, pointer):
    for key in pointer:
        document = document[key]
    return document


def prepare(before_path=None):
    checked = context()
    report_path, ledger_path = ROOT / REPORT, ROOT / LEDGER
    before_path = ledger_path if before_path is None else Path(before_path)
    require(before_path in {ledger_path, B / LEDGER}, "Unreviewed ledger input")
    report, before = read(report_path), read(before_path)
    report_hash, ledger_hash = sha(report_path), sha(before_path)
    require(before == read(B / LEDGER), "Ledger must be the frozen112 semantic/evidence predecessor before refresh")
    require(report['status'] == 'passed' and report['root'] == str(ROOT), 'Fresh main audit required')
    current = {str(p.relative_to(ROOT)): sha(p)
               for p in [ROOT / 'Concise.lean', *sorted((ROOT / 'Concise').rglob('*.lean'))]}
    require(current == report['source_sha256'], 'Main report must cover the exact current source set')
    require(sha(ROOT / 'scripts/check_concise.py') == report['audit_script_sha256'], 'Stale audit script')
    for path, digest in report['audit_helpers_sha256'].items():
        require(sha(ROOT / path) == digest, 'Stale audit helper: ' + path)
    require(len(current) == 119 and current == checked['current'], 'Wrong reviewed119 source cohort')
    # common.context independently rehashes all1830 recorded originals and461
    # copied Drk files, preserving raw metadata drift. Its historical adjustment
    # is bound to frozen111; current119 is bound through the reviewed application.
    require(set(report['axiom_union']) <= ALLOWED_AXIOMS and
            set(report['owned_declaration_audit']['axiom_union']) <= ALLOWED_AXIOMS,
            'Unreviewed main axiom dependency')
    dependencies = read(ROOT / report['dependency_report'])
    source_hashes = dict(dependencies['reachable_source_sha256'])
    for path, digest in source_hashes.items():
        require(sha(ROOT / path) == digest, 'Stale dependency source: ' + path)
    source_hashes.update(current)
    rows = {r['name']: r for r in dependencies['declarations']}
    signatures = (ROOT / report['signature_report']).read_text()
    for source in before['sources']:
        p = ROOT / source['path']
        require(sha(p) == source['sha256'], 'Original manuscript changed: ' + source['path'])
        require(len(p.read_text().splitlines()) == source['line_count'], 'Manuscript line count changed')
    all_records = before['environments'] + before['unnumbered_assertions']
    require(len({r['id'] for r in all_records}) == len(all_records), 'Duplicate source record identity')
    for item in all_records:
        lines = (ROOT / item['path']).read_text().splitlines()
        require(1 <= item['line_start'] <= item['line_end'] <= len(lines), 'Invalid original source span')
        exact = '\n'.join(lines[item['line_start'] - 1:item['line_end']])
        text_key = 'statement_tex' if 'statement_tex' in item else 'source_tex'
        hash_key = 'statement_sha256' if text_key == 'statement_tex' else 'source_sha256'
        require(exact == item[text_key] and hashlib.sha256(exact.encode()).hexdigest() == item[hash_key],
                'Original source span changed: ' + item['id'])

    ledger = copy.deepcopy(before)
    updates = []
    seen_locations = set()

    def update(pointer, key, value):
        obj = at(ledger, pointer)
        require(key in obj, 'Refusing to create an unrecorded evidence field: ' + str(pointer + (key,)))
        if obj[key] == value:
            return
        updates.append({'pointer': pointer + (key,), 'before': copy.deepcopy(obj[key]), 'after': copy.deepcopy(value)})
        obj[key] = copy.deepcopy(value)

    def compiled(name, theorem=False):
        require(name in rows, 'Missing compiled declaration: ' + name)
        row = rows[name]
        require(row['axioms_audited'] and set(row['axioms']) <= ALLOWED_AXIOMS,
                'Missing/nonstandard owned axiom audit: ' + name)
        if theorem:
            require(row['kind'] == 'theorem' and name in report['theorems'] and name in report['axiom_reports'],
                    'Missing fresh public theorem audit: ' + name)
            require(set(row['axioms']) == set(report['axiom_reports'][name]), 'Axiom reports disagree: ' + name)
            require(re.search(re.escape(name) + r'(?:\.\{[^}]*\})?(?=\s|:|\()', signatures),
                    'Missing exact theorem signature query: ' + name)
        return row

    def locate(pointer, loc):
        name = loc['declaration']
        require(isinstance(name, str), 'Nonliteral declaration identity')
        if not name.startswith('Concise.'):
            return
        row = compiled(name)
        path = row['module'].replace('.', '/') + '.lean'
        require(path in current, 'Compiled locator is not a current canonical source: ' + name)
        short = re.escape(name.rsplit('.', 1)[-1])
        pattern = r'\b(?:theorem|def|abbrev|structure|inductive)\s+' + short + r'(?:\s|[:({]|$)'
        matches = [i for i, line in enumerate((ROOT / path).read_text().splitlines(), 1)
                   if re.search(pattern, line)]
        require(len(matches) == 1, 'Missing/ambiguous declaration locator: ' + name)
        require('line' in loc and 'path' in loc, 'Incomplete existing locator: ' + name)
        update(pointer, 'path', path)
        update(pointer, 'line', matches[0])
        seen_locations.add(pointer)

    def refresh_locations(pointer):
        for subptr, obj in list(dictionaries(at(ledger, pointer), pointer)):
            if 'declaration' in obj and 'path' in obj:
                locate(subptr, obj)

    def refresh_metadata(pointer, mapped_declarations, source_locations_pointer):
        """Update existing fields only; do not touch verification/status prose."""
        obj = at(ledger, pointer)
        require(obj.get('verification_status') == VERIFIED, 'Evidence is not already fully verified')
        for name in mapped_declarations:
            compiled(name, theorem=True)
        for subptr, sub in list(dictionaries(obj, pointer)):
            # This includes nested internal finite-component CURRENT main links.
            # Historical independent reports and source-review hashes are never rewritten.
            if 'verification_report' in sub:
                require(sub['verification_report'] == REPORT,
                        'Separate historical report requires explicit handling: ' + str(subptr))
            if 'verification_report_sha256' in sub:
                if 'verification_report' not in sub:
                    require(subptr == pointer, 'Ambiguous nested report hash: ' + str(subptr))
                update(subptr, 'verification_report_sha256', report_hash)
            if 'verification_audit_started_utc' in sub:
                update(subptr, 'verification_audit_started_utc', report['time_utc'])
            if 'axiom_dependencies' in sub:
                deps = sub['axiom_dependencies']
                require(isinstance(deps, dict), 'Invalid existing axiom dependency map')
                for name in deps:
                    compiled(name, theorem=True)
                update(subptr, 'axiom_dependencies', {n: report['axiom_reports'][n] for n in deps})
            if 'axioms' in sub:
                require('declaration' in sub, 'Unattributed axiom list requires explicit handling')
                compiled(sub['declaration'], theorem=True)
                update(subptr, 'axioms', report['axiom_reports'][sub['declaration']])
        require('verification_report_sha256' in obj and 'verification_source_sha256' in obj,
                'Existing verified evidence is incomplete')
        hashes = obj['verification_source_sha256']
        if isinstance(hashes, dict):
            # Keep every previously recorded source dependency, and include any
            # compiled-owner path relocation observed in the existing locators.
            paths = set(hashes)
            for _, loc in dictionaries(at(ledger, source_locations_pointer)):
                if isinstance(loc.get('declaration'), str) and loc['declaration'].startswith('Concise.') and 'path' in loc:
                    paths.add(loc['path'])
            require(paths <= source_hashes.keys(), 'Evidence source absent from fresh dependency inventory')
            update(pointer, 'verification_source_sha256', {p: source_hashes[p] for p in sorted(paths)})
        else:
            require(isinstance(hashes, str) and 'declaration' in obj and 'path' in obj,
                    'Unexpected scalar source-hash schema')
            require(obj['path'] in current, 'Component source is not currently compiled')
            update(pointer, 'verification_source_sha256', current[obj['path']])
        if 'axiom_dependencies' in obj:
            require(set(mapped_declarations) <= obj['axiom_dependencies'].keys(),
                    'Existing axiom map omits a mapped theorem; refusing semantic repair')

    for i, entry in enumerate(ledger['environments']):
        ep = ('environments', i)
        if entry['concise_status'] == 'proved-in-concise':
            cor = entry['correspondence']
            require(cor['coverage'] == 'full-named-assertion' and cor['unmatched_source_clauses'] == [],
                    'Already-proved whole assertion has incomplete correspondence')
            require(cor['declarations'], 'No existing whole-assertion endpoint')
            refresh_locations(ep)
            refresh_metadata(ep + ('correspondence',), [x['declaration'] for x in cor['declarations']], ep)
        for j, component in enumerate(entry['covered_components']):
            if component.get('status') != 'proved-in-concise':
                continue
            cp = ep + ('covered_components', j)
            refresh_locations(cp)
            refresh_metadata(cp, [component['declaration']], cp)

    issues_pointer = ('unnumbered_inventory_scope', 'CDI', 'source_issues')
    for i, issue in enumerate(at(ledger, issues_pointer)):
        if 'corrected_source_evidence' not in issue:
            continue
        cp = issues_pointer + (i, 'corrected_source_evidence')
        evidence = at(ledger, cp)
        require(evidence['source_status_transfer'] is False,
                'Correction evidence must never promote the printed original')
        require(evidence.get('verification_status') == VERIFIED,
                'Explicit correction integration is required before generic evidence refresh')
        require(evidence['declarations'], 'No existing correction theorem')
        refresh_locations(cp)
        refresh_metadata(cp, [x['declaration'] for x in evidence['declarations']], cp)

    before_counts, after_counts = evidence_counts(before), evidence_counts(ledger)
    require(before_counts == after_counts, 'Counts or statuses changed during metadata refresh')
    require((after_counts['source_records'], after_counts['whole_proved'],
             after_counts['components_proved'], after_counts['corrected_evidence_verified']) ==
            (695, 35, 136, 3), 'Frozen source coverage inventory differs')
    # Replay every permitted update backward: this exact structural equality is
    # the gate against accidental changes to semantic prose, lists or statuses.
    restored = copy.deepcopy(ledger)
    for change in reversed(updates):
        pointer = change['pointer']
        at(restored, pointer[:-1])[pointer[-1]] = copy.deepcopy(change['before'])
    require(restored == before, 'Mutation outside recorded locator/report fields')
    permitted = {'path', 'line', 'verification_report_sha256', 'verification_audit_started_utc',
                 'verification_source_sha256', 'axiom_dependencies', 'axioms'}
    require(all(x['pointer'][-1] in permitted for x in updates), 'Unexpected metadata field mutation')
    # Guards checked again before returning/writing, avoiding silent concurrent updates.
    require(sha(report_path) == report_hash and sha(before_path) == ledger_hash,
            'Report or ledger changed during preparation')
    return ledger_path, ledger, {
        'report_sha256': report_hash, 'input_ledger_sha256': ledger_hash,
        'counts_before': before_counts, 'counts_after': after_counts,
        'counts_and_statuses_unchanged': True, 'semantic_structure_preserved': True,
        'metadata_changes': len(updates),
        'changes_by_field': dict(sorted(Counter(x['pointer'][-1] for x in updates).items())),
        'unique_compiled_locators_checked': len(seen_locations),
    }, updates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    parser.add_argument('--review-sha256', required=True)
    parser.add_argument('--show-changes', action='store_true')
    args = parser.parse_args()
    review_guard(args.review_sha256)
    path, ledger, summary, updates = prepare()
    if args.apply:
        require(sha(path) == summary['input_ledger_sha256'], 'Ledger changed before apply')
        path.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + '\n')
    summary['applied'] = args.apply
    if args.show_changes:
        summary['changes'] = updates
    print(json.dumps(summary, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
