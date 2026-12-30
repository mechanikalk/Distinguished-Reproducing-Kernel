"""Inventory historical source obligations against the guarded standalone replay.

No compile or build. Only --refresh writes reports, and only after comparison.
A name match, a reviewed row analogue, and a proof of a source claim are distinct.
"""
import argparse
from collections import Counter
import csv
import hashlib
import io
import json

from audit import BASE, HERE, SAVED, SEARCH, ledger, require, sha
from combined import NS, verify_bridge
from history import crosswalk
from logic import check as helper_check

SOURCE = BASE / 'provenance/compact-dual-source-ledger.json'
AUDIT = BASE / 'verification/source-ledger-audit.json'
PROOFS = BASE / 'verification/concise-audit.json'
RECEIPT = SEARCH / 'signed/standalone/fold-receipt.json'
PINS = {
    SOURCE: 'c4ce899469cf4008c9d75850d989ff99eb0f137976a70f7adb74f4827b8baafd',
    AUDIT: '5370cf41db81152040eaf10904bfe05f3ee67ff73e421764afe54fbb799050d5',
    SAVED / 'historical.tsv': '82ad953d8af1ec438ccee10acb6ef70135726da90e9c614d5bf94f5046f8b76f',
    SAVED / 'signature-check.tsv': 'b4148daa9435469edc460f9e76159671061adb6754636fc410c87f5607296e5e',
}
NO_MAP = 'not-assessed'
EMPTY = '-'


def file_hash(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def indexed(rows, key):
    result = {}
    for r in rows:
        name = r[key]
        require(name and name not in result, 'duplicate or absent ID ' + str(name))
        result[name] = r
    return result


def tsv(path):
    with path.open() as f:
        return indexed(csv.DictReader(f, delimiter='\t'), 'name')


def table(header, rows):
    target = io.StringIO(newline='')
    writer = csv.writer(target, delimiter='\t', lineterminator='\n')
    columns = header.split()
    writer.writerow(columns)
    for row in rows:
        require(len(columns) == len(row), 'column count for ' + str(row[0]))
        writer.writerow(row)
    return target.getvalue()


def reachable(db, roots):
    seen = set()
    pending = list(roots)
    while pending:
        n = pending.pop()
        if n not in seen:
            require(n in db, 'unresolved dependency ' + n)
            seen.add(n)
            pending.extend(db[n][3])
    return seen


def replay():
    # main without --run reassembles the source and verifies the saved receipt
    # against its exact inputs and the saved premises table. It never starts Lean.
    receipt_hash = file_hash(RECEIPT)
    result = verify_bridge.main(['--fold'])
    db, types = ledger()
    args = {n: a for n, (a, _) in types.items()}
    total, _, registered, readback, used, proofs, delta, records = result
    for n, kind, deps in delta:
        require(n not in db and len(set(deps)) == len(deps), 'invalid addition ' + n)
        db[n] = ('standalone', kind, '', deps)
    for n, kind, binders in records:
        require(db[n][1] == kind, 'binder kind ' + n)
        if kind == 'theorem':
            require(n not in args, 'duplicate binder record ' + n)
            args[n] = binders
    require(len(db) == total and all(set(d) <= db.keys() for _, _, _, d in db.values()),
            'incomplete replay graph')
    require(len(args) == registered == readback and
            args.keys() == {n for n, v in db.items() if v[1] == 'theorem'},
            'incomplete theorem inventory')
    roots = json.loads(RECEIPT.read_text())['input']['roots']
    require(file_hash(RECEIPT) == receipt_hash, 'receipt changed during inspection')
    active = reachable(db, roots)
    require(len(active) == used and len(active & args.keys()) == proofs and
            all(n in active for n, _, _ in delta), 'incorrect replay closure')
    return db, args, active, receipt_hash


def match(name, db):
    if name not in db:
        return 'absent'
    module, kind, _, _ = db[name]
    return ('fold' if module == 'standalone' else 'archive') + '-' + kind


GRAM = 'Concise.GramTriangle.'
# Existing row correspondences stay in signed/history.tsv. The G09 rows
# are separate comparisons of mathematical content, not historical type casts.
GRAM_CANDIDATES = {
    'signed_three_point_gram_identity': 'hs_tri_identity hs_tri_unique hs_tri_real hs_tri_domain hs_tri_record',
    'normalized_gram_identity': 'hs_tri_identity hs_tri_unique hs_tri_record',
    'normalized_gram_identity_realPart': 'hs_tri_identity hs_tri_unique hs_tri_real hs_tri_record',
}


def add_gram(old, analogues, db, args):
    suppliers = {k for names in GRAM_CANDIDATES.values() for k in names.split()}
    for key in suppliers:
        name = NS + key
        require(name in args and db[name][1] == 'theorem', 'missing G09 theorem ' + name)
    dependencies = reachable(db, [NS + 'hs_tri_record'])
    require({NS + k for k in ('hs_tri_identity', 'hs_tri_det', 'hs_tri_real', 'hp_det',
                              'hs_form', 'hs_omega', 'hs_read', 'pure_record', 'hs_tri_unique',
                              'hs_tri_affine', 'hs_exact_decode')} <= dependencies,
            'incomplete G09 recording dependencies')
    for key, names in GRAM_CANDIDATES.items():
        n = GRAM + key
        require(n in old and n not in analogues, 'unreviewed G09 comparison ' + n)
        analogues[n] = dict(draft_scope='G09 row analogue', draft_names=names)
    props = [b[2] for b in args[NS + 'hs_tri_record'] if b[1]]
    require(props == ['Concise.ContactInput.datum'], 'unexpected G09 record premise')
    n = GRAM + 'gramMatrix_affine'
    require(n in old and n not in analogues, 'unreviewed G09 affine comparison')
    analogues[n] = dict(draft_scope='G09 component', draft_names='hs_tri_affine')


def history(db, args, active):
    old = tsv(SAVED / 'historical.tsv')
    signatures = tsv(SAVED / 'signature-check.tsv')
    require(len(old) == 7343 and len(signatures) == 2435 and
            signatures.keys() == {n for n, r in old.items() if r['open_comparison'] == 'True'},
            'historical coverage')
    signed = SEARCH / 'signed/history.tsv'
    helper = SEARCH / 'logic/helpers.tsv'
    require(crosswalk({n[len(NS):] for n in db if n.startswith(NS)}) == signed.read_text(),
            'stale signed history')
    helper_check.pins()
    require(helper_check.historical() == helper.read_text(), 'stale equality index')
    analogues, helpers = tsv(signed), tsv(helper)
    require(analogues.keys() <= old.keys() and helpers.keys() <= signatures.keys(),
            'unlinked historical entry')
    add_gram(old, analogues, db, args)
    names = []
    for n, r in old.items():
        status = match(n, db)
        require((status == 'archive-theorem') == (r['name_in_current_theorems'] == 'True'),
                'archive theorem identity ' + n)
        a, h = analogues.get(n, {}), helpers.get(n, {})
        names.append((n, r['prior_class'], r['open_comparison'], r['historical_proof_axioms'],
                      r['type_finding'], r['checked_type_axioms'], signatures.get(n, {}).get('class', EMPTY),
                      h.get('test', EMPTY), h.get('group', EMPTY), h.get('biconditional_in_index', EMPTY),
                      status, int(n in active), len(args[n]) if n in args else EMPTY,
                      sum(b[1] for b in args[n]) if n in args else EMPTY,
                      a.get('draft_scope', EMPTY), a.get('draft_names') or EMPTY))
    # A declaration can be replayed but not be used in the proof of the geometry record.
    # Trace both statement and proof dependencies, including definition bodies.
    records = ['hs_admitted_record', 'hs_admitted_model', 'hs_exact_common_model', 'hs_tri_record']
    closures = [reachable(db, [NS + root]) for root in records]
    suppliers = []
    for short in sorted({k for row in analogues.values() for k in row['draft_names'].split()}):
        n = NS + short
        require(n in active, 'row supplier outside selected replay ' + n)
        inputs = ','.join(b[0] for b in args.get(n, []) if b[1])
        suppliers.append((short, n, db[n][1], inputs or EMPTY,
                          *(int(n in nodes) for nodes in closures)))
    reports = {
        'history-coverage.tsv': table(
            'name prior_class open_comparison historical_proof_axioms type_finding checked_type_axioms '
            'signature_class equality_test equality_group indexed_iff replay_name selected_closure '
            'outer_binders prop_binders signed_scope signed_suppliers', names),
        'source-suppliers.tsv': table('key qualified_name kind proposition_inputs ' + ' '.join(records),
                                      suppliers),
    }
    return old, analogues, reports


def walk(node, path=()):
    """All structured declaration locations, even those nested under corrections."""
    if isinstance(node, list):
        for i, child in enumerate(node):
            yield from walk(child, path + (str(i),))
    if isinstance(node, dict):
        if 'declaration' in node:
            yield path, node
        for key, child in node.items():
            yield from walk(child, path + (key,))


def role(path):
    if path[:2] == ('correspondence', 'declarations'):
        return 'whole'
    if len(path) == 2 and path[0] == 'covered_components':
        return 'component'
    if path[:2] == ('corrected_source_evidence', 'declarations'):
        return 'correction'
    return 'reference'


def span(lines, path, start, end):
    require(path in lines and 1 <= start <= end <= len(lines[path]), 'invalid range ' + path)
    return '\n'.join(lines[path][start - 1:end])


def text_check(row, lines):
    key, digest = ('statement_tex', 'statement_sha256') if 'statement_tex' in row else (
        'source_tex', 'source_sha256')
    exact = span(lines, row['path'], row['line_start'], row['line_end'])
    require(exact == row[key] and sha(exact.encode()) == row[digest], 'source mismatch ' + row['id'])


def check_repetition(ref, records):
    require(ref.get('proof_status_transfer') is False, 'repetition cannot transfer proof')
    target = records[ref['id']]
    key = 'statement_sha256' if 'statement_sha256' in ref else 'source_sha256'
    require(all(target[k] == ref[k] for k in ('path', 'line_start', 'line_end', key)),
            'stale repetition ' + ref['id'])


def validate_prior(row, report_hash, check_file):
    """Verify the scope of prior credits. Never transfer that credit to a row analogue."""
    full = row.get('correspondence')
    require(bool(full) == (row.get('concise_status') == 'proved-in-concise'),
            'unexpected prior status ' + row['id'])
    if full:
        require(full['coverage'] == 'full-named-assertion' and full['declarations']
                and not full['unmatched_source_clauses'], 'partial whole ' + row['id'])
    correction = row.get('corrected_source_evidence')
    if correction:
        require(correction['source_status_transfer'] is False, 'correction cannot transfer proof')
    for data in [v for v in (full, correction) if v] + row.get('covered_components', []):
        require(data['verification_report_sha256'] == report_hash and
                data['verification_status'] == 'full-build-and-axiom-audit-passed',
                'prior report mismatch ' + row['id'])
        evidence = data['verification_source_sha256']
        files = evidence if isinstance(evidence, dict) else {data['path']: evidence}
        for path, digest in files.items():
            check_file(path, digest)


def prior_axioms(item, path, loc):
    if role(path) == 'component':
        return loc['axioms']
    if role(path) in ('whole', 'correction'):
        return item[path[0]]['axiom_dependencies'][loc['declaration']]
    return None


def clause_key(row):
    if 'source_spans' in row:
        return 'issue'
    if 'claim' in row:
        return 'dashboard'
    if 'statement_tex' in row:
        return 'definition' if row['kind'] == 'definition' else 'assertion'
    return 'unnumbered'


def source_items(ledger):
    groups = {'environments': ledger['environments'],
              'unnumbered_assertions': ledger['unnumbered_assertions'],
              'dashboard_claims': ledger['dashboard_claims'],
              'unnumbered_inventory_scope/CDI/source_issues':
                  ledger['unnumbered_inventory_scope']['CDI']['source_issues']}
    return [(r, f'{key}/{i}') for key, rows in groups.items() for i, r in enumerate(rows)]


def root_candidates(check, analogues):
    """Classify references to primary declarations only, never claim equivalent proofs."""
    roots = {item['declaration'] for item in check.get('declarations', [])}
    if not roots:
        return 'no-prior-whole'
    matches = {n for n in roots if analogues.get(n, {}).get('draft_names')}
    if not matches:
        return 'none'
    if matches != roots:
        return 'some'
    return 'all-including-partial' if any(
        analogues[n]['draft_scope'] in ('partial', 'G09 component') for n in roots
    ) else 'all'


def source_reports(data, old, analogues, db, proof_hash):
    lines, original_hash = {}, {}
    for src in data['sources']:
        path = src['path']
        require(file_hash(BASE / path) == src['sha256'], 'changed source ' + path)
        lines[path] = (BASE / path).read_text().splitlines()
        require(len(lines[path]) == src['line_count'], 'changed length ' + path)
    ids = {src['path']: src['id'] for src in data['sources']}
    locations = {}

    def check_file(path, digest):
        if path not in original_hash:
            original_hash[path] = file_hash(BASE / path)
        require(original_hash[path] == digest, 'stale earlier Lean source ' + path)

    records = source_items(data)
    sources = indexed((r for r, _ in records), 'id')
    counts = Counter(clause_key(r) for r, _ in records)
    require(counts == dict(assertion=198, definition=107, unnumbered=390, dashboard=33, issue=7),
            'incomplete manuscript inventory')
    summary, links, conditions = [], [], []
    roles = Counter()
    named_ids = set()
    per_source = Counter()
    associations = Counter()
    for seq, (r, pointer) in enumerate(records, 1):
        key, kind = r['id'], clause_key(r)
        check = r.get('correspondence', {})
        validate_prior(r, proof_hash, check_file)
        if kind == 'dashboard':
            src = 'UHC'
            line = span(lines, r['path'], r['line'], r['line'])
            require(key in line and r['claim'] in line, 'dashboard mismatch ' + key)
            spans = str(r['line'])
        elif kind == 'issue':
            src = 'CDI'
            for a, b in r['source_spans']:
                span(lines, data['unnumbered_inventory_scope']['CDI']['source_path'], a, b)
            spans = ','.join(f'{a}-{b}' for a, b in r['source_spans'])
        else:
            src = r['source']
            require(src == ids[r['path']], 'wrong source ' + key)
            text_check(r, lines)
            spans = f"{r['line_start']}-{r['line_end']}"
        per_source[src + '/' + kind] += 1
        for ref in r.get('repetition_references', []):
            check_repetition(ref, sources)
        for issue in r.get('source_issues', []):
            require(clause_key(sources[issue]) == 'issue', 'bad issue reference ' + key)
        before = len(conditions)
        for j, item in enumerate(r.get('assumptions', [])):
            path, a, b = item['source_path'], item['line_start'], item['line_end']
            span(lines, path, a, b)
            conditions.append((seq, f'assumptions/{j}', item['origin'], f'{ids[path]}:{a}-{b}', item['text']))
        for k in ('retained_assumptions', 'retained_external_inputs', 'source_definition_dependencies'):
            for j, item in enumerate(check.get(k, [])):
                address = EMPTY
                if k == 'source_definition_dependencies':
                    path, (a, b) = item['path'], item['lines']
                    span(lines, path, a, b)
                    address, item = f'{ids[path]}:{a}-{b}', item.get('role') or item['id']
                conditions.append((seq, f'correspondence/{k}/{j}', k, address, item))

        found, aliases, previous = set(), set(), set()
        num = Counter()
        for path, loc in walk(r):
            name, file, line = loc['declaration'], loc['path'], loc['line']
            if file not in locations:
                locations[file] = (BASE / file).read_text().splitlines()
            require(name.split('.')[-1] in span(locations, file, line, line),
                    'stale declaration location ' + name)
            category = role(path)
            roles[category] += 1
            num[category] += 1
            axioms = prior_axioms(r, path, loc)
            previous.add(name)
            if name in db:
                found.add(name)
            if name in analogues and analogues[name]['draft_names']:
                aliases.add(name)
            if category == 'whole':
                named_ids.add(key)
            # The relative field pointer distinguishes proofs from references,
            # repeated pointers, supporting declarations and separate corrections.
            links.append((seq, '/'.join(path), category, name, file, line,
                          EMPTY if axioms is None else (','.join(axioms) or 'none'),
                          old.get(name, {}).get('prior_class', EMPTY), match(name, db),
                          analogues.get(name, {}).get('draft_scope', EMPTY)))
        candidate = root_candidates(check, analogues)
        if kind == 'assertion':
            associations[candidate] += 1
        summary.append((seq, key, src, spans, kind, r.get('kind', EMPTY), r.get('title', EMPTY),
                        r.get('source_status', r.get('classification')), r.get('concise_status', EMPTY),
                        check.get('internal_solution_membership', {}).get('status', EMPTY),
                        len(conditions) - before, num['whole'], num['component'], num['correction'],
                        num['reference'], len(previous), len(found), len(aliases),
                        ','.join(r.get('source_issues', [])) or EMPTY, candidate, NO_MAP, pointer))
    require(len(links) == sum(1 for _ in walk(data)) == 931, 'unindexed declaration locations')
    require(len(named_ids) == 35 and roles == dict(whole=67, component=136, correction=37, reference=691),
            'wrong scope of prior evidence')
    assumptions = Counter(row[2] for row in conditions)
    require(assumptions == dict(inherited=592, explicit=44, retained_assumptions=129,
                                retained_external_inputs=30, source_definition_dependencies=102),
            'condition inventory changed')
    declarations = {link[3] for link in links}
    stats = dict(items_by_source=per_source, prior_whole_assertions=len(named_ids),
                 assertion_root_candidates=associations,
                 condition_occurrences=assumptions, declaration_locations=roles,
                 distinct_referenced_names=len(declarations),
                 historical_references=len(declarations & old.keys()),
                 current_name_hits=len(declarations & db.keys()),
                 whole_name_hits=len({link[3] for link in links if link[2] == 'whole'} & db.keys()),
                 row_candidates=len({n for n in declarations if analogues.get(n, {}).get('draft_names')}),
                 current_source_coverage='No automatic status transfer or equivalence test')
    reports = {
        'source-items.tsv': table(
            'key id source lines category kind title prior_source_status prior_concise_status '
            'prior_internal_membership condition_rows whole_refs component_refs correction_refs '
            'other_refs distinct_names same_names names_with_row_candidates issues '
            'primary_names_with_candidates new_exact_source_status ledger_pointer', summary),
        'source-links.tsv': table(
            'key field role declaration path line prior_axioms prior_class replay_name signed_scope', links),
        'source-conditions.tsv': table('key field origin source text', conditions),
    }
    return reports, stats


def reports():
    for path, expected in PINS.items():
        require(file_hash(path) == expected, 'review changed input ' + str(path))
    audit = json.loads(AUDIT.read_text())
    require(audit['status'] == 'passed' and audit['ledger_sha256'] == PINS[SOURCE]
            and audit['concise_audit_sha256'] == file_hash(PROOFS), 'changed old proof audit')
    db, args, active, receipt_hash = replay()
    old, aliases, outputs = history(db, args, active)
    results, summary = source_reports(json.loads(SOURCE.read_text()), old, aliases, db,
                                      audit['concise_audit_sha256'])
    outputs.update(results)
    summary['inputs_sha256'] = {str(path.relative_to(BASE)): value for path, value in PINS.items()}
    summary['inputs_sha256'][str(PROOFS.relative_to(BASE))] = audit['concise_audit_sha256']
    summary['fold_receipt_sha256'] = receipt_hash
    summary['replay'] = dict(declarations=len(db), theorems=len(args),
                             selected_declarations=len(active), selected_theorems=len(active & args.keys()))
    summary['historical'] = dict(total=len(old), prior_class=Counter(row['prior_class'] for row in old.values()),
                                 previously_open=sum(row['open_comparison'] == 'True' for row in old.values()),
                                 previously_open_name_hits=sum(n in db and row['open_comparison'] == 'True'
                                                               for n, row in old.items()),
                                 matches=Counter(match(n, db) for n in old),
                                 signed=Counter(r['draft_scope'] for r in aliases.values()))
    outputs['source-coverage.json'] = json.dumps(summary, indent=2, sort_keys=True) + '\n'
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refresh', action='store_true', help='write the inventory in paths/')
    refresh = parser.parse_args().refresh
    artifacts = reports()
    for name, data in artifacts.items():
        path = HERE / name
        if refresh:
            path.write_text(data)
        require(path.read_text() == data, 'missing or stale ' + name)
        print(name, len(data.splitlines()) - 1 if name.endswith('.tsv') else 'summary', 'checked')


if __name__ == '__main__':
    main()
