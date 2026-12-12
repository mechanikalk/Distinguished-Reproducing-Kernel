"""Qualify one historical RadialMoment note after the radial-log promotion.

Prepared only; not executed by its author. Requires a fresh passed main audit
and both exact radial-log rows already proved. Run before evidence refresh and
source-ledger audit. --apply changes only the one literal temporal note.
"""
import argparse
from copy import deepcopy
from checkpoint_common import R, V, PINS, sha, read, dump, need

OLD = 'Earlier CDI1280–1299 radial-geodesic-readouts, including logarithmic kernel/Phi clauses, stays open. The Hamiltonian whole assertion and its separate scalar correction are unchanged.'
NEW = "At the RadialMoment mapping checkpoint, CDI1280–1299 radial-geodesic-readouts, including logarithmic kernel/Phi clauses, remained open. Those logarithmic clauses remain outside RadialMoment's mapping and are now proved by Concise.RadialLogReadouts. The Hamiltonian whole assertion and its separate scalar correction are unchanged."
TARGET = 'CDI:signed-moment-map-packets:corollary:radial-moment-forms'
LOG_ROWS = ('CDI:normalized-kernel-contrasts:corollary:radial-contrast-pair',
            'CDI:normalized-kernel-contrasts:proposition:radial-geodesic-readouts')


def counts(ledger):
    return (sum(e['concise_status'] == 'proved-in-concise' for e in ledger['environments']),
            sum(c.get('status') == 'proved-in-concise' for e in ledger['environments'] for c in e['covered_components']),
            sum('corrected_source_evidence' in issue for issue in ledger['unnumbered_inventory_scope']['CDI']['source_issues']))


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--apply', action='store_true'); args = ap.parse_args()
    need(PINS['ready'], 'Final checkpoint inputs are not frozen')
    rp = V/'concise-audit.json'; report = read(rp); rh = sha(rp)
    need(report['status'] == 'passed' and report['root'] == str(R) and rh != PINS['baseline_main_report_sha256'], 'Fresh main report required')
    current = {str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean', *sorted((R/'Concise').rglob('*.lean'))]}
    need(len(current) == 99 and current == report['source_sha256'] == PINS['source_pins'], 'Current main sources differ from reviewed checkpoint')
    need(sha(R/'scripts/check_concise.py') == report['audit_script_sha256'] == PINS['checker_sha256'], 'Main checker changed')
    need(all(sha(R/p) == h for p,h in report['audit_helpers_sha256'].items()), 'Main audit helper changed')
    need(report['original_snapshot']['unchanged'] and report['copied_drk_snapshot']['unchanged'], 'Source snapshot gate failed')
    p = R/'provenance/compact-dual-source-ledger.json'; before = read(p)
    need(counts(before) == (32,131,2) and len(before['environments']) + len(before['unnumbered_assertions']) == 695, 'Expected post-promotion ledger counts required')
    need(all(sha(R/x['path']) == x['sha256'] for x in before['sources']), 'Original manuscript changed')
    for sid in LOG_ROWS:
        rows = [e for e in before['environments'] if e['id'] == sid]; need(len(rows) == 1, 'Missing/duplicate radial log row')
        e = rows[0]
        need(e['concise_status'] == 'proved-in-concise' and len(e['covered_components']) == 2, 'Radial-log row not fully mapped')
        need(e['correspondence']['verification_report_sha256'] == rh and e['correspondence']['internal_solution_membership']['status'] == 'not-certified', 'Radial-log mapping stale or internally overstated')
    ledger = deepcopy(before); indices = [i for i,e in enumerate(ledger['environments']) if e['id'] == TARGET]
    need(len(indices) == 1, 'Missing/duplicate RadialMoment target'); i=indices[0]; e=ledger['environments'][i]
    need(e['concise_status'] == 'proved-in-concise' and len(e['covered_components']) == 3 and e['correspondence']['declaration'] == 'Concise.RadialMoment.radial_moment_forms', 'Unexpected RadialMoment scope')
    notes=e['correspondence']['scope_notes']; need(notes.count(OLD) == 1 and NEW not in notes, 'Expected literal old temporal note missing')
    j=notes.index(OLD); notes[j]=NEW
    need(counts(ledger) == (32,131,2), 'Note edit changed counts')
    restored=deepcopy(ledger); restored['environments'][i]['correspondence']['scope_notes'][j]=OLD
    need(restored == before, 'Mutation outside the one temporal qualification')
    if args.apply: p.write_text(__import__('json').dumps(ledger,indent=2,ensure_ascii=False)+'\n')
    print(dump({'applied':args.apply,'id':TARGET,'scope_note_index':j,'before':OLD,'after':NEW,'counts':counts(ledger),'main_report_sha256':rh}))


if __name__ == '__main__': main()
