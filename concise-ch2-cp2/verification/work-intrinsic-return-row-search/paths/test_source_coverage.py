"""Offline regression tests for source-to-replay attribution. No compiler."""
import csv
import io
import json
import unittest
from copy import deepcopy

import source_coverage as audit


def rows(reports, name):
    return list(csv.DictReader(io.StringIO(reports[name]), delimiter='\t'))


class SourceChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(audit.SOURCE.read_text())
        cls.old = audit.tsv(audit.SAVED / 'historical.tsv')
        cls.proof = json.loads(audit.AUDIT.read_text())['concise_audit_sha256']
        cls.gram = next(r for r in cls.data['environments']
                        if r['id'].endswith(':signed-three-point-gram-identity'))
        cls.issues = cls.data['unnumbered_inventory_scope']['CDI']['source_issues']

    def test_ledger_integrity(self):
        for path, digest in audit.PINS.items():
            self.assertEqual(audit.file_hash(path), digest, path)
        self.assertEqual(len(self.old), 7343)
        self.assertEqual({name for name, item in self.old.items() if item['open_comparison'] == 'True'},
                         set(audit.tsv(audit.SAVED / 'signature-check.tsv')))

    def test_scope_and_no_automatic_promotion(self):
        # Even a matching theorem name plus a row supplier does not establish
        # equality to the old type or fulfillment of the manuscript claim.
        name = audit.GRAM + 'normalized_gram_identity'
        analogues = {name: dict(draft_scope='test candidate', draft_names='test')}
        model = {name: ('standalone', 'theorem', '', [])}
        reports, stats = audit.source_reports(self.data, self.old, analogues, model, self.proof)
        items = rows(reports, 'source-items.tsv')
        links = rows(reports, 'source-links.tsv')
        conditions = rows(reports, 'source-conditions.tsv')
        self.assertEqual(len(items), 735)
        self.assertEqual(len(set(r['id'] for r in items)), len(items))
        self.assertEqual(len(links), 931)
        self.assertEqual(len(conditions), 897)
        self.assertEqual(stats['distinct_referenced_names'], 600)
        self.assertEqual(stats['prior_whole_assertions'], 35)
        self.assertEqual(stats['whole_name_hits'], 1)
        self.assertEqual(stats['row_candidates'], 1)
        self.assertEqual({r['new_exact_source_status'] for r in items}, {'not-assessed'})
        current = next(r for r in items if r['id'] == self.gram['id'])
        self.assertEqual(current['prior_internal_membership'], 'not-certified')
        self.assertEqual(current['same_names'], '1')
        self.assertEqual(current['whole_refs'], '3')
        self.assertEqual(current['component_refs'], '2')
        self.assertEqual({r['role'] for r in links if r['declaration'] == name},
                         {'whole', 'component'})
        self.assertTrue(all(r['prior_class'] == 'open_types' and r['replay_name'] == 'fold-theorem'
                            for r in links if r['declaration'] == name))
        keys = {r['key'] for r in items}
        self.assertTrue(all(r['key'] in keys for r in links + conditions))
        self.assertEqual({r['prior_concise_status'] for r in items if r['category'] == 'issue'}, {'-'})

    def test_primary_references_exclude_support(self):
        check = self.gram['correspondence']
        labels = {r['declaration']: dict(draft_scope='test', draft_names='x')
                  for r in check['supporting_declarations']}
        self.assertEqual(audit.root_candidates(check, labels), 'none')
        for i, item in enumerate(check['declarations']):
            labels[item['declaration']] = dict(draft_scope='partial', draft_names='x')
            self.assertEqual(audit.root_candidates(check, labels),
                             'some' if i < 2 else 'all-including-partial')
        self.assertEqual(audit.root_candidates({}, labels), 'no-prior-whole')

    def test_duplicate_source(self):
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            audit.indexed([self.gram, self.gram], 'id')

    def test_source_text(self):
        item = dict(self.gram)
        lines = {item['path']: (audit.BASE / item['path']).read_text().splitlines()}
        audit.text_check(item, lines)
        item['line_start'] += 1
        with self.assertRaisesRegex(ValueError, 'source mismatch'):
            audit.text_check(item, lines)

    def test_repetition_cannot_promote(self):
        ref = next(a for r in self.data['unnumbered_assertions'] for a in r.get('repetition_references', []))
        with self.assertRaisesRegex(ValueError, 'repetition cannot transfer'):
            audit.check_repetition(dict(ref, proof_status_transfer=True), {})

    def test_correction_cannot_promote(self):
        item = deepcopy(next(r for r in self.issues if 'corrected_source_evidence' in r))
        item['corrected_source_evidence']['source_status_transfer'] = True
        with self.assertRaisesRegex(ValueError, 'correction cannot transfer'):
            audit.validate_prior(item, self.proof, lambda *_: None)

    def test_partial_cannot_promote(self):
        item = deepcopy(self.gram)
        item['correspondence']['unmatched_source_clauses'] = ['unfinished clause']
        with self.assertRaisesRegex(ValueError, 'partial whole'):
            audit.validate_prior(item, self.proof, lambda *_: None)

    def test_missing_gram_proof(self):
        with self.assertRaisesRegex(ValueError, 'missing G09 theorem'):
            audit.add_gram(self.old, {}, {}, {})

    def test_gram_without_geometry(self):
        names = {audit.NS + t for s in audit.GRAM_CANDIDATES.values() for t in s.split()}
        db = {n: ('standalone', 'theorem', '', []) for n in names}
        with self.assertRaisesRegex(ValueError, 'incomplete G09'):
            audit.add_gram(self.old, {}, db, {n: [] for n in names})

    def test_unresolved_reference(self):
        with self.assertRaisesRegex(ValueError, 'unresolved dependency'):
            audit.reachable({'root': ('standalone', 'theorem', '', ['missing'])}, ['root'])


if __name__ == '__main__':
    unittest.main()
