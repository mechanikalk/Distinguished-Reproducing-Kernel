"""Negative controls on separate in-memory copies of the replay inventory."""
import unittest
import check


class ReadingChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.ledger = check.saved()
        cls.names = check.sources(check.ROOT)

    def reject(self, table, name, field, change, reason):
        ledger = self.ledger.copy()
        rows = ledger[table] = ledger[table].copy()
        i = next(i for i, row in enumerate(rows) if row[0] == name)
        row = rows[i] = rows[i].copy()
        row[field] = change(row[field])
        self.assertNotEqual(row[field], self.ledger[table][i][field], 'Ineffective mutation')
        with self.assertRaisesRegex(ValueError, reason):
            check.verify(ledger, self.names)

    def test_prime_norm_equivalence_cannot_become_an_assumption(self):
        self.reject(3, check.NS + 'PrimeNormTests', 1,
                    lambda s: s.replace('↔', '→', 1), 'Changed public claim')

    def test_return_cannot_require_primality_by_definition(self):
        self.reject(3, check.NS + 'OPColumnReturn', 1,
                    lambda s: s + ' ∧ CountPrime Q e o n', 'Changed public claim')

    def test_both_divisor_equations_must_use_the_same_witness(self):
        self.reject(3, check.NS + 'DivisorRows', 1,
                    lambda s: s.replace('Q e o r v m))', 'Q e o r u m))', 1),
                    'Changed public claim')

    def test_extra_input(self):
        self.reject(1, check.ENTRY, 1, lambda args: args + [args[-1]], 'Changed premises')

    def test_changed_return_equation(self):
        self.reject(0, check.ENTRY, 2, lambda s: s.replace('↔', '→', 1), 'Changed premises')

    def test_changed_anchor(self):
        self.reject(0, check.ANCHOR, 2, lambda s: s + ' ', 'Changed selection dependency')

    def test_dropped_proof(self):
        self.reject(0, check.ENTRY, 3,
                    lambda ds: [d for d in ds if d != check.NS + 'internal_readings'], 'Unreachable')

    def test_surplus_source(self):
        with self.assertRaisesRegex(ValueError, 'unexpected declaration'):
            check.verify(self.ledger, self.names | {check.NS + 'unused'})

    def test_missing_dependency(self):
        self.reject(0, check.ENTRY, 3, lambda ds: ds + ['Absent'], 'Missing dependency')

    def test_example_as_premise(self):
        self.reject(0, check.ENTRY, 3, lambda ds: ds + [check.NS + 'polar_closed'],
                    'Check closed example separation')

    def test_extra_foundation(self):
        # A model-only host name must not become a general dependency.
        self.reject(0, check.ENTRY, 3, lambda ds: ds + ['Nat'], 'New host dependency')

    def test_new_project_primitive(self):
        from boundary import no_new_foundation
        n = check.NS + 'NewRule'
        with self.assertRaisesRegex(ValueError, 'primitive'):
            no_new_foundation({n: [n, 'inductive']}, set(), {n})

    def test_assumption_and_imports(self):
        from boundary import local_header
        src = (check.ROOT / 'Images.lean').read_text()
        for name in ['Mathlib', 'Lean', 'Std', 'Init', 'Other']:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'imports'):
                local_header('import ' + name + '\n' + src, ['Basis'], 'Images')
        for term in ['axiom assumed : True', 'theorem proof : True := by sorry',
                     'opaque premise : Prop', 'open Classical', 'def modulus := Nat']:
            with self.subTest(term=term), self.assertRaisesRegex(ValueError, 'foundation'):
                local_header(src + '\n' + term, ['Basis'], 'Images')

    def test_first_encounter_does_not_assume_success(self):
        self.reject(0, check.NS + 'op_first_row_far', 3,
                    lambda ds: ds + [check.NS + 'op_first_row_return'], 'Wrong direction')

    def test_later_hit_does_not_assume_decision(self):
        self.reject(0, check.NS + 'op_ahead_next', 3,
                    lambda ds: ds + [check.NS + 'op_ahead_decide'], 'Wrong direction')

    def test_no_primality_in_return_construction(self):
        self.reject(0, check.NS + 'op_column_exists', 3,
                    lambda ds: ds + [check.NS + 'CountPrime'], 'Wrong direction')

    def test_perfection_is_not_a_scan_premise(self):
        self.reject(0, check.NS + 'divisor_read_exists', 3,
                    lambda ds: ds + [check.NS + 'op_perfect'], 'Wrong direction')

    def test_unit_divisor_scan_is_independent_of_residue_tests(self):
        self.reject(0, check.NS + 'divisor_read_unit', 3,
                    lambda ds: ds + [check.NS + 'CountInverse'], 'Wrong direction')

    def test_no_assumed_diamond(self):
        self.reject(0, check.NS + 'op_scans_far', 3,
                    lambda ds: [d for d in ds if d != check.NS + 'op_diamond_scan'],
                    'Missing route')

    def test_no_missing_bodies(self):
        changed = self.ledger.copy()
        changed[3] = changed[3][1:]
        with self.assertRaisesRegex(ValueError, 'Incomplete definitions'):
            check.verify(changed, self.names)

    def test_no_duplicate_body(self):
        changed = self.ledger.copy()
        changed[3] = changed[3] + [changed[3][0]]
        with self.assertRaisesRegex(ValueError, 'Incomplete definitions'):
            check.verify(changed, self.names)


if __name__ == '__main__':
    unittest.main()
