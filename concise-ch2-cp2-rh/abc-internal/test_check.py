"""Negative controls on separate in-memory copies of the replay inventory."""
from pathlib import Path
import shutil
import tempfile
import unittest
import check


class InternalChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.ledger = check.saved()
        cls.data = {r[0]: r for r in cls.ledger[0]}
        cls.names = check.sources(check.ROOT)

    def reject(self, table, name, field, change, reason):
        ledger = self.ledger.copy()
        rows = ledger[table] = ledger[table].copy()
        i = next(i for i, row in enumerate(rows) if row[0] == name)
        row = rows[i] = rows[i].copy()
        row[field] = change(row[field])
        with self.assertRaisesRegex(ValueError, reason):
            check.verify(ledger, self.names)

    def test_extra_input(self):
        self.reject(1, check.ENTRY, 1, lambda args: args + [args[-1]], 'Changed premises')

    def test_changed_return_equation(self):
        self.reject(0, check.ENTRY, 2, lambda s: s.replace('↔', '→', 1), 'Changed premises')

    def test_changed_anchor(self):
        self.reject(0, check.ANCHOR, 2, lambda s: s + ' ', 'Changed selection dependency')

    def test_dropped_proof(self):
        self.reject(0, check.ENTRY, 3,
                    lambda ds: [d for d in ds if d != check.LOCAL + 'abc_column_seed'], 'Unreachable')

    def test_surplus_source(self):
        with self.assertRaisesRegex(ValueError, 'unexpected declaration'):
            check.verify(self.ledger, self.names | {check.NS + 'unused'})

    def test_missing_dependency(self):
        self.reject(0, check.ENTRY, 3, lambda ds: ds + ['Absent'], 'Missing dependency')

    def test_example_as_premise(self):
        self.reject(0, check.ENTRY, 3, lambda ds: ds + [check.NS + 'polar_closed'],
                    'Check closed example separation')


    def test_only_generated_matchers_expand(self):
        rows = {
            'proof': ['proof', 'theorem', 'P', ['proof.match_1'], []],
            'proof.match_1': ['proof.match_1', 'definition', 'P', ['helper'], []],
            'helper': ['helper', 'theorem', 'P', ['supplier'], []],
        }
        self.assertEqual(check.named_records(rows, {'proof', 'proof.match_1'}),
                         {'proof': ['proof', 'theorem', 'P', ['helper'], []]})
        rows['proof.match_1'][1] = 'theorem'
        with self.assertRaisesRegex(ValueError, 'Unexpected matcher'):
            check.named_records(rows, {'proof'})

    def test_matcher_cycles_fail(self):
        rows = {
            'proof': ['proof', 'theorem', 'P', ['proof.match_1'], []],
            'proof.match_1': ['proof.match_1', 'definition', 'P', ['proof.match_1'], []],
        }
        with self.assertRaisesRegex(ValueError, 'Cyclic matcher'):
            check.named_records(rows, {'proof'})

    def reached(self, name):
        return {n.split('.')[-1] for n in check.closure(self.data, check.LOCAL + name)}

    def test_unsupplied_uniform_bound(self):
        self.reject(0, check.LOCAL + 'abc_common_test', 3,
                    lambda ds: ds + ['unproved_uniform_bound'], 'Missing dependency')

    def test_native_arithmetic_in_helper(self):
        self.reject(0, check.LOCAL + 'abc_indicator_exists', 3,
                    lambda ds: ds + ['Nat'], 'New host dependency|Arithmetic supplier')

    def test_axiom_hidden_in_helper(self):
        self.reject(0, check.LOCAL + 'abc_probe_iff', 1, lambda _: 'axiom', 'Unsupported kind')

    def test_undeclared_imports_and_placeholders(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for mod in [*check.MODULES, 'audit/Load', 'audit/Replay']:
                dest = root / (mod + '.lean')
                dest.parent.mkdir(exist_ok=True)
                shutil.copyfile(check.ROOT / (mod + '.lean'), dest)
            p = root / 'Height.lean'
            source = p.read_text()
            for lib in ('Init', 'Lean', 'Std', 'Mathlib', 'CountReturn', 'AbcWindowLaws'):
                with self.subTest(lib=lib), self.assertRaisesRegex(ValueError, 'Changed imports'):
                    p.write_text(source.replace('import Column', 'import Column\n  import ' + lib))
                    check.sources(root)
            for word in ('sorry', 'admit', 'axiom', 'Classical.choice', 'propext'):
                with self.subTest(word=word), self.assertRaisesRegex(ValueError, 'Forbidden supplier'):
                    p.write_text(source + '\n' + word + '\n')
                    check.sources(root)

    def test_general_proof_uses_all_local_declarations(self):
        general = check.closure(self.data, check.ENTRY)
        self.assertEqual(general & self.names, self.names - {check.MODEL})
        self.assertFalse({'Nat', check.NS+'polar_closed', check.MODEL} & general)
        self.assertTrue({'Nat', check.NS+'polar_closed'} <= check.closure(self.data, check.MODEL))
        self.assertTrue({'polar_select', 'rax_solution_iff', 'au_criterion', 'abc_images',
                         'abc_column_identify', 'abc_column_seed', 'hs_member_rule'}
                        <= self.reached('abc_return'))

    def test_separate_radical_measurements(self):
        immediate = self.reached('AbcRadical')
        self.assertTrue({'CountCover', 'CountDvd'} <= immediate)
        self.assertFalse({'CountPrime', 'CountMultiplicity', 'AbcUniform'} & immediate)
        self.assertTrue({'CountPrime', 'CountMultiplicity'} <= self.reached('AbcIndicator'))
        self.assertTrue({'abc_indicator_exists', 'abc_indicator_radical', 'abc_radical_unique'}
                        <= self.reached('abc_radical_iff'))

    def test_gap_selects_before_coprimality_or_radical(self):
        early = self.reached('AbcEarlyHeight')
        self.assertTrue({'AbcReaches', 'AbcGapProbe', 'AbcImage', 'IntrinsicSum', 'rpow_at'} <= early)
        self.assertFalse({'CountCoprime', 'CountPrime', 'CountMultiplicity', 'AbcRadical', 'AbcPoint',
                          'AbcUniform', 'AbcCommonTest', 'AbcTail', 'CountDvd'} & early)
        self.assertTrue({'abc_reaches_coprime', 'count_coprime_bezout', 'abc_reaches_iff',
                         'abc_point_exists', 'abc_power_mono', 'abc_image_exists'}
                        <= self.reached('abc_common_height'))
        self.assertTrue({'abc_reaches_at', 'abc_reaches_least', 'abc_reading_exists',
                         'abc_point_unique', 'abc_probe_total'} <= self.reached('abc_images'))

    def test_column_reads_the_gap_directly(self):
        unit = self.reached('AbcColumnUnit')
        self.assertTrue({'AbcColumnMotion', 'Turn', 'AbcImage', 'IntrinsicSum'} <= unit)
        self.assertFalse({'AbcUniform', 'AbcRadical', 'CountDvd', 'CountCoprime', 'AbcPoint'} & unit)
        self.assertTrue({'abc_column_motion', 'turn_exists', 'abc_image_exists', 'abc_image_read',
                         'abc_common_column_read', 'rc_injective'} <= self.reached('abc_column_unit'))

    def test_only_the_identification_mentions_uniformity(self):
        for name in ('abc_column_seed', 'abc_common_height', 'abc_column_prefix',
                     'abc_common_column_stable', 'abc_column_unit', 'abc_images'):
            self.assertFalse({'AbcUniform', 'AbcTail', 'AbcCommonTest'} & self.reached(name), name)
        self.assertTrue({'abc_common_column_prefix', 'count_common_multiple'}
                        <= self.reached('abc_column_prefix'))
        self.assertTrue({'abc_common_height', 'abc_column_unit', 'abc_tail_uniform', 'abc_uniform_tail'}
                        <= self.reached('abc_column_identify'))
        public = ' '.join((check.ROOT / 'Conclusion.lean').read_text().split())
        self.assertIn('(AbcUniform Q e o ↔ AbcCommonTest Q e o) ∧ (AbcUniform Q e o ↔ ∀ k,', public)
        self.assertIn('sol,result,(hs_member_rule sol _).mp result', public)
        self.assertEqual(public.count('AbcUniform'), 2)


if __name__ == '__main__':
    unittest.main()
