"""Mutation checks against the saved kernel replay. No Lean jobs."""
import gzip
import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import check_polar as a


class PolarChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        base=a.verify.foundation()
        import replay
        cls.ns=replay.NS
        cls.loc,_=a.local_sources(base,replay)
        def ledger(out):
            return json.loads(gzip.decompress((out/'kernel.json.gz').read_bytes()))
        old,earlier,*_=ledger(a.prior.OUT)
        cls.old={v[0]:v for v in old}
        cls.earlier={v[0]:v for v in earlier}
        data,args,cls.groups,cls.extra,_,cls.book,cls.calls=ledger(a.OUT)
        cls.rows={r[0]:r for r in data}
        cls.args={r[0]:r for r in args}

    def check_graph(self,rows=None,args=None,groups=None):
        a.inventory(self.ns,self.loc,self.old,self.earlier,
            list((rows if rows is not None else self.rows).values()),
            list((args if args is not None else self.args).values()),
            self.groups if groups is None else groups,self.extra)

    def test_clean(self):
        self.check_graph()
        a.compare_claims(self.ns,self.args)

    def test_unproved_input(self):
        args=self.args.copy()
        key=self.ns+'polar_response'
        _,bs,r=args[key]
        args[key]=[key,bs+[['unit',True,'extra',[]]],r]
        with self.assertRaisesRegex(ValueError,'wrong assumptions'):
            self.check_graph(args=args)

    def test_hypothesis_in_converse(self):
        args=self.args.copy()
        key=self.ns+'polar_closure'
        _,bs,r=args[key]
        args[key]=[key,bs+[['h',True,'Concise.ContactInput.datum',[]]],r]
        with self.assertRaisesRegex(ValueError,'wrong assumptions'):
            self.check_graph(args=args)

    def test_earlier_graph_changed(self):
        rows=self.rows.copy()
        key=self.ns+'shear_selection'
        rows[key]=rows[key][:3]+[[],[]]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rows)

    def test_unauthorized_axiom(self):
        rows=self.rows.copy()
        key=self.ns+'polar_dilation'
        rows[key]=[key,'axiom',*rows[key][2:]]
        with self.assertRaisesRegex(ValueError,'bad declaration'):
            self.check_graph(rows=rows)

    def test_unrecorded_theorem(self):
        args=self.args.copy()
        del args[self.ns+'polar_product']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_changed_definition(self):
        rows=self.rows.copy()
        key=self.ns+'PolarGeometry'
        rows[key]=list(rows[key])
        rows[key][3]=rows[key][3]+[self.ns+'polar_response']
        with self.assertRaisesRegex(ValueError,'definition depends on recovery'):
            self.check_graph(rows=rows)

    def test_indirect_definition_dependency(self):
        rows=self.rows.copy()
        for name,dep in [('PolarGeometry','PolarAngularAt'),('PolarAngularAt','polar_response')]:
            key=self.ns+name
            rows[key]=list(rows[key])
            rows[key][3]=rows[key][3]+[self.ns+dep]
        with self.assertRaisesRegex(ValueError,'definition depends on recovery'):
            self.check_graph(rows=rows)

    def test_unproved_angular_frame(self):
        args=self.args.copy()
        key=self.ns+'polar_phase_return'
        _,bs,r=args[key]
        args[key]=[key,bs+[['pin',True,'DistinctAxis',[]]],r]
        with self.assertRaisesRegex(ValueError,'wrong assumptions'):
            self.check_graph(args=args)

    def test_disguised_model_input(self):
        args=self.args.copy()
        key=self.ns+'polar_connection_return'
        _,bs,r=args[key]
        bs=[([n,p,'alternative',others] if n=='h' else [n,p,h,others]) for n,p,h,others in bs]
        args[key]=[key,bs,r]
        with self.assertRaisesRegex(ValueError,'changed datum'):
            self.check_graph(args=args)

    def test_missing_instance(self):
        args=self.args.copy()
        del args[self.ns+'polar_model']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_missing_volume_result(self):
        args=self.args.copy()
        del args[self.ns+'polar_jacobian']
        with self.assertRaisesRegex(ValueError,'missing mapped theorem'):
            a.compare_claims(self.ns,args)

    def test_unidentified_declaration(self):
        rows=self.rows.copy()
        key=self.ns+'polar_shortcut'
        rows[key]=[key,'axiom',[],[],[]]
        with self.assertRaisesRegex(ValueError,'missing or extra declarations'):
            self.check_graph(rows=rows)

    def test_compared_claim_status(self):
        raw,stats=a.compare_claims(self.ns,self.args)
        self.assertEqual((stats['named_assertions'],stats['mapped'],stats['unmapped']),(198,160,38))
        for key,kind in [('55','internal'),('22','partial'),('19','internal')]:
            row,=[line for line in raw.decode().splitlines() if line.startswith(key+'\t')]
            self.assertEqual(row.split('\t')[-3:],[kind,'mapped','not-assessed'])

    def test_missing_germ_result(self):
        args=self.args.copy()
        del args[self.ns+'polar_doubling']
        with self.assertRaisesRegex(ValueError,'missing mapped theorem'):
            a.compare_claims(self.ns,args)

    def test_promote_partial(self):
        with TemporaryDirectory() as td:
            fake=Path(td)/'polar.tsv'
            fake.write_text(a.MAP.read_text().replace('22\tpartial\t','22\tinternal\t'))
            with patch.object(a,'MAP',fake), self.assertRaisesRegex(ValueError,'incomplete polar comparison 22'):
                a.compare_claims(self.ns,self.args)

    def test_prescribed_exponent(self):
        rows=self.rows.copy()
        key=self.ns+'PolarVolume'
        rows[key]=list(rows[key])
        cube,=[n for n in rows if n.endswith('.hs_cube')]
        rows[key][3]=rows[key][3]+[cube]
        with self.assertRaisesRegex(ValueError,'definition prescribes the answer'):
            self.check_graph(rows=rows)

    def test_hidden_power(self):
        rows=self.rows.copy()
        # PolarDilation uses PolarTransport. The proof already uses the
        # cube, so the profile size alone cannot detect this change.
        key=self.ns+'PolarTransport'
        rows[key]=list(rows[key])
        cube,=[n for n in rows if n.endswith('.hs_cube')]
        rows[key][3]=rows[key][3]+[cube]
        with self.assertRaisesRegex(ValueError,'definition prescribes the answer'):
            self.check_graph(rows=rows)

    def test_unproved_speed(self):
        args=self.args.copy()
        key=self.ns+'polar_speed'
        _,bs,r=args[key]
        args[key]=[key,bs+[['velocity',True,'PolarSlope',[]]],r]
        with self.assertRaisesRegex(ValueError,'wrong assumptions'):
            self.check_graph(args=args)

    def test_missing_boundary_witness(self):
        args=self.args.copy()
        del args[self.ns+'polar_approach']
        with self.assertRaisesRegex(ValueError,'missing mapped theorem'):
            a.compare_claims(self.ns,args)

    def test_generated_match_owner(self):
        rows=self.rows.copy()
        key=self.ns+'polar_ball'
        rows[key]=list(rows[key])
        rows[key][3]=rows[key][3]+[self.ns+'polar_phase_transform.match_1']
        with self.assertRaisesRegex(ValueError,'wrong match owner'):
            self.check_graph(rows=rows)

    def test_missing_angular_test(self):
        args=self.args.copy()
        del args[self.ns+'polar_dilation']
        with self.assertRaisesRegex(ValueError,'missing mapped theorem'):
            a.compare_claims(self.ns,args)

    def test_partial_profile(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[1:])


if __name__=='__main__':
    unittest.main()
