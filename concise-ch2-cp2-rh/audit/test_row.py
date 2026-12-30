"""Mutation checks against the saved kernel replay. No Lean jobs."""
import gzip
import json
import unittest

import check_row as a


class RowChecks(unittest.TestCase):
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
        key=self.ns+'row_selection'
        _,bs,r=args[key]
        args[key]=[key,bs+[['unit',True,'extra',[]]],r]
        with self.assertRaisesRegex(ValueError,'wrong assumptions'):
            self.check_graph(args=args)

    def test_hypothesis_in_converse(self):
        args=self.args.copy()
        key=self.ns+'row_return'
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
        key=self.ns+'row_pivot'
        rows[key]=[key,'axiom',*rows[key][2:]]
        with self.assertRaisesRegex(ValueError,'bad declaration'):
            self.check_graph(rows=rows)

    def test_unrecorded_theorem(self):
        args=self.args.copy()
        del args[self.ns+'row_interpolate']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_changed_definition(self):
        rows=self.rows.copy()
        key=self.ns+'RowCompletion'
        rows[key]=list(rows[key])
        rows[key][3]=rows[key][3]+[self.ns+'row_restore']
        with self.assertRaisesRegex(ValueError,'definition depends on recovery'):
            self.check_graph(rows=rows)

    def test_indirect_definition_dependency(self):
        rows=self.rows.copy()
        for name,dep in [('RowCompletion','RowThree'),('RowThree','row_restore')]:
            key=self.ns+name
            rows[key]=list(rows[key])
            rows[key][3]=rows[key][3]+[self.ns+dep]
        with self.assertRaisesRegex(ValueError,'definition depends on recovery'):
            self.check_graph(rows=rows)

    def test_unproved_packet_frame(self):
        args=self.args.copy()
        key=self.ns+'row_packet'
        _,bs,r=args[key]
        args[key]=[key,bs+[['pin',True,'DistinctAxis',[]]],r]
        with self.assertRaisesRegex(ValueError,'wrong assumptions'):
            self.check_graph(args=args)

    def test_disguised_model_input(self):
        args=self.args.copy()
        key=self.ns+'row_classify'
        _,bs,r=args[key]
        bs=[([n,p,'alternative',others] if n=='h' else [n,p,h,others]) for n,p,h,others in bs]
        args[key]=[key,bs,r]
        with self.assertRaisesRegex(ValueError,'changed datum'):
            self.check_graph(args=args)

    def test_missing_instance(self):
        args=self.args.copy()
        del args[self.ns+'row_instance']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_missing_gram_result(self):
        args=self.args.copy()
        del args[self.ns+'row_normalized']
        with self.assertRaisesRegex(ValueError,'missing mapped theorem'):
            a.compare_claims(self.ns,args)

    def test_unidentified_declaration(self):
        rows=self.rows.copy()
        key=self.ns+'row_shortcut'
        rows[key]=[key,'axiom',[],[],[]]
        with self.assertRaisesRegex(ValueError,'missing or extra declarations'):
            self.check_graph(rows=rows)

    def test_compared_claim_status(self):
        raw,stats=a.compare_claims(self.ns,self.args)
        self.assertEqual(stats,dict(named_assertions=198,mapped=141,unmapped=57,new_items=['257']))
        row,=[line for line in raw.decode().splitlines() if line.startswith('257\t')]
        self.assertEqual(row.split('\t')[-3:],['1','mapped','not-assessed'])

    def test_partial_profile(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[1:])


if __name__=='__main__':
    unittest.main()
