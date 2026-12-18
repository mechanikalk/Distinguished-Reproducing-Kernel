"""Mutation checks against the saved kernel replay. No Lean jobs."""
import gzip
import json
import unittest

import check_anchor as a


class AnchorChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        base=a.verify.foundation()
        import replay
        cls.ns=replay.NS
        cls.loc,_=a.local_sources(base,replay)
        def ledger(out):
            return json.loads(gzip.decompress((out/'kernel.json.gz').read_bytes()))
        old,earlier,*_=ledger(a.c.OUT)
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

    def check_apps(self,calls):
        a.applied_inputs(self.book,self.args,self.rows,calls,self.ns)

    def test_clean(self):
        self.check_graph()
        self.check_apps(self.calls)

    def test_unproved_input(self):
        args=self.args.copy()
        key=self.ns+'anchor_selection'
        _,bs,r=args[key]
        args[key]=[key,bs+[['unit',True,'extra',[]]],r]
        with self.assertRaisesRegex(ValueError,'wrong assumptions'):
            self.check_graph(args=args)

    def test_hypothesis_in_converse(self):
        args=self.args.copy()
        key=self.ns+'anchor_return'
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
        key=self.ns+'anchor_roots'
        rows[key]=[key,'axiom',*rows[key][2:]]
        with self.assertRaisesRegex(ValueError,'bad declaration'):
            self.check_graph(rows=rows)

    def test_unrecorded_theorem(self):
        args=self.args.copy()
        del args[self.ns+'anchor_level']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_changed_definition(self):
        rows=self.rows.copy()
        key=self.ns+'PatternContact'
        rows[key]=list(rows[key])
        rows[key][3]=rows[key][3]+[self.ns+'anchor_restore']
        with self.assertRaisesRegex(ValueError,'definition depends on recovery'):
            self.check_graph(rows=rows)

    def test_missing_witness(self):
        calls=[[k,15 if k=='spin_only' else i] for k,i in self.calls]
        with self.assertRaisesRegex(ValueError,'unapplied input'):
            self.check_apps(calls)

    def test_lost_reproduction(self):
        calls=[[k,11 if k=='contact_output' else i] for k,i in self.calls]
        with self.assertRaisesRegex(ValueError,'unapplied input'):
            self.check_apps(calls)

    def test_missing_call(self):
        with self.assertRaisesRegex(ValueError,'missing direct applications'):
            self.check_apps(self.calls[:-1])

    def test_partial_profile(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[1:])


if __name__=='__main__':
    unittest.main()
