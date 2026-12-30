"""Mutation checks against the saved kernel replay. No Lean jobs."""
import gzip
import json
import unittest

import check_shared as a


class SharedChecks(unittest.TestCase):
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

    def test_proof_inputs(self):
        for name in a.REQUIRES:
            with self.subTest(name=name):
                args=self.args.copy()
                key=self.ns+'shared_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['provided',True,'rw_marked',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'shared_select']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_hidden_motion_or_answer(self):
        for name,dep in [('KeepsShared','Contact.Match'),('KeepsShared',self.ns+'Transmits'),
                         ('SharedReturn',self.ns+'PathAxis'),('SharedReturn',self.ns+'PathReturn'),
                         ('SharedReturn',self.ns+'SharedColumn'),('SharedReturn',self.ns+'SendsContacts'),
                         ('SharedReturn',self.ns+'ReachesUnit'),('SharedReturn',self.ns+'shared_exists')]:
            with self.subTest(name=name):
                rows=self.rows.copy()
                k=self.ns+name
                rows[k]=list(rows[k])
                rows[k][3]=rows[k][3]+[dep]
                with self.assertRaisesRegex(ValueError,'nonlocal symbol'):
                    self.check_graph(rows=rows)

    def test_unproved_dependency(self):
        # Keep the profile counts untouched. A missing dependency is
        # rejected even before the checker can accept such a change.
        with self.assertRaisesRegex(ValueError,'missing dependency'):
            from unittest.mock import patch
            with patch.dict(a.USES,{'axis':a.USES['axis']+' rw_marked'}):
                self.check_graph()

    def test_input_language(self):
        plain=set(a.POINT)
        self.assertTrue({'KeepsShared','SharedReturn','ContactPath','PathMatch'}<=plain)
        self.assertFalse({'PathAxis','PathReturn','Transmits','ReachesUnit','SendsContacts','SharedColumn'}&plain)
        self.assertEqual(len(plain),16)
        self.assertEqual(len(a.REQUIRES),23)

    def test_no_downstream_shortcuts(self):
        for proof,forbidden in [('shared_motion',['rax_solution','rw_marked','sgl_frame','datum']),
                                ('shared_every',['LocalStep','PathTurn','TestAt']),
                                ('shared_pair',['LocalStep','PathTurn','TestAt'])]:
            seen=set()
            todo=[self.ns+proof]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&set(forbidden))

    def test_companion_is_an_output(self):
        columns={self.ns+k for k in ('SharedColumn','shared_column','shared_every')}
        self.assertTrue(columns <= set(self.rows))
        inputs={self.ns+k for k in a.POINT}
        for n in inputs:
            self.assertFalse(set(self.rows[n][3]) & columns,n)

    def test_profiles(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[:-1])

    def test_existing_input_preserved(self):
        rows=self.rows.copy()
        k=self.ns+'PathMatch'
        rows[k]=list(rows[k])
        rows[k][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rows)

    def test_removed_definition(self):
        rows=self.rows.copy()
        del rows[self.ns+'SharedColumn']
        with self.assertRaisesRegex(ValueError,'missing or extra declaration'):
            self.check_graph(rows=rows)


if __name__=='__main__':
    unittest.main()
