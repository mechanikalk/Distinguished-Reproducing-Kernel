"""Check the replay graph and the new projection proof and its relation to the archived selection."""
import gzip
import json
import unittest

import check_transport as a


class TransitChecks(unittest.TestCase):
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
        data,args,cls.groups,cls.extra,*_=ledger(a.OUT)
        cls.rows={r[0]:r for r in data}
        cls.args={r[0]:r for r in args}

    def check_graph(self,rows=None,args=None,groups=None,old=None):
        a.inventory(self.ns,self.loc,self.old if old is None else old,self.earlier,
            list((rows if rows is not None else self.rows).values()),
            list((args if args is not None else self.args).values()),
            self.groups if groups is None else groups,self.extra)

    def test_clean(self):
        self.check_graph()

    def test_proof_inputs(self):
        for name in a.REQUIRES:
            with self.subTest(name=name):
                args=self.args.copy()
                key=self.ns+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'transit_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_retains_previous_layer(self):
        for name in ('table_inputs','table_select','table_exists','bi_table','locality_select'):
            k=self.ns+name
            rs=self.rows.copy()
            rs[k]=list(rs[k])
            rs[k][3]=[]
            with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
                self.check_graph(rows=rs)

    def test_no_new_historical_claim(self):
        new,stats=a.historical(self.ns,self.args)
        self.assertEqual((stats['mapped'],stats['unmapped']),(185,13))
        self.assertEqual(new,(a.OUT/'claims.tsv').read_bytes())
        self.assertEqual(new,(a.prior.OUT/'claims.tsv').read_bytes())

    def test_same_tests(self):
        def heading(name):
            path,_,_=self.loc[self.ns+name]
            src=(a.ROOT/(path+'.lean')).read_text()
            return src.split('theorem '+name+' (h : ',1)[1].split(') :\n    ',1)
        base,old=heading('table_inputs')
        current,conclusion=heading('transit_inputs')
        self.assertEqual(base.split(' ∧\n    ∀ f i,')[0],current.split(' ∧\n    ∀ a b,')[0])
        self.assertEqual(old.split(' :=')[0],conclusion.split(' :=')[0])
        for name in ('transit_motion','transit_supply','transit_add'):
            self.assertEqual(heading(name)[0],current)
        for word in ('LocalStep','PathTurn','Slide','IntrinsicSum','hs_perp_motion','sgl_frame','rax_solution'):
            self.assertNotIn(word,current)
        self.assertIn('Q e b ↔ ProjectionLink Q e a e a b',current)
        self.assertEqual(heading('transit_supply')[1].split(' :=')[0],base)
        self.assertEqual(heading('table_select')[0].split(' ∧\n    ∀ f i,')[0],
                         heading('transit_select')[0].split(' ∧\n    ∀ a b,')[0])

    def test_projection_uses_only_directions(self):
        names=set()
        todo=[self.ns+'ProjectionLink']
        while todo:
            name=todo.pop()
            if name in names or name in {'Or','And','False','Iff','Not','Exists','Eq'}:
                continue
            names.add(name)
            todo.extend(self.rows[name][3])
        self.assertEqual(names,{self.ns+'ProjectionLink','Contact.A','Contact.Row','Contact.Agree'})

    def test_missing_proof(self):
        rows=self.rows.copy()
        k=self.ns+'transit_inputs'
        rows[k]=list(rows[k])
        rows[k][3]=rows[k][4]
        with self.assertRaises(ValueError):
            self.check_graph(rows=rows)

    def test_forward_path(self):
        for target,needed,forbidden in [
          ('transit_supply',{'transit_contact','transit_all','raw_second'},
           {'Slide','table_inputs','LocalStep','PathTurn','IntrinsicSum'}),
          ('transit_inputs',{'transit_supply','table_inputs','finish_inputs'},
           {'transit_value','transit_motion','rax_solution','sgl_frame','rw_marked','hs_perp_motion','table_necessary'}),
          ('transit_motion',{'transit_inputs','transit_value','transit_add','transit_three','transit_agreement'},
           {'hs_direct_datum','transit_exists','table_select'}),
          ('transit_select',{'transit_motion','transit_fold','table_select','transit_rectangle'},
           {'hs_direct_datum','transit_exists'})]:
            seen=set()
            todo=[self.ns+target]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            hits={n.split('.')[-1] for n in seen}
            self.assertFalse(forbidden & hits,target)
            self.assertTrue(needed<=hits,(target,needed-hits))


if __name__=='__main__':
    unittest.main()
