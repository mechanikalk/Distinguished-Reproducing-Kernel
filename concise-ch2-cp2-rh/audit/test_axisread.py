"""Check the replay graph and both versions of the return equation."""
import gzip
import json
import unittest

import check_axisread as a


class AxisReadChecks(unittest.TestCase):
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
        del args[self.ns+'axisread_closure']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_earlier_proofs(self):
        for name in ('pointlaw_closure','pointlaw_inputs','spectral_closure','spectral_exists',
                     'contactlaw_closure','unitrow_select','unitrow_inputs','recenter_motion'):
            rows=self.rows.copy()
            k=self.ns+name
            rows[k]=list(rows[k])
            rows[k][3]=[]
            with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
                self.check_graph(rows=rows)

    def test_scope(self):
        claims,stats,_=a.historical(self.ns,self.args)
        self.assertEqual((stats['mapped'],stats['unmapped']),(191,7))
        self.assertEqual(claims,(a.prior.OUT/'claims.tsv').read_bytes())
        self.assertEqual(claims,(a.OUT/'claims.tsv').read_bytes())
        self.assertEqual(stats['new_items'],{})
        self.assertEqual(a.DEFS,[])

    def test_missing_proof(self):
        for name in ('axisread_own','axisread_cover','axisread_record','axisread_one','axisread_four'):
            args=self.args.copy()
            del args[self.ns+name]
            with self.assertRaisesRegex(ValueError,'missing theorem'):
                a.historical(self.ns,args)

    def test_input_change(self):
        import copy
        for name in a.SHORT+a.POINTS:
            for extra in ['IntrinsicSum','PathTurn','LocalStep','GramBounds','rax_solution','hs_member']:
                args=self.args.copy()
                k=self.ns+name
                args[k]=copy.deepcopy(args[k])
                next(ds for v,p,_,ds in args[k][1] if v=='h' and p).append(self.ns+extra)
                with self.assertRaisesRegex(ValueError,'missing direct test'):
                    a.criterion(self.ns,self.rows,args)

    def source(self,n):
        path,_,_=self.loc[self.ns+n]
        src=(a.ROOT/(path+'.lean')).read_text()
        return src.split('theorem '+n+' ',1)[1].split(' := by\n',1)[0].split('\ntheorem ')[0]

    def test_one_probe(self):
        def heading(name):
            return self.source(name).split('(h : ',1)[1].split(') :\n    ',1)[0]
        short=heading('axisread_closure')
        finite=heading('axisread_points')
        live='(∃ x y, Q x y) ∧\n    '
        for equation in (short,finite):
            self.assertTrue(equation.startswith('∀ x k t, Q k t ↔ ∃ o d z, Origin Q o'))
            self.assertIn('Q t z ∧\n      (Q z z → (Contact.A Q z x → Origin Q x ∨',equation)
            self.assertIn('∃ u v, Contact.A Q z u ∧',equation)
            for absent in ('Contact.A Q z v','∀ y i j','LocalStep','PathTurn','IntrinsicSum',
                           'hs_member','datum','rax_solution','DistinctAxis','rw_marked','PathCompact'):
                self.assertNotIn(absent,equation)
        self.assertIn('PairLink Q x k d o ∧ PairLink Q d o x z',short)
        self.assertIn('H z i → G x j → Contact.Match Q i j v u',short)
        self.assertIn('ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z',finite)
        self.assertIn('ContactPath Q z c x j → PathMatch Q z b j v u',finite)
        for name in ('Contact.Paired','Contact.Match','ReturnMatch','PairLink','∃ H G'):
            self.assertNotIn(name,finite)
        for name in ('axisread_inputs','axisread_motion','axisread_select'):
            self.assertEqual(heading(name),live+short)
        self.assertEqual(heading('axisread_point_inputs'),live+finite)
        self.assertEqual(heading('axisread_extract'),short)

    def deps(self,n):
        seen=set()
        todo=[self.ns+n]
        while todo:
            k=todo.pop()
            if k not in seen:
                seen.add(k)
                todo.extend(self.rows[k][3])
        return {k.split('.')[-1] for k in seen}

    def test_forward(self):
        for name in ('axisread_inputs','axisread_point_inputs'):
            deps=self.deps(name)
            self.assertTrue({'axisread_replace','axisread_image','axisread_opposite','axisread_extract',
                             'unitrow_inputs','recenter_inputs'}<=deps)
            self.assertFalse({'axisread_back','axisread_finite','axisread_iff','axisread_criterion',
                              'hs_member','rax_solution','datum','IntrinsicSum','DistinctAxis',
                              'pointlaw_exists','pointlaw_inputs','axisread_select'} & deps)
        self.assertTrue({'axisread_local','axisread_rename','axisread_cover','axisread_unbound'}
                        <=self.deps('axisread_point_inputs'))

    def test_restoration(self):
        self.assertTrue({'axisread_record','axisread_restore','axisread_contacts','hs_rebase_solution',
                         'bare_level','incidence_equation','spectral_closure','axisread_change',
                         'hs_member_rule','axisread_compare'}<=self.deps('axisread_closure'))
        self.assertTrue({'axisread_extract','hs_face_runs','axisread_level'}<=self.deps('axisread_one'))
        self.assertNotIn('axisread_exists',self.deps('axisread_closure'))
        self.assertNotIn('axisread_closure',self.deps('axisread_record'))
        self.assertIn('pointlaw_exists',self.deps('axisread_exists'))
        for s in ['F = K ∨ F = L','ContactLevel (Links F)','∀ t, F r t i',
                  'Equivalent Q T','PathCompact T i','PathPartner T i']:
            self.assertIn(s,self.source('axisread_restore'))

    def test_boundary(self):
        self.assertIn('axisread_row',self.deps('axisread_four'))
        self.assertFalse({'axisread_cycle','axisread_inputs','axisread_own','axisread_closure',
                          'axisread_criterion'} & self.deps('axisread_minimum'))
        self.assertIn('¬ ∃ R',self.source('axisread_four'))


if __name__=='__main__':
    unittest.main()
