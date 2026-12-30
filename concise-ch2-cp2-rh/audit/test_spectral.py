"""Check the replay graph and the finite spectral bounds."""
import gzip
import json
import unittest

import check_spectral as a


class SpectralChecks(unittest.TestCase):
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
        del args[self.ns+'spectral_closure']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_previous_condition(self):
        for name in ('pointlaw_closure','pointlaw_inputs','pointlaw_recover','pointlaw_exists',
                     'contactlaw_closure','contactlaw_inputs','unitrow_inputs','recenter_motion'):
            k=self.ns+name
            rows=self.rows.copy()
            rows[k]=list(rows[k])
            rows[k][3]=[]
            with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
                self.check_graph(rows=rows)

    def test_scope(self):
        new,stats,links=a.historical(self.ns,self.args)
        self.assertEqual((stats['mapped'],stats['unmapped']),(191,7))
        self.assertEqual(stats['new_items'],
                         {'231':'internal','254':'partial','255':'partial','256':'partial'})
        self.assertEqual(new,(a.OUT/'claims.tsv').read_bytes())
        self.assertEqual(links,(a.OUT/'comparisons.tsv').read_bytes())
        prev=(a.prior.OUT/'claims.tsv').read_text().splitlines()
        curr=new.decode().splitlines()
        for oldrow,row in zip(prev[1:],curr[1:],strict=True):
            before=oldrow.split('\t')
            after=row.split('\t')
            self.assertEqual(before[:-2],after[:-3])
            self.assertEqual(before[-1],after[-1])
            if after[0] not in stats['new_items']:
                self.assertEqual(after[-3:-1],['-',before[-2]])

    def test_missing_proof(self):
        for name in ('spectral_count_two','spectral_chain','spectral_psd','spectral_three'):
            args=self.args.copy()
            del args[self.ns+name]
            with self.assertRaisesRegex(ValueError,'missing supplier'):
                a.historical(self.ns,args)

    def test_same_input(self):
        def heading(name):
            path,_,_=self.loc[self.ns+name]
            src=(a.ROOT/(path+'.lean')).read_text()
            return src.split('theorem '+name+' (h : ',1)[1].split(') :\n    ',1)[0]
        h=heading('spectral_closure')
        for name in ['pointlaw_closure','pointlaw_motion','pointlaw_select']:
            self.assertEqual(h,heading(name))
        self.assertIn('∀ r k t x, Q k t ↔',h)
        for name in ['GramEntry','GramBounds','GramEigen','IndexAction','DistinctAxis','rw_marked',
                     'PathTurn','rax_solution','LocalStep','ro_positive','hs_form']:
            self.assertNotIn(name,h)

    def test_extra_spectral_input(self):
        import copy
        for name in a.DEFS+['IndexAction','DistinctAxis']:
            args=self.args.copy()
            k=self.ns+'spectral_closure'
            args[k]=copy.deepcopy(args[k])
            next(ds for v,p,_,ds in args[k][1] if v=='h' and p).append(self.ns+name)
            with self.assertRaisesRegex(ValueError,'changed point equation'):
                a.criterion(self.ns,self.rows,args)

    def test_paths(self):
        def dependencies(n):
            seen=set()
            todo=[self.ns+n]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            return {k.split('.')[-1] for k in seen}

        self.assertFalse({'GramEigen','spectral_eigen','DistinctAxis'} & dependencies('spectral_rank'))
        self.assertFalse({'GramEigen','spectral_eigen','DistinctAxis'} & dependencies('spectral_psd'))
        self.assertFalse({'rax_solution','hs_member','datum'} & dependencies('spectral_bounds'))
        self.assertTrue({'spectral_mixed','spectral_lift','hp_gram_det','spectral_chain',
                         'spectral_coordinates','spectral_one','spectral_two','spectral_three',
                         'spectral_count_one','spectral_count_two','spectral_count_three',
                         'spectral_rank','spectral_nonnegative','spectral_orthogonal',
                         'spectral_faces','pointlaw_closure','hs_member_rule'}<=dependencies('spectral_closure'))
        self.assertFalse({'DistinctAxis','pointlaw_exists','hs_direct_datum','Fld',
                          'datum','index_real_eigen','packet_compact'} & dependencies('spectral_closure'))
        self.assertIn('pointlaw_exists',dependencies('spectral_exists'))

    def test_output_not_circular(self):
        for d in ['GramEntry','GramRead','GramMixed','GramEigen','GramBounds']:
            names=set()
            todo=[self.ns+d]
            while todo:
                key=todo.pop()
                if key not in names:
                    names.add(key)
                    todo.extend(self.rows[key][3])
            short={n.split('.')[-1] for n in names}
            self.assertFalse({'rax_solution','hs_member','DistinctAxis','datum','rw_marked'} & short)
            if d!='GramBounds':
                self.assertTrue({'GramBounds','ro_positive','ro_real_square'}.isdisjoint(short))
        self.assertTrue({'GramEntry','GramRead','GramEigen','GramMixed','IndexAction'}<=short)


if __name__=='__main__':
    unittest.main()
