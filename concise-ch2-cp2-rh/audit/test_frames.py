"""Check the replay graph and the exact statements for dual frames, restrictions and projective transport."""
import gzip
import json
import unittest

import check_frames as a


class FrameChecks(unittest.TestCase):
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
        del args[self.ns+'locality_member']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_retains_previous_layer(self):
        for name in ('table_inputs','table_select','table_exists'):
            k=self.ns+name
            rs=self.rows.copy()
            rs[k]=list(rs[k])
            rs[k][3]=[]
            with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
                self.check_graph(rows=rs)

    def test_scope(self):
        new,stats,links=a.historical(self.ns,self.args)
        self.assertEqual((stats['mapped'],stats['unmapped']),(185,13))
        self.assertEqual(stats['new_items'],{'200':'partial','220':'internal','298':'correction'})
        self.assertEqual(new,(a.OUT/'claims.tsv').read_bytes())
        self.assertEqual(links,(a.OUT/'comparisons.tsv').read_bytes())
        before=(a.prior.OUT/'claims.tsv').read_text().splitlines()
        after=new.decode().splitlines()
        self.assertEqual(len(before),len(after))
        for old,row in zip(before[1:],after[1:]):
            x,y=old.split('\t'),row.split('\t')
            self.assertEqual(x[:-2],y[:-3])
            self.assertEqual(x[-1],y[-1])
            if x[0] in stats['new_items']:
                self.assertEqual((x[-2],y[-2]),('unmapped','mapped'))
                self.assertEqual(y[-3],stats['new_items'][x[0]])
            else:
                self.assertEqual((y[-3],y[-2]),('-',x[-2]))

    def test_all_comparisons_require_proofs(self):
        seen=set()
        for key in sorted(a.COMPARISONS,key=int):
            for n in a.COMPARISONS[key][1].split():
                # A shared theorem is checked at the first item using it.
                if n in seen:
                    continue
                seen.add(n)
                args=self.args.copy()
                del args[self.ns+n]
                with self.assertRaisesRegex(ValueError,'missing supplier '+key):
                    a.historical(self.ns,args)

    def test_exact_input_text(self):
        def premise(path,name):
            s=path.read_text().split('theorem '+name+' (h : ',1)[1]
            return s.split(') :\n    ',1)[0]
        direct=premise(a.prior.HERE/'RHTableSplit.lean','table_inputs')
        marked=premise(a.prior.HERE/'RHTableClosure.lean','table_select')
        proof=a.ROOT/'biorthogonal'/'RHBiClosure.lean'
        self.assertEqual(direct,premise(proof,'bi_table'))
        self.assertEqual(marked,premise(proof,'bi_select'))
        self.assertEqual(marked,premise(a.ROOT/'stability'/'RHStabilityClosure.lean','locality_select'))
        for k in a.DEFS:
            self.assertNotIn(k,direct)
            self.assertNotIn(k,marked)

    def test_entry_symbols(self):
        a.criterion(self.ns,self.rows,self.args)
        for n in ('bi_table','bi_select','locality_select'):
            args=self.args.copy()
            key=self.ns+n
            k,bs,rest=args[key]
            args[k]=[k,[[v,p,h,d+[self.ns+'BiInverse'] if p else d] for v,p,h,d in bs],rest]
            with self.assertRaisesRegex(ValueError,'changed entry assumptions'):
                a.criterion(self.ns,self.rows,args)

    def test_profiles(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[:-1])
        self.assertEqual((len(a.REQUIRES),len(a.DEFS)),(56,11))
        for name in a.REQUIRES:
            key=self.ns+name
            rs=self.rows.copy()
            rs[key]=list(rs[key])
            rs[key][3]=[]
            with self.assertRaises(ValueError):
                self.check_graph(rows=rs)

    def test_formula_dependencies(self):
        for name in ['BiIndependent','BiDual','BiInverse','BiLaws','BiGeometry',
                     'StabilityDiagonal','StabilityTriple','StabilityRestriction','StabilityTransport']:
            rs=self.rows.copy()
            k=self.ns+name
            rs[k]=list(rs[k])
            rs[k][3]=[]
            with self.assertRaisesRegex(ValueError,'changed formula'):
                a.criterion(self.ns,rs,self.args)

    def test_order_of_construction(self):
        for name,required,blocked in [
            ('bi_exists',{'bi_unit','bi_remove','bi_separate','bi_delete'},
             {'bi_laws','BiInverse','IndexProduct','DistinctAxis','hs_member'}),
            ('bi_products',{'bi_left','bi_right','bi_expand','index_product_adjoint'},
             {'DistinctAxis','bi_identity','bi_model','hs_member'}),
            ('bi_faces',{'bi_domain','hs_anisotropic','packet_nondegenerate'},{'hs_member','table_exists'}),
            ('bi_table',{'table_inputs','bi_member','bi_geometry'},{'table_exists','table_select'}),
            ('locality_union',{'locality_opposite','sixth_pair','sixth_not_unit'},{'BiGeometry','hs_member'}),
            ('locality_transport',{'locality_diagonal','locality_positive','locality_triple','chart_kernel_word'},
             {'locality_union','hs_member'}),
            ('locality_select',{'table_select','locality_member','bi_geometry','locality_transport'},
             {'hs_direct_datum','table_exists'}),
            ('locality_model',{'table_exists','locality_select','hs_member_read'},set())]:
            seen=set()
            todo=[self.ns+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            hits={n.split('.')[-1] for n in seen}
            self.assertFalse(blocked&hits,name)
            self.assertTrue(required<=hits,(name,required-hits))

    def test_no_inverse_premise(self):
        self.assertEqual(a.REQUIRES['bi_laws'],'w sum ry nr ind')
        self.assertEqual(a.REQUIRES['bi_exists'],'w sum ry nr ind hi')
        self.assertEqual(a.REQUIRES['bi_faces'],'w sum ry')
        self.assertEqual(a.REQUIRES['bi_geometry'],'w')
        self.assertEqual(a.REQUIRES['locality_union'],'w')
        self.assertEqual(a.REQUIRES['locality_model'],'')
        self.assertEqual(a.REQUIRES['bi_model'],'')


if __name__=='__main__':
    unittest.main()
