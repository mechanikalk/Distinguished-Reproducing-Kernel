"""Mutation checks against the saved kernel replay. No Lean jobs."""
import gzip
import json
import unittest

import check_basis as a


class BasisChecks(unittest.TestCase):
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
                key=self.ns+'basis_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['provided',True,'rw_marked',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'basis_select']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_mapped_statements(self):
        listing,stats=a.compare_claims(self.ns,self.args)
        self.assertEqual(stats['new_items'],{str(k):'internal' for k in range(69,73)})
        self.assertEqual(stats['definition_links'],['58','61'])
        self.assertEqual((stats['mapped'],stats['unmapped']),(169,29))
        self.assertEqual(listing,(a.OUT/'claims.tsv').read_bytes())
        for name in ('rows','solve','degrees','signed','sum_clear','zonal_at'):
            args=self.args.copy()
            del args[self.ns+'basis_'+name]
            with self.assertRaisesRegex(ValueError,'missing mapped theorem'):
                a.compare_claims(self.ns,args)

    def test_evidence_boundaries(self):
        from unittest.mock import patch
        from tempfile import TemporaryDirectory
        with TemporaryDirectory() as tmp:
            path=a.Path(tmp)/'tampered.tsv'
            lines=a.MAP.read_text().splitlines()
            lines[1]=lines[1].rsplit('\t',1)[0]+'\t'
            path.write_text('\n'.join(lines)+'\n')
            with patch.object(a,'MAP',path), self.assertRaisesRegex(ValueError,'incomplete basis comparison'):
                a.compare_claims(self.ns,self.args)

    def test_required_dependencies(self):
        from unittest.mock import patch
        with patch.dict(a.USES,{'pivot':a.USES['pivot']+' basis_recurrence'}):
            with self.assertRaisesRegex(ValueError,'missing dependency'):
                self.check_graph()

    def test_joint_proof(self):
        # The degree recurrence and basis algorithm have distinct proofs.
        def closure(name):
            seen=set()
            todo=[self.ns+'basis_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            return {k.split('.')[-1] for k in seen}
        self.assertNotIn('basis_solve',closure('recurrence'))
        self.assertNotIn('basis_recurrence',closure('solve'))
        joint=closure('select')
        self.assertTrue({'basis_recurrence','basis_solve','basis_product_law','basis_signed',
                         'basis_sum_clear','shared_select'}<=joint)
        self.assertFalse({'hs_direct_datum','Fld','basis_exists'} & joint)
        self.assertEqual(len(a.REQUIRES),96)
        self.assertEqual(len(a.DEFS),18)

    def test_extra_declaration(self):
        rows=self.rows.copy()
        key=self.ns+'basis_extra'
        rows[key]=[key,*rows[self.ns+'BasisValue'][1:]]
        with self.assertRaisesRegex(ValueError,'missing or extra declaration'):
            self.check_graph(rows=rows)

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
        del rows[self.ns+'BasisProductLaw']
        with self.assertRaisesRegex(ValueError,'missing or extra declaration'):
            self.check_graph(rows=rows)


if __name__=='__main__':
    unittest.main()
