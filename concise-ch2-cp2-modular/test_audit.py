"""Regression and rejection checks against the compact replay. No compiler."""
import copy
import gzip
import json
import unittest
from check import endpoints
from tools.plan import ALIAS, NS
from tools.reports import analyze, OUT


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base=json.loads(gzip.decompress((OUT/'kernel.json.gz').read_bytes()))
        cls.roots,cls.groups=endpoints()

    def reject(self,edit,reason):
        data=copy.deepcopy(self.base)
        edit(data)
        with self.assertRaisesRegex(ValueError,reason):
            analyze(data,self.roots,self.groups)

    @staticmethod
    def row(data,short):
        return next(r for r in data[0] if r[0]==ALIAS+short)

    @staticmethod
    def args(data,short):
        return next(r[1] for r in data[1] if r[0]==ALIAS+short)

    def test_census(self):
        counts,_,_=analyze(self.base,self.roots,self.groups)
        self.assertEqual([counts[k] for k in ('declarations','recorded_theorems','archived','roots')],[6444,4919,5901,527])

    def test_unrecorded_theorem(self):
        self.reject(lambda data:data[1].pop(), 'recording coverage')

    def test_actual_axiom(self):
        self.reject(lambda d:self.row(d,'hs_shared').__setitem__(1,'axiom'),'kind')

    def test_assumed_existence(self):
        self.reject(lambda d:self.args(d,'hs_fold_exists').append(['h',True,'other',[]]),'takes parameters')

    def test_circular_return(self):
        self.reject(lambda d:self.row(d,'hs_shared')[3].append('Concise.ContactInput.datum'),'stored conclusion')

    def test_hidden_solution(self):
        self.reject(lambda d:self.row(d,'hs_rebuild')[3].append(ALIAS+'rax_solution'),'stored conclusion')

    def test_forward_proof_in_reverse(self):
        self.reject(lambda d:self.row(d,'hs_shared_recover')[3].append(ALIAS+'hs_at_pair'),'recovery uses')

    def test_direct_model_needs_report(self):
        self.reject(lambda d:self.row(d,'hs_direct_entry')[3].append(ALIAS+'hs_shared'),'model assumed')

    def test_hidden_entry_condition(self):
        self.reject(lambda d:self.row(d,'hs_response')[3].append(ALIAS.removesuffix('Joint.')+'DistinctAxis'),'stored solution in response')

    def test_agreement_as_history_step(self):
        self.reject(lambda d:self.row(d,'hs_course')[3].append(
            ALIAS.split('OrbitPlane.')[0]+'Seed.Agree'),'history assumes return')

    def test_recovery_assumes_continuation(self):
        self.reject(lambda d:self.row(d,'hs_endpoint_recover')[3].append(
            ALIAS+'hs_course_continue'),'endpoint assumes forward proof')

    def test_response_model_given(self):
        self.reject(lambda d:self.args(d,'hs_response_exists').append(['h',True,'other',[]]),'takes parameters')

    def test_public_locations(self):
        from tools.layout import layout
        with self.assertRaisesRegex(ValueError,'missing locations'):
            layout(self.base,self.roots+[ALIAS+'nonexistent'],self.groups)

    def test_replay_totals(self):
        self.reject(lambda d:d[2][0].__setitem__(2,0),'selection')

    def test_missing_reference(self):
        self.reject(lambda d:self.row(d,'hs_fold_exists')[3].append(NS+'.missing'),'availability')

    def test_missing_public_term(self):
        with self.assertRaisesRegex(ValueError,'missing public root'):
            analyze(self.base,self.roots+['Missing'],self.groups)


if __name__=='__main__':
    unittest.main()
