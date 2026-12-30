"""Negative tests for the joint statement and premise inventories. No Lean jobs."""
import gzip
import json
import unittest

import check_register as c


class RegisterChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        base=c.verify.foundation()
        import replay
        cls.replay=replay
        cls.loc,_=c.local_sources(base,replay)
        cls.prior,cls.old,_,cls.main=c.coverage()
        cls.raw=gzip.decompress((c.OUT/'kernel.json.gz').read_bytes())
        rows,arguments,_,_,_,cls.book=json.loads(cls.raw)
        cls.data={n:r for r in rows for n in [r[0]]}
        cls.binders={r[0]:r for r in arguments}

    def graph(self,data=None,binders=None):
        c.verify_graph(self.data if data is None else data,
                       self.binders if binders is None else binders,self.loc,
                       self.prior,self.old,self.replay.NS)

    def check_book(self,b):
        c.analyze_book(b,self.binders,self.data,self.main,self.replay)

    def test_clean(self):
        self.graph()
        self.check_book(self.book)

    def test_missing_earlier_proof(self):
        d=self.data.copy()
        del d[self.replay.NS+'shear_rank']
        with self.assertRaisesRegex(ValueError,'changes outside'):
            self.graph(d)

    def test_altered_edges(self):
        d=self.data.copy()
        name=self.replay.NS+'shear_equation'
        d[name]=d[name].copy()
        d[name][3]=[]
        with self.assertRaisesRegex(ValueError,'changed declaration'):
            self.graph(d)

    def test_concealed_condition(self):
        a=self.binders.copy()
        name=self.replay.NS+'register_ball'
        a[name]=[name,a[name][1][:-1],a[name][2]]
        with self.assertRaisesRegex(ValueError,'unexpected inputs'):
            self.graph(binders=a)

    def test_unsupported_axiom(self):
        d=self.data.copy()
        name=self.replay.NS+'register_reflection'
        d[name]=d[name].copy()
        d[name][1]='axiom'
        with self.assertRaises(ValueError):
            self.graph(d)

    def test_missing_translation(self):
        b=list(self.book)
        b[4]=b[4][:-1]
        with self.assertRaisesRegex(ValueError,'proof tests'):
            self.check_book(b)

    def test_wrong_path(self):
        b=list(self.book)
        paths,used=b[5]
        b[5]=[[[paths[0][0],paths[1][1]],*paths[1:]],used]
        with self.assertRaisesRegex(ValueError,'projection path'):
            self.check_book(b)

    def test_lost_dependent_witness(self):
        b=list(self.book)
        b[6]=b[6][1:]
        with self.assertRaises(ValueError):
            self.check_book(b)

    def test_invented_application(self):
        b=list(self.book)
        rows,packed,slots=b[7]
        b[7]=[[*rows,[self.replay.NS+'register_recover',[[],[],[]]]],packed,slots]
        with self.assertRaises(ValueError):
            self.check_book(b)

    def test_incorrect_frame_slot(self):
        b=list(self.book)
        b[2]=list(b[2])
        n=self.replay.NS+'register_ball'
        i=next(i for i,(name,_) in enumerate(b[2]) if name==n)
        fixed,used,mapped=b[2][i][1]
        b[2][i]=[n,[fixed,used,[*mapped[:-1],19]]]
        with self.assertRaises(ValueError):
            self.check_book(b)

    def test_lost_rank_input(self):
        b=list(self.book)
        rows,packed,slots=b[7]
        rows=[(name,row) for name,row in rows if name!=self.replay.NS+'shear_rank']
        b[7]=[rows,packed,slots]
        with self.assertRaisesRegex(ValueError,'incomplete contact application'):
            self.check_book(b)

    def test_different_contact_source(self):
        b=list(self.book)
        rows,packed,slots=b[7]
        b[7]=[rows,packed,[*slots[:1],['R','forall'],*slots[2:]]]
        with self.assertRaises(ValueError):
            self.check_book(b)


if __name__=='__main__':
    unittest.main()
