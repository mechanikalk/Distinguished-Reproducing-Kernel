"""Mutation checks against the saved kernel replay. No Lean jobs."""
import gzip
import json
import unittest

import check_normalize as a


class NormalizationChecks(unittest.TestCase):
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
                key=self.ns+'normalize_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['provided',True,'rw_marked',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'normalize_select']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_hidden_motion_or_answer(self):
        for name,dep in [('Normalizes','Contact.Match'),('Normalizes',self.ns+'Transmits'),
                         ('Normalizes',self.ns+'SharedReturn'),('Normalizes',self.ns+'TestAt'),
                         ('Normalizes',self.ns+'PathAxis'),('Normalizes',self.ns+'PathReturn'),
                         ('Normalizes',self.ns+'SharedColumn'),('Normalizes',self.ns+'SendsContacts'),
                         ('Normalizes',self.ns+'ReachesUnit'),('Normalizes',self.ns+'normalize_exists')]:
            with self.subTest(name=name):
                rows=self.rows.copy()
                k=self.ns+name
                rows[k]=list(rows[k])
                rows[k][3]=rows[k][3]+[dep]
                with self.assertRaisesRegex(ValueError,'nonlocal symbol'):
                    self.check_graph(rows=rows)

    def test_unmarked_law_excludes_local_tests(self):
        # These atoms are allowed in the final criterion but must stay
        # outside the input used to recover point recognition.
        for name in ('PathTurn','LocalStep','PathMatch','PathCompact','PathPartner'):
            with self.subTest(name=name):
                rows=self.rows.copy()
                key=self.ns+'Normalizes'
                rows[key]=list(rows[key])
                rows[key][3]=rows[key][3]+[self.ns+name]
                with self.assertRaisesRegex(ValueError,'normalization formula'):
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
        self.assertTrue({'KeepsShared','Normalizes','ContactPath','PathMatch'}<=plain)
        self.assertFalse({'PathAxis','PathReturn','Transmits','ReachesUnit','SendsContacts','SharedColumn','SharedReturn'}&plain)
        self.assertEqual(len(plain),16)
        self.assertEqual(len(a.REQUIRES),42)

    def test_no_downstream_shortcuts(self):
        for proof,forbidden in [('normalize_visible',['LocalStep','PathTurn','TestAt','sgl_frame','datum']),
                                ('normalize_point',['PathAxis','SharedReturn','LocalStep','PathTurn']),
                                ('normalize_shared',['Motion','Paired','sc_pair','sgl_frame','rax_solution']),
                                ('normalize_inputs',['normalize_necessary','normalize_equiv','rax_solution']),
                                ('normalize_select',['normalize_five','normalize_four','normalize_two','normalize_nine','hs_direct_datum'])]:
            seen=set()
            todo=[self.ns+proof]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&set(forbidden))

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
        del rows[self.ns+'Normalizes']
        with self.assertRaisesRegex(ValueError,'missing or extra declaration'):
            self.check_graph(rows=rows)


class LocalTests(unittest.TestCase):
    """Independent enumeration of the four finite examples, checking all input points."""
    def inspect(self,rows,e,f,expected_missing=None):
        from itertools import product
        from functools import lru_cache
        X=range(len(rows))
        A=[{i for i in X if rows[k]==rows[i] or not rows[k]&rows[i]} for k in X]
        def same(k,x,y):
            return rows[x]&A[k]==rows[y]&A[k]
        @lru_cache(None)
        def shared(k,a,x,u):
            return u in A[x] and any(A[t]&rows[a]&rows[u] for t in rows[k]&rows[x])
        @lru_cache(None)
        def path(k,a,x):
            return {u for u in X if A[x]==A[u] and ((not rows[x] and not rows[u]) or
                any(shared(k,a,z,b) and shared(z,b,x,u) for z,b in product(X,repeat=2)))}
        @lru_cache(None)
        def keeps(k,a):
            return all(path(k,a,x) for x in X) and all(
                any(A[t]<=A[s] for s in rows[u]&rows[v])
                for x,y in product(X,repeat=2) for t in rows[x]&rows[y]
                for u in path(k,a,x) for v in path(k,a,y))
        missing={(k,x) for k in X for x in A[k] if rows[k] and rows[x] and not
            any(keeps(a,v) and a in path(a,v,x) for a in X for v in rows[k]&A[a])}
        self.assertEqual(missing,expected_missing or set())
        self.assertTrue(all((x in A[k] and same(k,x,k))==(rows[x]==rows[k]) for k,x in product(X,repeat=2)))
        def test(x,u):
            return not A[x]&rows[u] and all((q in rows[i])==(x in rows[j])
                for p in rows[f] for q in rows[e] if not A[p]&rows[q]
                for a in X if a in path(e,a,e) for i in path(e,a,u) for j in path(e,a,p))
        def step(x,u):
            return same(f,x,u) and any(same(e,x,a) and same(d,a,b) and same(f,b,c) and
                same(d,r,c) and same(e,u,r)
                for d in rows[e]&rows[f] for a in A[e] for b in A[f] for c in rows[e] for r in A[e])
        L=[{u for u in X if step(x,u)} for x in X]
        T=[{u for u in X if test(x,u)} for x in X]
        forward=all(same(k,u,v) for k in rows[e] for x in X for a in A[e] if same(k,x,a)
                    for u in L[x] for v in L[a])
        return L,T,forward

    def test_missing_step(self):
        L,T,ok=self.inspect([set(),{1}],1,1)
        self.assertEqual(L,[set(),{1}])
        self.assertTrue(all(T) and ok)

    def test_missing_turn(self):
        L,T,ok=self.inspect([set(),{1,3},{2,3},{1,2,3}],1,2)
        self.assertTrue(all(L) and ok)
        self.assertEqual([i for i in range(4) if not T[i]],[3])

    def test_nine_directions(self):
        # An independent exact finite test using the earlier Nine relation.
        from itertools import product
        P=list(product(range(3),repeat=2))
        rows=[{j for j,(a,b) in enumerate(P) if (x*a+y*b)%3==1} for x,y in P]
        missing={(k,i) for k,r in enumerate(rows) if r for i,t in enumerate(rows)
                 if t and (r==t or not (r&t)) and i not in r}
        self.assertEqual(len(missing),8)
        L,T,ok=self.inspect(rows,P.index((1,0)),P.index((0,1)),missing)
        self.assertTrue(all(L) and all(T) and ok)
        for i,(x,y) in enumerate(P):
            self.assertEqual(L[i],{P.index(((x+1)%3,y))})
            self.assertEqual(T[i],{P.index((y,(-x)%3))})

    def test_conflicting_step(self):
        L,T,ok=self.inspect([set(),{1,3,4},{2,3,4},{1,2,3},{1,2,4}],1,2)
        self.assertTrue(all(L) and all(T))
        self.assertEqual(L[1],{0,1})
        self.assertFalse(ok)


if __name__=='__main__':
    unittest.main()
