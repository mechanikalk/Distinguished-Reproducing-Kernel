"""Mutation checks against the saved kernel replay. No Lean jobs."""
import gzip
import json
import unittest

import check_echo as a


class EchoChecks(unittest.TestCase):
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

    def test_archived_datum(self):
        # Pin the shared statement from b67a28a69, including the
        # existence of a shift and a turn under the frame.
        import hashlib
        source=(a.ROOT/'.build'/'base'/'Datum.lean').read_bytes()
        body=source.split(b'def datum ',1)[1].split(b'#print axioms datum')[0].strip()
        self.assertEqual(hashlib.sha256(body).hexdigest(),
            '44de2eca1685589c737c550f35294e8748e601e307b279b6ec7808c21ba99d60')
        self.assertIn(b'shift M',body)
        self.assertIn(b'turn D',body)
        self.assertIn(b'same k x y '+chr(8594).encode()+b' same k u v',body)

    def test_clean(self):
        self.check_graph()

    def test_proof_inputs(self):
        for name in a.REQUIRES:
            with self.subTest(name=name):
                args=self.args.copy()
                key=self.ns+'echo_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['provided',True,'rw_marked',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'echo_select']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_hidden_motion_or_answer(self):
        for name,dep in [('EchoContact','Contact.Match'),('EchoContact',self.ns+'Transmits'),
                         ('EchoContact',self.ns+'Normalizes'),
                         ('EchoContact',self.ns+'SharedReturn'),('EchoContact',self.ns+'TestAt'),
                         ('EchoContact',self.ns+'PathAxis'),('EchoContact',self.ns+'PathReturn'),
                         ('EchoContact',self.ns+'SharedColumn'),('EchoContact',self.ns+'SendsContacts'),
                         ('EchoContact',self.ns+'ReachesUnit'),('EchoContact',self.ns+'echo_exists')]:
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
                key=self.ns+'EchoContact'
                rows[key]=list(rows[key])
                rows[key][3]=rows[key][3]+[self.ns+name]
                with self.assertRaisesRegex(ValueError,'contact formula'):
                    self.check_graph(rows=rows)

    def test_unproved_dependency(self):
        # Keep the profile counts untouched. A missing dependency is
        # rejected even before the checker can accept such a change.
        with self.assertRaisesRegex(ValueError,'missing dependency'):
            from unittest.mock import patch
            with patch.dict(a.USES,{'step':a.USES['step']+' rw_marked'}):
                self.check_graph()

    def test_input_language(self):
        plain=set(a.POINT)
        self.assertTrue({'KeepsShared','EchoContact','ContactPath','PathMatch'}<=plain)
        self.assertFalse({'PathAxis','PathReturn','Transmits','ReachesUnit','SendsContacts','SharedColumn','SharedReturn','Normalizes'}&plain)
        self.assertEqual(len(plain),16)
        self.assertEqual(len(a.REQUIRES),46)

    def test_no_downstream_shortcuts(self):
        for proof,forbidden in [
                ('echo_contact',['LocalStep','PathTurn','sc_pair','Motion','rax_solution']),
                ('echo_pair',['normalize_loop','inward_both','shared_inverse','PathAxis','LocalStep']),
                ('echo_step',['echo_forward','PathTurn','hs_perp_motion','Slide','echo_queries','echo_unique']),
                ('echo_possible',['echo_step','echo_inputs','echo_forward','PathTurn','echo_queries']),
                ('echo_turn',['LocalStep','echo_step','echo_queries','shared_motion','hs_perp_motion']),
                ('echo_agree',['echo_step','echo_turn','PathTurn','echo_inputs','echo_needed']),
                ('echo_inputs',['echo_needed','echo_queries','rax_solution','sgl_frame','hs_member']),
                ('echo_select',['hs_direct_datum','normalize_five','normalize_four','normalize_nine'])]:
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
        del rows[self.ns+'EchoContact']
        with self.assertRaisesRegex(ValueError,'missing or extra declaration'):
            self.check_graph(rows=rows)


class FiniteExamples(unittest.TestCase):
    """Evaluate the positive and negative cases directly on finite tables."""
    def inspect(self,rows):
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
        def returned(k,x):
            return any(k in rows[v] and same(k,x,v) and
                all(any(v in A[a] and keeps(a,v) and a in path(a,v,y) for a in X)
                    for y in A[k] if rows[y]) for v in X)
        exact=all((x in rows[k])==returned(k,x) for k,x in product(X, repeat=2))
        symmetric=all(x in rows[y] for x in X for y in rows[x])
        self.assertEqual(exact,symmetric and not missing,rows)
        if not exact:
            return 0
        checked=0
        for e,f in product(X,repeat=2):
            if not rows[e] or not rows[f] or rows[e]&A[f]:
                continue
            checked+=1
            def test(x,u):
                return not A[x]&rows[u] and all((q in rows[i])==(x in rows[j])
                    for p in rows[f] for q in rows[e] if not A[p]&rows[q]
                    for a in X if a in path(e,a,e) for i in path(e,a,u) for j in path(e,a,p))
            def step(x,u):
                return same(f,x,u) and any(same(e,x,a) and same(d,a,b) and same(f,b,c) and
                    same(d,r,c) and same(e,u,r)
                    for d in rows[e]&rows[f] for a in A[e] for b in A[f] for c in rows[e] for r in A[e])
            L=[{u for u in X if step(x,u)} for x in X]
            if any(not row for row in rows):
                self.assertTrue(all(L),(rows,e,f))
            if e in rows[e]:
                self.assertTrue(test(f,e))
                self.assertTrue(all(any(test(x,u) for u in A[e]) for x in A[f]))
            if all(rows[x]==rows[y] or not same(f,x,y) for x,y in product(rows[e],repeat=2)):
                for x,y in product(X,repeat=2):
                    for u,v in product(L[x],L[y]):
                        self.assertTrue(not same(e,x,y) or same(e,u,v))
                        self.assertEqual(same(f,x,y),same(f,u,v))
        return checked

    def test_directed(self):
        # Include asymmetric tables. Positive tests alone must recover symmetry.
        for code in range(512):
            self.inspect([{j for j in range(3) if code & (1 << (3*i+j))} for i in range(3)])

    def test_blank(self):
        from itertools import combinations_with_replacement
        edges=list(combinations_with_replacement(range(1,5),2))
        checked=0
        for code in range(1 << len(edges)):
            rows=[set() for _ in range(5)]
            for i,(x,y) in enumerate(edges):
                if code & (1 << i):
                    rows[x].add(y)
                    rows[y].add(x)
            checked+=self.inspect(rows)
        self.assertGreater(checked,0)


if __name__=='__main__':
    unittest.main()
