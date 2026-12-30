"""Check the replay graph and the exact statements on the new comparison criterion."""
from itertools import product, combinations_with_replacement
import gzip
import json
import unittest

import check_exact as a


class ExactChecks(unittest.TestCase):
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
                key=self.ns+'exact_'+name
                _,bs,r=args[key]
                args[key]=[key,bs+[['extra',True,'hs_perp_motion',[]]],r]
                with self.assertRaisesRegex(ValueError,'wrong assumptions'):
                    self.check_graph(args=args)

    def test_missing_membership(self):
        args=self.args.copy()
        del args[self.ns+'exact_fold']
        with self.assertRaisesRegex(ValueError,'wrong statements'):
            self.check_graph(args=args)

    def test_point_language(self):
        self.assertTrue({'ReturnedCell','CrossReading','ContactPath','ExactChange'}<=set(a.POINT))
        self.assertFalse({'PathTurn','LocalStep','LocalAnchor','Normalizes','TestAt','Slide'}&set(a.POINT))
        self.assertEqual(len(a.POINT),14)
        self.assertEqual(len(a.REQUIRES),38)

    def test_hidden_premises(self):
        for item in ('LocalStep','LocalAnchor','PathTurn','TestAt','TurnAt','Slide','Normalizes',
                     'hs_perp_motion','rax_solution','diag_exists','diag_order','diag_whole','EchoContact','KeepsShared','hs_pair_order'):
            with self.subTest(item=item):
                rs=self.rows.copy()
                k=self.ns+'CrossReading'
                rs[k]=list(rs[k])
                rs[k][3]=rs[k][3]+[self.ns+item]
                with self.assertRaisesRegex(ValueError,'nonlocal symbol'):
                    self.check_graph(rows=rs,old={**self.old,k:rs[k]})

    def test_previous_result_unchanged(self):
        rs=self.rows.copy()
        key=self.ns+'silence_inputs'
        rs[key]=list(rs[key])
        rs[key][3]=[]
        with self.assertRaisesRegex(ValueError,'changed earlier declaration'):
            self.check_graph(rows=rs)

    def test_definition_budget(self):
        lines=a.criterion(self.ns,self.rows,self.args).decode().splitlines()[1:]
        for name,size in [('order',8),('geometry',8),('inputs',9),('select',12)]:
            self.assertEqual(sum(t.startswith('exact_'+name+'\t') for t in lines),size)
        key=self.ns+'exact_inputs'
        args=self.args.copy()
        n,bs,tail=args[key]
        args[key]=[n,[[v,p,head,ds+[self.ns+'PathLevel'] if p else ds] for v,p,head,ds in bs],tail]
        with self.assertRaisesRegex(ValueError,'changed point definitions inputs'):
            a.criterion(self.ns,self.rows,args)

    def test_profiles(self):
        with self.assertRaisesRegex(ValueError,'missing profile'):
            self.check_graph(groups=self.groups[:-1])

    def test_point_definitions(self):
        for key,part,diagnostic in [('ReturnedCell','ExactChange','cell formula'),
                                    ('ExactChange','PathMatch','change formula'),
                                    ('CrossReading','Contact.Agree','cross reading')]:
            rs=self.rows.copy()
            k=self.ns+key
            rs[k]=list(rs[k])
            q=part if '.' in part else self.ns+part
            rs[k][3]=[d for d in rs[k][3] if d!=q]
            old={**self.old,k:rs[k]} if k in self.old else self.old
            with self.assertRaisesRegex(ValueError,diagnostic):
                self.check_graph(rows=rs,old=old)

    def test_layers(self):
        for name,blocked in {
            'order':{'CrossReading','exact_positive','exact_upgrade','exact_geometry','exact_equalize',
                     'hs_pencil_commute','diag_products','LocalStep','PathTurn','rax_solution'},
            'geometry':{'CrossReading','exact_supply','exact_needed','exact_inputs','silence_example',
                        'silence_mutual','diag_products','LocalStep','PathTurn','rax_solution','rw_marked'},
            'supply':{'LocalStep','PathTurn','exact_equalize','exact_transfer','exact_reading','exact_criterion',
                      'exact_needed','normalize_criterion','corner_inputs','silence_inputs','rax_solution'},
            'inputs':{'exact_criterion','exact_uniform','exact_equalize','exact_needed','hs_member','rax_solution',
                      'silence_inputs','diag_order','exact_four','exact_full','hs_direct_datum'},
            'uniform':{'exact_needed','exact_inputs','exact_supply','corner_inputs','LocalStep','PathTurn'},
            'four':{'exact_criterion','exact_inputs','exact_equalize','exact_select','hs_direct_datum'},
            'select':{'silence_example','exact_four','exact_full','hs_direct_datum'}
        }.items():
            seen=set()
            todo=[self.ns+'exact_'+name]
            while todo:
                k=todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(self.rows[k][3])
            self.assertFalse({k.split('.')[-1] for k in seen}&blocked,name)

    def test_criterion(self):
        def stmt(mod,key):
            src=(a.HERE/('RHExact'+mod+'.lean')).read_text()
            return src.split('theorem exact_'+key+' ',1)[1].split(' :=',1)[0]
        rule=stmt('Criterion','criterion').split(' ↔\n    ',1)[1]
        self.assertIn('(h : '+rule+')',stmt('Inputs','inputs'))
        self.assertIn('(h : '+rule+')',stmt('Inputs','supply'))
        self.assertIn(rule,stmt('Needed','needed'))
        self.assertIn(rule,stmt('Criterion','equiv'))
        self.assertIn('Q e e ∧ (∃ x y, ¬ Q x y)',rule)
        self.assertIn('∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v',rule)
        self.assertIn('∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l',rule)
        self.assertIn('∀ f d,',rule)
        self.assertEqual(rule.count('CrossReading'),4)
        for term in ('∃ f','∃ d','Q f f','Q d d','Origin','ContactPath','EchoContact','LocalStep','PathTurn',
                     'hs_pair_order','∀ a b, ¬ Contact.A','∀ k x, ∃ a','∃ K L','rax_solution'):
            self.assertNotIn(term,rule)

    def test_independent_profiles(self):
        for name in ('order','geometry','exception','inputs','four','full','select','exists'):
            rs=self.rows.copy()
            key=self.ns+'exact_'+name
            rs[key]=list(rs[key])
            rs[key][3]=[]
            with self.assertRaises(ValueError):
                self.check_graph(rows=rs)


def finite(rows):
    """Evaluate (4), (5), point paths, exact changes and cells by sets."""
    n=len(rows)
    pts=range(n)
    axes=[{x for x in pts if rows[x]==r or not rows[x]&r} for r in rows]
    directions=[{k for k in pts if x in axes[k]} for x in pts]
    reads=[[rows[x]&axis for x in pts] for axis in axes]
    def equalize(x,y):
        tests={k for k in pts if reads[k][x]==reads[k][y]}
        return any(rows[k] and (rows[x]==rows[y] or tests<=axes[k]) for k in tests)
    def intersects(e,a,x,u):
        return u in axes[x] and any(axes[t] & rows[a] & rows[u] for t in rows[e]&rows[x])
    shared={(e,a):{(x,u) for x,u in product(pts,repeat=2) if intersects(e,a,x,u)}
            for e,a in product(pts,repeat=2)}
    paths={}
    for ea,mid in shared.items():
        steps=set().union(*(shared[z] for z in mid))
        paths[ea]=[{u for u in pts if directions[x]==directions[u] and
                    ((not rows[x] and not rows[u]) or (x,u) in steps)} for x in pts]
    def match(a,x,t,u,s):
        return all((t in rows[i])==(s in rows[j]) for b in pts if b in paths[a,b][a]
                   for i in paths[a,b][x] for j in paths[a,b][u])
    def exact(a,v):
        path=paths[a,v]
        return all(path) and all(any(directions[t]<=directions[s] and
            all(match(a,x,t,u,s) for x in pts for u in path[x]) for s in pts) for t in pts)
    changes={(a,v) for a,v in paths if exact(a,v)}
    def back(k,x,v):
        return (reads[k][x]==reads[k][v] and ((x in rows[k])==(k in rows[v])) and
            (not rows[v] or all(any((a,v) in changes and v in axes[a] and a in paths[a,v][y]
             for a in pts) for y in axes[k] if rows[y])))
    positive=all(any(back(k,x,v) for v in pts) for k in pts for x in rows[k])
    cells=all(any(back(k,x,v) for v in pts) for k in pts if rows[k] for x in pts)
    project=all(any(reads[k][x]==reads[k][v] for v in axes[k]) for k,x in paths)
    eq=all(equalize(x,y) for x,y in paths)
    return axes,reads,paths,changes,positive,cells,project,eq


class SmallTables(unittest.TestCase):
    def test_enumeration(self):
        # Finite regressions for positive return, projection and geometry.
        for n,symmetric in [(3,False),(4,True)]:
            pts=range(n)
            pairs=list(combinations_with_replacement(pts,2) if symmetric else product(pts,repeat=2))
            count=0
            for mask in range(1<<len(pairs)):
                rows=[set() for _ in pts]
                for i,(k,t) in enumerate(pairs):
                    if mask>>i & 1:
                        rows[k].add(t)
                        if symmetric:
                            rows[t].add(k)
                axes,reads,paths,changes,positive,cells,project,eq=finite(rows)
                self.assertEqual(cells, positive and project)
                if not positive:
                    continue
                self.assertTrue(all(k in rows[t] for k in pts for t in rows[k]))
                for e in pts:
                    if e not in rows[e]:
                        continue
                    for i,j in product(pts,repeat=2):
                        if i in paths[e,i][e] and j in paths[e,j][e]:
                            self.assertTrue(all(rows[u]==rows[v]
                                for u in paths[e,i][j] for v in paths[e,j][i]))
                if not (cells and eq and any(rows) and any(len(r)<n for r in rows)):
                    continue
                count+=1
                self.assertIn(set(),rows)
                for e in pts:
                    if rows[e]:
                        perp={x for x in pts if not rows[x]&axes[e]}
                        self.assertTrue(any(rows[f] and axes[f]==perp for f in pts))
            self.assertEqual(count,0)

    def test_four_rows(self):
        for n in (4,8):
            pts=range(n)
            rows=[{y for y in pts if x&y&3} for x in pts]
            axes,reads,paths,changes,positive,cells,project,eq=finite(rows)
            self.assertTrue(positive and cells and project and not eq)
            self.assertTrue(all((k,k) in changes for k in pts if rows[k]))
            o,e,f,d=range(4)
            self.assertNotEqual(rows[e],rows[d])
            self.assertNotIn(d,axes[e])
            for k in (e,d):
                self.assertEqual(reads[k][e],reads[k][d])
            def reading(k):
                return {(a,b,c) for t in axes[f] for x in pts for a,b,c in product(axes[e],repeat=3)
                    if reads[k][t]==reads[k][b] and reads[e][x]==reads[e][a] and
                       reads[f][x]==reads[f][t] and reads[k][x]==reads[k][c]}
            for k in rows[e]:
                for i,b,z in reading(k):
                    for j,t,u in reading(d):
                        if j==e and t==i:
                            for a,h,v in reading(k):
                                if a==u and h==b:
                                    self.assertIn((e,z,v),reading(d))

    def test_full(self):
        for n in (1,2,4):
            self.assertTrue(all(finite([set(range(n)) for _ in range(n)])[4:]))


if __name__=='__main__':
    unittest.main()
