"""Validate the fully expanded first-order formulas and compare the input to its parent."""
import json
from collections import Counter

ROOTS = {"ptl_sentence":[2,0],
         "ptl_cells":[3,0],
         "ptl_table":[3,0],
         "ptl_sum":[2,4],
         "ptl_scale":[2,4],
         "ptl_plus":[2,4],
         "ptl_times":[2,4],
         "ptl_minus":[2,4],
         "ptl_inverse":[2,3],
         "ptl_star":[2,3],
         "ptl_pair":[2,4],
         "ptl_positive":[2,4],
         "ptl_negative":[2,4],
         "ptl_cube":[2,3],
         "ptl_compact":[2,4],
         "ptl_hyperbolic":[2,4],
         "ptl_cpq":[2,4],
         "ptl_cps":[2,4],
         "ptl_chq":[2,4],
         "ptl_chs":[2,4],
         "ptl_bit":[2,2],
         "ptl_both":[2,4],
         "ptl_either":[2,4],
         "ptl_not":[2,3],
         "ptl_implies":[2,4]}

def check(data,parent):
    if type(data) is not list or [d[0] for d in data]!=list(ROOTS):
        raise ValueError('formula order or list differs')
    if data[0][2]!=json.loads(parent):
        raise ValueError('standalone sentence differs from its predecessor')
    results={}
    for name,arity,tree in data:
        width,points=ROOTS[name]
        if type(arity) is not int or arity!=points:
            raise ValueError(name+' input arity')
        relation='Q' if width==2 else 'K'
        stats=Counter()
        def parse(t,depth):
            if type(t) is not list or not t:
                raise ValueError('invalid tree node')
            k,*args=t
            stats[k]+=1
            if k in (relation,'='):
                if len(args)!=(width if k==relation else 2) or any(
                        type(i) is not int or not 0<=i<depth for i in args):
                    raise ValueError('out of scope variable or wrong arity')
                return depth
            if len(args)!={'And':2,'Or':2,'Iff':2,'imp':2,'not':1,'all':1,'ex':1,'false':0}[k]:
                raise ValueError('logical node arity')
            return max([depth]+[parse(a,depth+int(k in ('ex','all'))) for a in args])
        rank=parse(tree,arity)-arity
        if not stats[relation]:
            raise ValueError('no comparison')
        results[name]=dict(nodes=sum(stats.values()),quantifier_rank=rank,
            input=relation,parameters=arity,counts=dict(stats))
    return results
