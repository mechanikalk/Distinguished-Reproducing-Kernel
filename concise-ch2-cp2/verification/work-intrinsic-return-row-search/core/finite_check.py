"""Finite tests of the draft witness-cap equivalence. Uses no Lean process.

Small native terms and formulas are tuples. An independent procedure searches
for trace constructors without changing the goal formula. The numerical evaluator
instead inserts guards and evaluates the resulting finite formula. Neither proves
a bound for an unrestricted semantic truth claim.
"""
from itertools import product
from fractions import Fraction

def need(ok,reason):
    if not ok:
        raise ValueError(reason)

def lit(n):return ('lit',n)
def ref(i):return ('ref',i)
def plus(a,b):return ('plus',a,b)
def times(a,b):return ('times',a,b)
def eq(a,b):return ('equal',a,b)
def ex(i,f):return ('exists',i,f)
def neg(f):return ('neg',f)
def both(a,b):return ('conj',a,b)
def either(a,b):return ('disj',a,b)
def less(k,a,b):return ex(k,eq(plus(plus(a,ref(k)),lit(1)),b))
def bounded(i,k,b,f):return neg(ex(i,both(neg(less(k,b,ref(i))),neg(f))))

def refs(t):
    match t:
        case ('ref',i):return {i}
        case ('lit',_):return set()
        case (_,a,b):return refs(a)|refs(b)
    raise ValueError(t)

def free(f):
    match f:
        case ('equal',a,b):return refs(a)|refs(b)
        case ('exists',i,g):return free(g)-{i}
        case ('neg',g):return free(g)
        case (_,g,h):return free(g)|free(h)
    raise ValueError(f)

def supported(f):
    match f:
        case ('equal',_,_)|('neg',('equal',_,_)):return True
        case ('conj'|'disj',g,h):return supported(g) and supported(h)
        case ('exists',_,g):return supported(g)
        case ('neg',('exists',k,('equal',('plus',('plus',a,('ref',r)),('lit',1)),b))):
            return r==k and k not in refs(a)|refs(b)
        case ('neg',('exists',i,('conj',('neg',('exists',k,('equal',('plus',('plus',b,('ref',r)),('lit',1)),('ref',s)))),('neg',g)))):
            return r==k and s==i and i!=k and not ({i,k}&refs(b)) and supported(g)
    return False

def sub(t,i,v):
    tag=t[0]
    if tag=='ref':return v if i==t[1] else t
    if tag=='lit':return t
    if tag=='exists':return t if i==t[1] else ex(t[1],sub(t[2],i,v))
    return (tag,*(sub(a,i,v) for a in t[1:]))

def val(t,env):
    match t:
        case ('lit',n):return n
        case ('ref',i):return env[i]
        case ('plus',a,b):return val(a,env)+val(b,env)
        case ('times',a,b):return val(a,env)*val(b,env)
    raise ValueError(t)

def cut(f,B):
    match f:
        case ('conj'|'disj',g,h):return f[0],cut(g,B),cut(h,B)
        case ('exists',i,g):return ex(i,both(neg(less(i+1,lit(B),ref(i))),cut(g,B)))
        case ('neg',('exists',i,('conj',guard,('neg',g)))):
            return neg(ex(i,both(guard,neg(cut(g,B)))))
    return f

def finite(f,env):
    match f:
        case ('equal',a,b):return val(a,env)==val(b,env)
        case ('conj',g,h):return finite(g,env) and finite(h,env)
        case ('disj',g,h):return finite(g,env) or finite(h,env)
        case ('exists',i,('conj',('neg',('exists',_,('equal',('plus',('plus',b,_),_),_))),_) as g):
            return any(finite(g,env|{i:n}) for n in range(val(b,env)+1))
        case ('neg',('equal',a,b)):return val(a,env)!=val(b,env)
        case ('neg',('exists',_,('equal',('plus',('plus',a,_),_),b))):
            return val(b,env)<=val(a,env)
        case ('neg',('exists',i,('conj',('neg',('exists',_,('equal',('plus',('plus',b,_),_),_))),('neg',g)))):
            return all(finite(g,env|{i:n}) for n in range(val(b,env)+1))
    raise ValueError('outside the closed finite fragment')

def produce(f,B):
    """Search directly in the supported formula. Generate the seven trace shapes."""
    match f:
        case ('equal',a,b):
            if val(a,{})==val(b,{}):return 'base',('eq',('closed',a,b))
        case ('neg',('equal',a,b)):
            if val(a,{})!=val(b,{}):return 'base',('neqClosed',a,b)
        case ('neg',('exists',k,('equal',('plus',('plus',a,_),_),b))):
            if val(a,{})>=val(b,{}):return 'closedNotLess',k,a,b
        case ('conj',g,h):
            p=produce(g,B)
            if p and (q:=produce(h,B)):return 'conj',p,q
        case ('disj',g,h):
            if p:=produce(g,B):return 'disjLeft',p,h
            if q:=produce(h,B):return 'disjRight',g,q
        case ('exists',i,g):
            for n in range(B+1):
                if p:=produce(sub(g,i,lit(n)),B):return 'existsIntro',i,n,g,p
        case ('neg',('exists',i,('conj',('neg',('exists',k,('equal',('plus',('plus',b,_),_),_))),('neg',g)))):
            children=[]
            for n in range(val(b,{})+1):
                p=produce(sub(g,i,lit(n)),B)
                if not p:return None
                children.append(p)
            return 'bounded',i,k,b,g,tuple(children)
    return None

def infer(p,leaf=False):
    """Independent conclusion reconstruction for the constructors exercised here."""
    match p:
        case ('base',q) if not leaf:return infer(q,True)
        case ('eq',('refl',a)) if leaf:return eq(a,a)
        case ('eq',('closed',a,b)) if leaf:
            if not (refs(a)|refs(b)) and val(a,{})==val(b,{}):return eq(a,b)
        case ('neqClosed',a,b) if leaf:
            if not (refs(a)|refs(b)) and val(a,{})!=val(b,{}):return neg(eq(a,b))
        case ('closedNotLess',k,a,b) if not leaf:
            if not (refs(a)|refs(b)) and val(b,{})<=val(a,{}):return neg(less(k,a,b))
        case ('conj',a,b):
            g,h=infer(a,leaf),infer(b,leaf)
            if g and h:return both(g,h)
        case ('disjLeft',q,h):
            if g:=infer(q,leaf):return either(g,h)
        case ('disjRight',g,q):
            if h:=infer(q,leaf):return either(g,h)
        case ('existsIntro',i,n,g,q):
            if infer(q,leaf)==sub(g,i,lit(n)):return ex(i,g)
        case ('allIntro',i,q) if leaf:
            if g:=infer(q,True):return neg(ex(i,neg(g)))
        case ('bounded',i,k,b,g,children) if not leaf:
            if i==k or refs(b) or len(children)!=val(b,{})+1:return None
            if all(infer(q)==sub(g,i,lit(n)) for n,q in enumerate(children)):
                return bounded(i,k,b,g)
    return None

def weight(p):
    match p:
        case ('base',q)|('disjLeft',q,_)|('disjRight',_,q)|('allIntro',_,q):return weight(q)
        case ('conj',p,q):return max(weight(p),weight(q))
        case ('existsIntro',_,n,_,q):return max(n,weight(q))
        case ('bounded',_,_,_,_,children):return max(map(weight,children),default=0)
        case ('eq',_)|('neqClosed',_,_)|('closedNotLess',_,_,_):return 0
    raise ValueError(p)

def formulas():
    a,b=ref(0),ref(1)
    rows=[eq(a,lit(0)),neg(eq(a,lit(2))),neg(less(3,a,lit(1))),
          ex(1,eq(b,a)),ex(1,eq(b,plus(a,lit(2)))),ex(1,eq(times(b,b),a)),
          ex(1,eq(plus(b,a),lit(3))),ex(0,eq(a,lit(2))),
          bounded(1,3,a,ex(2,eq(ref(2),plus(a,b))))]
    for g,h in product(rows,repeat=2):
        for body in [both(g,h),either(g,h)]:
            yield ex(0,body)
            yield bounded(0,1,lit(0),body)
            yield bounded(0,3,lit(2),body)
    yield bounded(0,1,lit(4),eq(a,a))
    yield bounded(0,4,lit(3),ex(1,eq(b,plus(times(lit(2),a),lit(1)))))
    yield either(ex(0,eq(a,lit(6))),ex(1,eq(b,lit(1))))
    yield ex(0,both(eq(a,lit(2)),bounded(1,3,a,ex(2,eq(ref(2),plus(a,b))))))

def turn(bits,n):
    # Follow the recursion of scSeek, independently of the first-hit oracle.
    i=0
    for k in range(n+1):
        if not bits[i]: i=k+1
    return i

def motion(depth=12):
    returns=0
    for code in range(1<<depth):
        bits=[bool(code & (1<<i)) for i in range(depth)]
        first=next((i for i,b in enumerate(bits) if b),depth)
        f=[turn(bits,i) for i in range(depth)]
        for j,m in enumerate(f):
            need(m==min(first,j+1),'wrong motion')
            need((m==j)==(first==j),'fixed point')
            need((m<=j)==any(bits[:j+1]),'prefix crossing')
            if first==depth:continue
            x=j
            for _ in range(first+1):
                x=f[x]
            need(x==first and f[x]==x,'failed convergence')
            returns+=1
    print(1<<depth,'binary prefixes,',returns,'starts converged on nonempty prefixes')
    print('Every tested stage advanced on the zero prefix.')

def check_sub():
    # Exercise free registers, successor shadowing and a bound depending
    # on the register substituted. A closed test alone cannot check this.
    fs=[ex(0,eq(ref(0),ref(1))),ex(1,eq(ref(0),ref(1))),
        bounded(0,3,ref(2),ex(1,eq(plus(ref(0),ref(2)),ref(1)))),
        neg(less(2,ref(0),ref(1))),bounded(1,2,ref(0),eq(ref(1),ref(0))),
        ex(1,bounded(0,3,ref(1),ex(0,eq(ref(0),ref(1)))))]
    ct=0
    for f,i,n,B in product(fs,range(4),range(4),range(5)):
        g=sub(f,i,lit(n))
        need(supported(f) and supported(g),'substitution changed support')
        need(cut(g,B)==sub(cut(f,B),i,lit(n)),'substitution and cut')
        env={0:2,1:1,2:3,3:4}
        need(finite(cut(g,B),env)==finite(cut(f,B),env|{i:n}),'register substitution')
        ct+=1
    print(ct,'substitution cases passed')

def run():
    motion()
    check_sub()
    tests=accepted=0
    for i,f in enumerate(formulas()):
        need(supported(f) and not free(f),('scope',i))
        first=None
        bits=[]
        for n in range(9):
            capped=cut(f,n)
            need(not free(capped) and supported(capped),('changed scope',i,n))
            t=finite(capped,{})
            need(t==finite(capped,{0:100,1:101,2:102,3:103}),('environment',i,n))
            bits.append(t)
            p=produce(f,n)
            need(t==(p is not None),('disagree',i,n))
            if t:
                if first is None:first=n
                need(infer(p)==f and first<=weight(p)<=n,('conclusion or budget',i,n))
                accepted+=1
            else:need(first is None,('lost success',i,n))
            m=turn(bits,n)
            need((m<=n)==t,'formula motion')
            if t:
                q=produce(f,m)
                need(m==first and turn(bits,m)==m and weight(q)==m and infer(q)==f,'minimum proof')
            e=1-Fraction(1,4**(n+1))
            value=3*e if t else e
            need((value>1)==(p is not None),('crossing',i,n))
            tests+=1
    print(i+1,'closed supported formulas,',tests,'finite stages,',accepted,'successful reconstructions')
    f=bounded(0,4,lit(3),ex(1,eq(ref(1),plus(times(lit(2),ref(0)),lit(1)))))
    p=produce(f,7)
    children=p[-1]
    need(weight(p)==7 and not produce(f,6) and infer(p)==f,'example')
    for damaged in [children[:-1],children+children[:1],children[::-1],children[:3]+children[:1]]:
        need(infer(p[:-1]+(damaged,)) is None,'accepted damaged children')
    wrong=children[-1][:2]+(6,)+children[-1][3:]
    need(infer(wrong) is None,'accepted wrong witness')
    need(infer(('bounded',0,0,*p[3:])) is None,'invalid auxiliary register')
    nested=('base',('existsIntro',0,5,eq(ref(0),lit(5)),('eq',('closed',lit(5),lit(5)))))
    g=infer(nested)
    need(weight(nested)==5 and g==ex(0,eq(ref(0),lit(5))) and
         finite(cut(g,5),{}) and not finite(cut(g,4),{}),'base proof weight')
    a=ex(0,eq(ref(0),lit(7)))
    alt=either(a,ex(1,eq(ref(1),lit(1))))
    need(weight(produce(alt,1))==1 and weight(produce(alt,7))==7,'minimum versus arbitrary proof')
    print('Example witnesses',list(map(weight,children)),'and minimum',weight(p))
    print('Six malformed proofs rejected. Nested leaf and nonminimal witness cases passed.')

if __name__=='__main__':
    run()
