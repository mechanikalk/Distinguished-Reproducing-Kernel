"""Test the original 27 contributions, core tree translation and two row circuits."""
import ast
from collections import Counter
from itertools import product
import re
from face_check import Face
from finite_check import need, lit, plus, eq, both, free, supported, weight, cut, finite, produce, infer
from prepare import HERE


def arithmetic():
    src=(HERE/'CubicData.lean').read_text()
    def read(name):
        text=re.search(r'^def '+name+r' : .*?:=\s*(\[.*?\])',src,re.M|re.S)
        return ast.literal_eval(text[1])
    linear=read('linear')
    data=read('table')
    table=dict(data)
    rows=[(x,y) for y in range(4) for x in range(4)]
    full=[(a+c+e,b+d+f) for (a,b),(c,d),(e,f) in product(linear,repeat=3)]
    need(linear==[(0,0),(1,0),(0,1)] and len(full)==27,'linear factors')
    need(len(data)==len(table)==10 and set(table)<=set(rows),'support')
    need(Counter(full)==table and table[1,1]==6,'coefficient computation')
    return full,table,rows


def problem(full,table,rows):
    # The base case uses reflexivity in the historical proof.
    phi=eq(lit(0),lit(0))
    p=('base',('eq',('refl',lit(0))))
    for e in reversed(rows):
        a=lit(0)
        for b in reversed(full):
            a=plus(lit(int(b==e)),a)
        target=lit(table.get(e,0))
        phi=both(eq(a,target),phi)
        p=('conj',('base',('eq',('closed',a,target))),p)
    return phi,p


def circuit(face,phi,alias):
    tag,a,b=phi
    if tag=='equal':
        x=face.term(a,{},alias)
        y=face.term(b,{},1-alias)
        return face.names[int(face.same(x,y))][alias]
    need(tag=='conj','unrecognized connective')
    return face.times(circuit(face,a,1-alias),circuit(face,b,alias),alias)


def run():
    full,table,rows=arithmetic()
    faces=[Face(1),Face(-1)]
    need(faces[0].profile[faces[0].names[1][0]]!=faces[1].profile[faces[1].names[1][0]],'sign')
    original,tree=problem(full,table,rows)
    tests=0
    for change in [None]+rows:
        t=table.copy()
        if change:
            t[change]=5 if change==(1,1) else t.get(change,0)+1
        phi,p=problem(full,t,rows)
        good=change is None
        need(supported(phi) and not free(phi) and cut(phi,0)==phi,'scope')
        need((infer(p)==phi)==good and weight(p)==0,'historical tree')
        need((infer(tree)==phi)==good and (p==tree)==good,'retargeted tree')
        need(finite(cut(phi,0),{})==good,'threshold at zero')
        generated=produce(phi,0)
        need((generated is not None)==good,'generated proof decision')
        if good:
            need(infer(generated)==original and generated!=p and weight(generated)==0,
                 'distinct proofs of equal minimum weight')
        else:
            need(infer(p) is None,'bad calculation inferred another formula')
        for face in faces:
            for alias in (0,1):
                z=circuit(face,phi,alias)
                need(face.same(z,face.names[int(good)][1-alias]),'wrong bit')
                need(face.holds(phi,{},alias,0)==good,'semantic mismatch')
                tests+=1
    print('27 products, 16 equations, two different accepted trees of weight zero.')
    print('All 16 individual coefficient mutations rejected, including 6 changed to 5.')
    print(tests,'signed circuit results agree with direct row semantics.')


if __name__=='__main__':
    run()
