"""Exercise the single-register body, generated-row order and return on both signs."""
from finite_check import (eq, lit, ref, ex, neg, less, both, sub, cut, supported, free,
                          formulas, finite, turn, produce, weight, infer, need)
from face_check import Face


def abstraction(phi,slot):
    match phi:
        case ('conj'|'disj',g,h):return phi[0],abstraction(g,slot),abstraction(h,slot)
        case ('exists',i,g):
            need(slot>i+1,'fresh register')
            return ex(i,both(neg(less(i+1,ref(slot),ref(i))),abstraction(g,slot)))
        case ('neg',('exists',i,('conj',guard,('neg',g)))):
            need(slot!=i,'shadowed cap')
            return neg(ex(i,both(guard,neg(abstraction(g,slot)))))
    return phi


def below(face,a,b):
    # On 0..8 all possible nonnegative differences already lie in the same interval.
    return any(face.same(face.plus(a,pair[0],1),b) for pair in face.names[:9])


def run():
    count=tests=steps=fixed=0
    faces=[Face(1),Face(-1)]
    slot=10
    for f in formulas():
        psi=abstraction(f,slot)
        need(supported(psi) and free(psi)<={slot},'scope')
        oracle=[]
        for n in range(9):
            cap=cut(f,n)
            need(sub(psi,slot,lit(n))==cap,'incorrect specialization')
            oracle.append(finite(cap,{}))
            count+=1
        for face in faces:
            for alias in (0,1):
                rows=[pair[alias] for pair in face.names[:9]]
                outputs=[pair[1-alias] for pair in face.names[:10]]
                hits=[face.holds(psi,{slot:x},1-alias,8) for x in rows]
                need(hits==oracle,'body disagrees with capped arithmetic')
                tests+=len(hits)
                for j,x in enumerate(rows):
                    matches=[]
                    for k,y in enumerate(outputs):
                        if hits[j]:
                            # Only a successful row no greater than this successful x
                            # can be least. Larger rows cannot change this decision.
                            applies=(k<=j and hits[k] and all(below(face,y,z)
                                     for z,t in zip(rows,hits) if t))
                        else:
                            applies=face.same(face.plus(x,face.names[1][alias],alias),y)
                        if applies:matches.append(k)
                        steps+=1
                    need(matches==[turn(oracle,j)],'non-unique or incorrect image')
                    if matches==[j]:
                        p=produce(f,j)
                        need(infer(p)==f and weight(p)==j and not any(oracle[:j]),'fixed point')
                        fixed+=1
    print(count,'exact formula specializations and',tests,'single-register row tests.')
    print(steps,'candidate transitions,',fixed,'fixed input cases including signs and aliases.')


if __name__=='__main__':
    run()
