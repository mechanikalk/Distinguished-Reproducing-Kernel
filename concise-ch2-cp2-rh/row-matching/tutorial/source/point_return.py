"""Test the point-recognition consequence separately from the two returns."""
from return_persistence import BASE, E, O, F, J, P, add, extensions, test
from seed_return import code, directions, second_return


def recognize(q):
    # PointReturn Q x k = Contact.A Q k x and Contact.Agree Q k x k
    axes = directions(q)
    return tuple(frozenset(k for k, axis in enumerate(axes)
                           if x in axis and (q[x] & axis) == (q[k] & axis))
                 for x in range(len(q)))


def show(q):
    first = recognize(q)
    second = recognize(first)
    print(" -> ".join(code(t, range(len(t))) for t in (q,first,second)))


def main():
    one = (frozenset({0}),)
    two = add(one,set())
    five = add(BASE,{J})
    for q in (one,two,BASE,five):
        show(q)
    assert recognize(one)==one
    assert recognize(two)!=two and recognize(recognize(two))==recognize(two)
    assert J in recognize(BASE)[O] and J not in recognize(recognize(BASE))[O]
    candidates = list(extensions(5))
    stable = [q for q in candidates if recognize(recognize(q))==recognize(q)]
    assert len(candidates)==16 and stable==[five]
    assert five[P]==frozenset({J}) and five[J]==frozenset({E,F,P})
    axes,_,failures = test(five)
    assert second_return(five,axes) and (O,O,E) in failures
    print('Of 16 one-name additions, only P touching J alone stabilizes point recognition.')
    print('The first return still gives a false yes at (O,E) starting at O.')


if __name__=='__main__':
    main()
