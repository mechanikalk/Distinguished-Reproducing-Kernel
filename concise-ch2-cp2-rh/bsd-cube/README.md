# An ordered cube of rational points

The [prime cube](../bsd-block/README.md#extending-the-prime-cube) describes how an arithmetic function changes under multiplication by primes. Can the independent choices themselves supply a cube? [bcu_return](BCuReturn.lean) gives one from the line rule and connects it to the original divisor passes. [BUBSD](../bsd-general/BUClaim.lean) remains open.

The [previous test](../bsd-spacing/README.md#what-the-marks-determine) counts distinct abscissas. One free enlargement can supply arbitrarily many of them. Here each new choice acts on **every previously generated corner**. We keep both coordinates. The resulting count, the ability to replace a chosen point, and the prime readings are consequences of that action.

## One free step

Write $C$ for the family of abscissas already generated. The [ordered choices](../bsd-removal/BVPick.lean) retain one rational point at each step of the original [line closure](../bsd-general/BULine.lean). Suppose the next one is $P=(x,b)$ with $x$ free over $C$. For each old corner $R=(u,v)$ draw the line through $(x,-b)$ and $R$. The new corner is its third intersection
$$
m=\frac{v+b}{u-x},\qquad z=m^2-x-u,\qquad t=m(z-x)-b.
$$
The denominator is nonzero because $u\in C$ and $x\notin C$. [The secant proof](BCuSecant.lean) subtracts the two original cubic readings. With $y=-b$ one obtains $m(v+y)=u^2+xu+x^2+A$. Replacing $u$ by $z$ changes the right side by $(z-u)(x+u+z)$, exactly the change required for the third point. This argument needs no associative group law.

Two different recoveries matter.

1. **Recovering the family.** The [same line](BCuLine.lean) gives $z\in C[x]$ and $x\in C[z]$. Thus $z\notin C$ and $C[z]=C[x]$ pointwise. By [replacement](BCuSpan.lean) $z$ is also free over $C$. [bcu_swap](BCuSwap.lean) carries this replacement through every later choice. Each signed affine corner can occur as a member of a full independent selection of the same depth reaching the same final family.
2. **Recovering the input point.** If $z\ne x$, the output and $(x,y)$ recover the line and then $R$. If $z=x$ the calculation gives $2ym=3x^2+A$. A blank ordinate would imply $A=-3x^2$ and $B=2x^3$, hence a [blank mask](BCuSmooth.lean). On all equations in the target the slope is therefore unique. In this case $t=y=-b\ne b$, so the returned point is distinct from the singleton $P$. [bcu_recover](BCuRecover.lean) covers both cases.

[BCuCorners](BCuDouble.lean) records this recursion on actual marked choices. It contains no size condition. The prescription starts empty, retains all old points, appends $P$, then appends the images of all old points. These three parts are disjoint, and the last part is a full copy by [injectivity](BCuLift.lean). If $i$ was the length, the new length is $i+1+i$. Hence [bcu_count](BCuCount.lean) gives $2^s-1$ distinct signed rational pairs after $s$ choices, or $2^s$ vertices including the empty choice. The internal equality uses row agreement and the recovered power relation. No independence of the ordering, commutation of distinct translations, or converse from cardinality is assumed.

## The same cube in the growth test

Fix the rational corners first. The [cell count](BCuLoss.lean) separates full pairs, including opposite signs, outside one finite set of primes. Let $c_p$ count the remaining affine hits after deleting the corners and $N_p$ be the original projective count. The empty choice accounts for the point at infinity in the count. At every retained prime
$$
N_p=c_p+2^s,\qquad a_p=p+1-c_p-2^s.
$$
[BCuTrace](BCuTrace.lean) reads $a_p$ using the remaining cells and the number of vertices. It does not read $N_p$ or the old coefficient. The [joint theorem](BCuJoint.lean) does two comparisons.

* Enlarge the original nonzero mask $h$ by the one exception multiplier $t$. The original coefficient at mask $th$ supplies the unit and all the [prime edges](../bsd-block/BBUnique.lean) for these traces. Every total, single-valued whole reading with that unit and those edges agrees at every positive input. By [finite omission](../bsd-omission/BEFinite.lean) its fading test at **every** depth agrees with that of the original coefficient at mask $h$.
* Keep the original mask unchanged. For any divisor layer $G_j$ its [return weight](../bsd-affine/BLPrime.lean) satisfies $W_j(p)+j+1=c_p+2^s$. If $M_j$ is its actual double running total, $S_j$ is the intermediate part of [the same spacing sum](../bsd-affine/BLCut.lean), and $J$ is the double running total of the indices, [bcu_balance](BCuBalance.lean) gives
  $$
  M_j(p)+S_j(p)+c_p+2^s=J(p)+j+1.
  $$
  If the original coefficient fades at a positive depth, these equalities can be read on a prime where every earlier layer has a negative reading at some positive power. Such a prime can avoid any prescribed finite set. The exponent may depend on the layer.

At $j=s$ the weight includes $2^s-1-s$ corners beyond the chosen points. The equality still has $S_s(p)$ in it. The [last spacing alone](../bsd-block/README.md#why-the-endpoint-is-small) is negligible on the square scale. The open step is to prove cancellation through the intermediate spacings at **all sufficiently large indices** precisely up to the depth of the independent choices. In particular an assertion that the two readings share a rank would already supply the missing implication.

## Finite checks and limits

The [independent arithmetic checks](readings.py) use the ordered points $(-1,4),(3,4),(1,2)$ on $y^2=x^3-7x+10$. They give the seven pairs
$$
(-1,4),\ (3,4),\ (2,-2),\ (1,2),\ (9,-26),\ (5,10),\ (-3,-2).
$$

| Prime | Affine hits | Distinct marked cells | Remaining hits | $G_3(p)$ |
| --- | ---: | ---: | ---: | ---: |
| 7 | 12 | 7 | 5 | −2 |
| 5 | 9 | 5 | 4 | −1 |

At seven, $-2+5+7=7+3$. At five the marked pairs collide despite good reduction. The prime must be excluded from that seven-cell calculation. The fourth point $(-2,4)$ has a new abscissa, yet its opposite lies on the line through $(1,2)$ and $(5,10)$. The fifteen entries after this choice have only eleven distinct values.

The tests also cover rational denominators, repeated abscissas and a singular cusp. None of the finite examples is used as a rank premise.

## Why a full cube alone cannot certify the choices

[BCuControl](BCuControl.lean) tests the converse inside Lean on the nonsingular curve $y^2=x^3-x$. Start with $(0,0)$ and then take $(1,0)$. The first point closes only to itself by [bu_torsion](../bsd-general/BUZero.lean). Thus the second abscissa really is outside the first span, yet the first point fails the freedom test. The horizontal line produces $(-1,0)$, giving three distinct affine corners, or four including the empty choice.

The original [doubling rule](BCuDouble.lean) and the whole [arithmetic conclusion](BCuOutput.lean) hold for this list. That includes the exact balance for the totals and the comparison of fading at every depth after the finite omissions. The proof supplies no assertion of fading at depth two. It rules out inferring that these particular choices were free from a full count and the comparison identities. It gives no upper bound on the number of independent choices elsewhere on the curve.

## Verification

Run from the parent directory.

~~~sh
python3 -B bsd-cube/check_cube.py --build
python3 -B bsd-cube/check_cube.py --replay
python3 -B bsd-cube/check_cube.py --inventory
python3 -B bsd-cube/test_cube.py -v
~~~

The [fresh replay](../verification/bsd-cube/replay.txt#L4237) rebuilt 963 source modules, including the 19 here. The memory guard discarded and retried 16 object files. All 51 new theorems and 16 definitions reported no axioms. The checker matched the three input domains of [bcu_return](BCuReturn.lean) against the locked theorem and rejected a deliberately corrupted proof.

The [inventory](../verification/bsd-cube/summary.json) records 5,877 declarations and 4,692 theorems in the general proof. It uses neither Lean natural numbers nor the concrete field model. It inherits 82 host declarations, 14 project primitives and 13 generated recursors. Lean supplies types, propositions, binding, predicate quantification, reduction and kernel checking. With the [closed model](BCuModel.lean) supplied by `polar_closed`, the empty-kernel replay checked 9,129 declarations including 7,133 theorems.

The [five evidence tests](test_cube.py), [seven finite checks](readings.py) and 517 inherited regression tests passed.

