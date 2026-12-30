# Which motions leave the cubic sections unchanged?

The [entry theorem](ParticleCenterReturn.lean) starts with the one
positive entry and the two equalities in [polar_select](../../polarization/RHPolarSelection.lean#L46).
It constructs witnesses at every admitted unit. The [closed instance](ParticleCenterModel.lean)
exhibits the same conclusion on an inhabited example. Equalities of
values below mean agreement of rows. Equality of actions or sections
means equivalence of their entire graphs.

## A common phase forced by two cubic readings

Write $A$ for the linear reading against the unit and $B$ for its
perpendicular companion. The [composition proof](../composition/README.md)
gives an input where both and all their products through degree three
read one. Neither a subgroup nor a list of phases is supplied.

Take an arbitrary action preserving the compact table. The following
tests give exactly the same actions.

1. Both $A^3$ and $A^2B$ are unchanged at every point.
2. Every cubic section is unchanged at every point.
3. The action multiplies all points by a common scalar $s$ with $s^3=1$.

To see [why the first test works](ParticleCenterForce.lean), the zero line
of $A^3$ is the zero line of $A$. At the first frame vector, $A^3$
is nonzero and $A^2B$ is zero, so $B$ must still vanish after moving
that vector. Pulling back the two readings now gives separate
[unit gains](ParticleCenterAxis.lean) $\alpha,\beta$. At the common
unit input the tests become

$$
\alpha^3=1,\qquad \beta\alpha^2=1.
$$

Cancellation gives $\beta=\alpha$. The two readings resolve the
whole pairing, so these gains fix the action on every point.
[Conversely](ParticleCenterActions.lean), each cube root has unit norm,
acts centrally on both kernel faces, and fixes every degree-three
section by homogeneity. No restriction to diagonal actions entered the
proof. The stabilizer fixes the sections pointwise, which is a stronger
test than preserving their span.

The [critical pair](../factors/README.md) has $a+b=ab=1$.
The [root calculation](ParticleCenterRoots.lean) derives exactly three
possibilities $1,\omega=a^2,\bar\omega=b^2$ by applying the existing
negative-unit cube test to $-s$. Their multiplication satisfies

$$
\omega^2=\bar\omega,\quad \bar\omega^2=\omega,\quad
\omega\bar\omega=1.
$$

They give three distinct images of each nonzero point. Reversing the
critical pair interchanges the two generators. The proof works for
either order. By the [decomposition into degrees](ParticleCenterFixed.lean),
a general section is fixed by either nonidentity generator exactly
when its linear and quadratic parts both vanish. The whole fixed
space consists of the constant and cubic parts.

## Comparing with the thirds

On the same [witnessed frame](ParticleCenterFrame.lean), the independently
obtained normalized quadratic readings are $-1/3,2/3,-1/3$ on
$A^2,AB,B^2$. The three values fail the additive test on the quadratics.
Using $A$ as the common probe gives two primitive readings on $A,B$.
The earlier composition proof constructs a reading extending those two
values and proves uniqueness on the attained positions.

Let $q$ be any such reading at degree $j$ and transverse index $i$.
The [offset](ParticleCenterOffset.lean) $c$ satisfying $q+c=i$ is
characterized by $3c=j$. Independently, the
[gain](ParticleCenterCharacter.lean) on **every nonzero homogeneous
section** of degree $j$ is $\omega^j$. The two calculations together
give the following table.

| Degree | Representatives in increasing order of $i$ | Additive readings $q$ | Gain |
|---|---|---|---|
| 0 | $1$ | $0$ | $1$ |
| 1 | $A,B$ | $-1/3,2/3$ | $\omega$ |
| 2 | $A^2,AB,B^2$ | $-2/3,1/3,4/3$ | $\bar\omega$ |
| 3 | $A^3,A^2B,AB^2,B^3$ | $-1,0,1,2$ | $1$ |

The phase detects the fractional part on these ten positions. Gain
$\omega$ is equivalent to $q+1/3=i$, gain $\bar\omega$ to
$q+2/3=i$, and invariance to $q=i$ or $q+1=i$. In particular both
primitive readings have the same phase. The phase alone cannot
distinguish their values or fix the choice of a measuring rule.
All ten positions have witnesses. The variable section in the gain
test must have a nonzero reading somewhere because the zero section
accepts every gain.

## What survives reordering

The [permutation proof](ParticleCenterOrder.lean) gives one pointwise
product graph for all six orders and both associations, including at
zero readings. Whenever a proposed intermediate and final section
belong to the span, the product test is equivalent to agreement with
that graph. The proof makes no blanket closure claim for products of
arbitrary degrees. For the displayed cubics the intermediate and
final sections are constructed.

## Interpretation and remaining questions

The two primitive readings are candidates for a quark analogy. Their
common order-three phase disappears on every triple product.
An orbit of three scalar multiples lies on one line. The three placements
of $B$ in $A^2B$ give the very same graph. Neither observation provides
three independent internal states of a constituent. In particular all
four displayed cubics pass the phase test, so it cannot explain a
preference for the two mixed cubics. Whether another recovered
relationship distinguishes independent states or singles out particular
composites remains open. Physical electric charge, color, spin,
binding and confinement have no identification here. There is no
particle list in the input.

## Verification

After the [composition checks](../composition/README.md#verification),
run the following in this separate copy.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/center/check_center.py
python3 -B particles/center/test_center.py
~~~

The only direct mathematical import outside this directory is
[ParticleCompositionReturn](../composition/ParticleCompositionReturn.lean).
The [checker](check_center.py) checks input and source locks, inventories,
required proof edges and exclusions. In particular the proof forcing
a common scalar from two cubics is independent of the critical pair
classification and additive reading. The [tests](test_center.py)
also examine exact finite examples, including axis swaps. The
classification over all actions is the Lean statement.

Use `--prepared` to rebuild the extension under the single-worker guard
and replay the transitive closures with matching prepared dependencies,
or `--replay` to rebuild the upstream particle modules too. The general
proof inherits Lean's type and predicate quantification and logic.
The closed example reaches host natural numbers through `polar_closed`.
The [guide](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) tracks these
remaining dependencies.

The [replay](../../verification/particle-center/replay.txt) rebuilt 11
modules against 591 prepared upstream modules. All 13 new theorems
reported empty axiom lists. The three binder domains matched
`polar_select`. The independent general replay without host natural
numbers or the field model checked 4,328 declarations including 3,637
theorems. The combined empty-kernel replay checked 7,603 declarations
and 6,101 entire theorem statements, and rejected a corrupted proof.
All eight package tests passed. The guard limited one worker to 9,536
MiB. The largest observed resident sample was 1,094,944 KiB. Two
samples were unavailable, and the guard retried the replay driver once.

The datum lock and its seven tests passed. Upstream checks covered
6,352 saved thermodynamics statements and 134 tests, plus the
composition archive and its eight tests. All 3,278 tracked files at
thermodynamics commit `64f7a1f61` and the four checked input and
critical-line sources at `4fe8bb34e` matched byte for byte. The
standalone thermodynamics package was checked from its saved inventory.
