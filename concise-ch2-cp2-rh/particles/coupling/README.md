# What survives before the two readings share a point?

[The public theorem](ParticleCouplingReturn.lean) begins with the
[locked input](../../polarization/RHPolarSelection.lean#L46). At every
admitted unit the conclusion supplies a frame, both kernel faces,
the two critical phases, the two measured fractions and a test on
two-input readings. A [closed example](ParticleCouplingModel.lean)
realizes the same conclusions. Values agree by row agreement.
Equality of readings means equivalence of their full graphs.

## The question

The earlier [permutation proof](../center/ParticleCenterOrder.lean)
found that rearranging three factors at the same point always produces
one product graph. The prior particle manuscript suggested asking
about multiplicities at a fixed weight. We can ask this before setting
the inputs equal, using what we already know about the factors.

For an arbitrary table $P(x,y)$ the [test](ParticleCouplingTest.lean)
asks the following.

* Each slice with one argument held fixed is in the compact column span.
* For each fixed $y$, the first slice vanishes at the origin and its
  pointwise square is again a section.
* Moving both inputs by any one table action invisible on **all**
  cubic sections preserves every value of $P$.

The first argument is the one where we test for a primitive factor.
Reversing the arguments reverses this convention. The proof examines
every table passing these tests. It does not assume a physical state
has two freely variable inputs. The measurements on one input remain
available by evaluating $P(x,x)$.

## Why the second argument has three coordinates

The [square calculation](../squares/ParticleSquareExact.lean) forces
the first argument to be linear. The [common frame](ParticleCouplingBasis.lean)
tracks the same products through the thermal count, the critical
motions and the cubic stabilizer. The latter consists exactly of
multiplication by $1,\omega,\omega^2$, where $\omega^3=1$ and the three
rows are distinct. Both generator choices give the result.

If $P(\omega x,\omega y)=P(x,y)$, the first argument already contributes
$\omega$. The second must contribute $\omega^2$.
[Comparing all four homogeneous parts](ParticleCouplingQuadratic.lean)
proves that a compact section has gain $\omega$ precisely when it
is linear, and gain $\omega^2$ precisely when it is quadratic. The
zero section satisfies both tests. No division by the output is needed.
The [converse](ParticleCouplingSelect.lean) holds for every table
linear in its first argument and quadratic in its second. Together
these implications classify the accepted tables without building a
quadratic order, a coordinate count or a factorization into the test.

Let $A,B$ be evaluation against the unit $e$ and its perpendicular
companion $f$. The [two and three probe theorem](ParticleCouplingThree.lean)
constructs a point $w=e+f$ where $A(w)=B(w)=1$. Every two scalar
readings at $e,f$ determine a unique linear section. Every three
at $e,f,w$ determine a unique quadratic section. All assignments occur.

For the first weight of $A$, [every accepted table with that weight](ParticleCouplingWeight.lean)
is uniquely $A(x)H(y)$, for an arbitrary quadratic section $H$.
The same holds for $B$. On the [measured frame](ParticleCouplingBasis.lean)
the common unit probe gives these first weights the additive readings
$-1/3$ and $2/3$, respectively. The proof keeps the obstruction to
assigning these values by direct addition on the three quadratics.
The [earlier result](../composition/README.md) explains the scope of
the unit probe. A first-argument reading is different from the
additive reading of the full product on the diagonal.

| First factor | Three independent second factors | Diagonal products | Additive readings on the diagonal |
|---|---|---|---|
| $A$ | $A^2,AB,B^2$ | $A^3,A^2B,AB^2$ | $-1,0,1$ |
| $B$ | $A^2,AB,B^2$ | $A^2B,AB^2,B^3$ | $0,1,2$ |

The quadratic family is a [minimal live invariant subspace](../sectors/README.md)
under all shared motions, addition and scalar multiplication.
No proper live linear subspace of it is preserved by all those
motions. The three monomials are frame-dependent representatives.
Their independent coordinates follow from the three probes, since
the readings of $aA^2+bAB+cB^2$ are $a,c,a+b+c$. There is no
assertion that a given shared motion fixes the first weight while
acting arbitrarily on the second argument.

## The diagonal and its lost information

The [expansion](ParticleCouplingSix.lean) and [construction](ParticleCouplingCross.lean)
prove that the complete answer without fixing a first weight is

$$
P(x,y)=A(x)H(y)+B(x)J(y),\qquad H=P(e,-),\quad J=P(f,-).
$$

The six readings on $\{e,f\}\times\{e,f,w\}$ can be set independently
and determine exactly one such table. Write the quadratic coefficient
rows of $H,J$ as $(a,i,j)$ and $(u,v,d)$. The
[diagonal calculation](ParticleCouplingDiagonal.lean) gives the cubic
coefficients

$$
(a,\ i+u,\ j+v,\ d).
$$

Every cubic occurs. For any prescribed cubic $(a,b,c,d)$, choose
any two recovered scalars $i,j$. The [lifting theorem](ParticleCouplingLift.lean)
proves existence and uniqueness at those two values. The required
rows are $(a,i,j)$ and $(b-i,c-j,d)$. The theorem includes the blank
cubic. The two free entries are actual alternatives invisible to a
diagonal comparison. No distinguished choice of them is asserted.

The [overlap](ParticleCouplingOverlap.lean) and [zero diagonal](ParticleCouplingHidden.lean)
give a second description. For every accepted table with zero
diagonal there is exactly one linear reading $Z$ with $H=BZ$ and
$-J=AZ$, and these equations suffice. In ordinary scalar notation,

$$
P(x,y)=(A(x)B(y)-B(x)A(y))Z(y).
$$

In particular $A(x)A(y)B(y)$ and $B(x)A(y)^2$ agree after setting
$x=y$. At $(e,w)$ the first reads one and the second zero. The same
comparison separates the two versions of $AB^2$. This distinction
uses separate inputs. Every permutation at one point still gives
the same value.

## Can the second input rotate independently?

[PreservesDiagonal](ParticleCouplingCompare.lean) asks whether every
equality of two accepted tables on $(x,x)$ still holds on $(x,Rx)$,
at all $x$. This is precisely the consistency needed for moving the
second argument alone to give a well-defined operation on diagonal
readings. It does not require the original diagonal value to stay fixed.

Among all table actions, [exactly the unit scalars pass](ParticleCouplingRigid.lean).
It suffices to test the two mixed factorizations already witnessed.
At the two frame vectors these equalities fix the two axes. At the
common unit input they [force the two gains to coincide](ParticleCouplingScalar.lean).
Conversely a scalar $s$ acts by the **same** gain $s^2$ on the
entire second family, so every diagonal equality survives.

On the full two-input table, [every shared motion](ParticleCouplingMotion.lean)
of the second argument produces another accepted table and preserves
any fixed first weight. In particular the recovered frame exchange
swaps $A^2$ with $B^2$ and fixes $AB$. It fails the diagonal agreement
test. Thus forgetting one argument removes an observable distinction.

## Scope and the next test

A three-dimensional space at a fixed **first** reading is stronger
than a three-element orbit on one line. Identifying it with physical
color remains open. The unit probe and the two-input comparison are
questions asked of the recovered structure. The proof neither requires
individual constituents in nature to carry these readings nor selects
a physical charge operator. In particular the three second factors
have different transverse weights, and a simultaneous motion can
change the first factor too. The second argument can move while the first
is held fixed on the full two-input table. If only the diagonal is
retained, the consistency test above rules out mixing by such a motion.
What other recovered data can distinguish the two missing entries
and determine which transformations they admit remains open.
No identification of spin, color, binding, or a particle spectrum
is made.

## Verification

After the [center checks](../center/README.md#verification), run from
the separate copy.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/coupling/check_coupling.py
python3 -B particles/coupling/test_coupling.py
~~~

The [checker](check_coupling.py) uses the prior inventory, the original
datum lock, required direct dependencies and exclusions. In particular
the definition of the test cannot depend on either proposed expansion,
and the proof selecting orders is independent of the six-coordinate
construction. The [tests](test_coupling.py) include exact examples
and mutations of the proof graph. The only external mathematical
import of this directory is the local [center entry](../center/ParticleCenterReturn.lean).
The general proof retains Lean's logic, types and quantification over
predicates. The closed example uses the inherited model through
`polar_closed`. Host natural numbers occur there. Neither the host
rules nor the kernel are eliminated. See the [dependency guide](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

Use `--prepared` with the checker for a guarded rebuild and empty-kernel
replay against the prepared compiler and matching upstream proof data.
Use `--replay` to rebuild the upstream particle modules too.

The [independent replay](../../verification/particle-coupling/replay.txt)
rebuilt 20 modules against 602 prepared upstream modules. All 41
theorems and four definitions reported empty axiom lists. The three
binder domains matched `polar_select` and the corrupted proof was
rejected. The general replay without host natural numbers or the
field model checked 4,372 declarations including 3,677 theorems.
The combined replay with the closed examples checked 7,648
declarations and 6,142 complete theorem statements. All ten package
tests passed. One worker ran under the 9,536 MiB guard with a
highest observed resident sample of 1,118,912 KiB. Three samples
were unavailable. The guard retried one module.

The upstream checks covered the datum lock and seven tests, the saved
thermodynamics inventory and 134 tests, and the center inventory and
eight tests. The 3,278 tracked files in the thermodynamics checkpoint
`64f7a1f61` and four input and critical-line files at `4fe8bb34e`
matched byte for byte. The full standalone thermodynamics build was
not repeated. Its [earlier replay](../../verification/particle-products/thermal-replay.txt)
and the [current inventory](../../verification/particle-coupling/summary.json)
are separate records.
