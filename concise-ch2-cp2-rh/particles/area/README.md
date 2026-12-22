# Recognizing a perpendicular triple by a single cancellation

[Return theorem](ParticleAreaReturn.lean#L31) · [Frame and distinct tables](ParticleAreaFrame.lean#L33) · [Closed example](ParticleAreaModel.lean#L31)

Each of the two primitive readings can accompany the **same three
perpendicular quadratic directions**. Fix either of the two starting
sections in the [earlier classification](../tripod/README.md). The six
resulting tables can all be distinguished. This is a statement about
two independently variable inputs. Physical identification remains open.

The new test compares two orders of applying maps recovered from signed
area. At mean one, for a section unchanged by exchange of the frame, a
single cancellation at the unit characterizes the earlier simultaneous
displacement and perpendicularity conditions. The calculation also
forces cancellation at **every** point.

## What supplies a map?

The [locked input](../../polarization/RHPolarSelection.lean#L46) is one
positive entry and the two local return equalities of the binary
relation. The theorem applies at every admitted unit and in either order
of the two critical phases. Use the recovered readings $A,B$ against the
unit $e$ and its perpendicular companion $f$. Write

$$
\Delta(x,y)=A(x)B(y)-B(x)A(y).
$$

This is the [existing signed area](../alternating/README.md). For a
quadratic section $H$, look for an output $p$ at $x$ such that

$$
H(x)+\Delta(p,y)+H(y)=H(x+y)\qquad\text{for every }y.
$$

[AreaOutput](ParticleAreaOutput.lean#L32) is the only new Lean definition.
It asks this question using sums and the existing area. The two probes
$y=e$ and $y=f$ determine both readings of $p$, so outputs agree up to row
equality. Testing only $y=x$ would leave the freedom to add $x$ to $p$.

[Every quadratic](ParticleAreaTotal.lean#L57) gives an output everywhere,
including the zero and singular cases. For
$H=iA^2+jAB+kB^2$ and $x$ with readings $(a,b)$, the output $L_Hx$ has
readings

$$
(ja+2kb,\; -jb-2ia).
$$

[Expanding the three products](ParticleAreaExpand.lean) and
[collecting their cross terms](ParticleAreaRead.lean) verifies the
equation for arbitrary $y$. The displayed coordinates describe the
solution. No matrix or trace condition enters the definition.

## Why one point suffices

Take the two complementary motions $R,S$ of the mixed product $AB$.
They are inverse and their outputs add to the original input. Their
gains are $(a,b)$ and $(b,a)$ with $a+b=ab=1$. The critical comparison
gives the squared norm of the phase gap as three. The
[cyclic mean](../cyclic/README.md) of $H$ evaluated from the common
probe $(1,1)$ is its mixed coefficient. For this comparison use mean
one and ask for invariance under interchange of $A,B$. These conditions
give $H=AB+c(A^2+B^2)$. The coefficient $c$ is still free.

Let $I(x)=H(Rx)$, $U=L_H$ and $V=L_I$. The neighbor has mixed coefficient
one and pure coefficients $u,v$ with $u+v=-c$. This follows from
[the same motion](ParticleAreaNeighbor.lean), since $a^2+b^2=-1$.
[Composing](ParticleAreaOrder.lean) and [adding](ParticleAreaBalance.lean)
the two orders cancels their off-diagonal terms. In coordinates the
two remaining equations read

$$
U^2=(1-4c^2)\operatorname{Id},\qquad
UV+VU=(2+4c^2)\operatorname{Id}.
$$

Lean proves the [square equation](ParticleAreaSquare.lean) and the
[combined identity](ParticleAreaSum.lean) directly as relations on
points, before consulting the earlier pairing or displacement tests.

$$
U^2+UV+VU=3\operatorname{Id}.
$$

* If $UV e+VU e=0$, then $U^2 e=3e$. The [unit calculation](ParticleAreaScale.lean)
  gives $2c^2=-1$. No prescribed value of $c$ enters the test.
* The [two scalar roots](ParticleAreaRoot.lean) are exactly those with
  $c^*=-c$ and $2cc^*=1$. These are the two conditions obtained
  independently from displacement and perpendicularity.
* [Conversely](ParticleAreaCompare.lean), that scalar equation gives
  $U^2x=3x$ and $UVx+VUx=0$ everywhere. [The comparison](ParticleAreaSelect.lean)
  constructs a neighbor for every quadratic and works for any such
  neighbor. It uses the [previous selection](../tripod/ParticleTripodSelect.lean)
  only to relate the two characterizations.

## What is counted

For either starting sign, let $H,I,J$ be the three successive sections.
Each has squared length $1/2$. Their six ordered cross pairings vanish
and the three are linearly independent. The earlier half-turn exchanges
the two starting signs up to an overall sign. Choosing a particular
sign is unnecessary.

| First reading | Its value from the common unit probe | Two-input tables in this orbit |
| --- | --- | --- |
| $A$ | $-1/3$ | $A(x)H(y)$, $A(x)I(y)$, $A(x)J(y)$ |
| $B$ | $2/3$ | $B(x)H(y)$, $B(x)I(y)$, $B(x)J(y)$ |

Here the common probe has readings $(1,1)$. The cancellation test
uses $e$, whose readings are $(1,0)$. These probes play different roles.

The [two-image return](../thirds/README.md) and the thermal projection
count supply the fractions. The [additive reading](../composition/README.md)
uses the unit probe to transfer them to the first factor. They say
nothing by themselves about the value of the full product at $x=y$.

The [coupling theorem](../coupling/README.md) makes both rows available
for every quadratic. The [separation proof](ParticleAreaFrame.lean#L33)
distinguishes the tables without adding labels. Setting $x=e$ retains
the first row and kills the second. Equality across rows would force a
section of positive length to vanish. Setting $A(x)=B(x)=1$ recovers
the second factor in either row. Within a row, equality would make a
zero cross pairing equal to the nonzero squared length.

## What remains open

The [particle manuscript](../../../papers/particles-compact-dual/tex/main.tex)
suggested looking for multiplicities. It supplies no premise. The
six distinctions hold per orbit. They do not exhaust all two-input
tables. The sign of $c$ and the two first factors are separate issues.

The first missing implication is why a particle observation should
select this class of two-input readings, with frame exchange and
cancellation. The previous [normalization](../tripod/ParticleTripodNormalize.lean)
justifies mean one for nonzero solutions of the earlier tests. Here
the cancellation criterion is proved within the normalized family.
In the [exact examples](test_area.py), dropping exchange permits unequal
pure coefficients even when the two orders cancel. At $c=0$ the mixed
section alone is exchange invariant with mean one and the orders add to
twice the identity. The datum therefore leaves other quadratics available.

The tests also compare ordered products and the metric of $R-S$. Those
computations are exploratory. The tests use forward transport of sections,
so their step is precomposition by the inverse motion. Both phase orders
are checked. The computed examples supply no Lean proof data.
Relating the distinctions to electric charge, color, spin or particle
species requires further results. In particular the
[diagonal obstruction](../cyclic/README.md) still applies.

## Verification

Run in the separate copy with the [tripod suppliers](../tripod/README.md#verification)
available.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/area/check_area.py
python3 -B particles/area/test_area.py
~~~

The [checker](check_area.py) accepts `--prepared` for a fresh build and
empty-kernel replay with matching local supplier files. Use `--replay`
to rebuild the particle suppliers as well. Both require the prepared
compiler and local base proof data. The sole upstream import is
[ParticleTripodReturn](../tripod/ParticleTripodReturn.lean). The
[general theorem](ParticleAreaReturn.lean) retains Lean's type theory,
predicate quantification, elaborator and kernel. The [closed example](ParticleAreaModel.lean)
inherits the field construction and host natural numbers through
`polar_closed`. These remain on the
[foundation inventory](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

The [recorded replay](../../verification/particle-area/replay.txt)
rebuilt all 16 new modules against 708 matching local modules. All 20
new theorems and the definition reported empty axiom lists. Together
the general entries used 4,534 declarations and 3,830 theorems without
host natural numbers or the field model. Including the closed examples,
the replay checked 7,815 declarations and 6,300 theorem statements. The
three binder domains matched `polar_select`. The deliberately corrupted
existence proof was rejected. The sole Lean worker stayed under the
9,536 MiB guard, with a highest observed sample of 1,210,672 KiB.

The [archive](../../verification/particle-area/summary.json), its
768 fingerprints, and 11 tests passed. The input lock and seven tests,
the saved thermodynamics inventory and 134 tests, and the tripod
inventory and 12 tests passed. All 3,278 tracked files at the thermal
checkpoint `64f7a1f61` and the four compared input and critical-line
sources at `4fe8bb34e` matched byte for byte. The
[standalone thermal replay](../../verification/particle-products/thermal-replay.txt)
is an earlier run. The new replay covers the dependencies actually used
by the particle theorems.
